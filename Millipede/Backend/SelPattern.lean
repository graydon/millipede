module

public import Millipede.Backend.SelRuns

/-!
# Where each pattern sits in the selected code

`select_ok` gives what `SelKit.select` checks, and `pattern_at` that each pattern sits at
`patternStart`. `liveAt` and `live_locOk` give what the liveness check establishes, and
`labelIndex_lin` and `pattern_labels` find labels in the selected code.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## The selected code -/

/-- The index in the selected instructions where the pattern of the Lin instruction at `pc`
starts: after the prologue and the patterns before it. -/
@[expose]
public def patternStart (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (pc : Nat) : Nat :=
  let ctx := t.kit.ctxOf fn
  ((t.kit.prologue ctx (fn.params.map ctx.spot)).toOption.getD []).length +
    ((t.kit.selectCode ctx 0 (fn.code.take pc)).toOption.getD []).length

/-- The address of the start of the pattern of the Lin instruction at `pc` in placed code. -/
@[expose]
public def patternAddr (t : SelTarget) (placement : Placement) (asm : AsmOut)
    (fn : Lin.Fn (Loc t.Reg)) (pc : Nat) : BitVec t.wordBits :=
  codeAddr placement asm (t.patternStart fn pc) t.wordBits

/-- What `select` checked of a function it accepts, and the prologue and the patterns its
instructions are made of. This is proof-only evidence. -/
public structure SelectOk (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr) :
    Prop where
  /-- every location is one selection accepts -/
  locs : ∀ loc ∈ locsOf fn, t.kit.locOk fn loc = true
  /-- the results fit the result registers -/
  results : fn.results ≤ t.kit.conv.results.length
  /-- the frame and the parameters' stack words stay far below the size of the address space -/
  paramsFit :
    (t.frameOf fn).stackBytes + t.kit.frameConv.wordBytes * fn.params.length <
      2 ^ (t.kit.wordBits - 1)
  /-- the liveness passed its check -/
  live :
    (t.kit.ctxOf fn).live.check (t.kit.conv.callerSaved.map t.kit.regNum)
        (fn.params.map t.kit.locIndex) =
      none
  /-- the instructions are the prologue and then the patterns -/
  code :
    ∃ pro body,
      t.kit.prologue (t.kit.ctxOf fn) (fn.params.map (t.kit.ctxOf fn).spot) = .ok pro ∧
        t.kit.selectCode (t.kit.ctxOf fn) 0 fn.code = .ok body ∧ instrs = pro ++ body

/-- A function `select` accepts passed its checks. -/
public theorem select_ok {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (h : t.kit.select fn = .ok instrs) : t.SelectOk fn instrs := by
  unfold SelKit.select at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  iterate 7 
    split at h
    · cases h
  cases h
  rename_i _ noBad fewResults _ _ fits _ noFault _ pro hpro _ body hbody
  refine
    ⟨fun loc mem => by
      simpa using List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr noBad) loc mem,
      Nat.not_lt.mp fewResults, Nat.not_le.mp fits, Option.eq_none_iff_forall_ne_some.mpr noFault,
      pro, body, hpro, hbody, rfl⟩

/-- Decomposition of selected code for `first ++ second` into the selected code of each part.
This is proof-only evidence. -/
private structure SelectCodeSplit (t : SelTarget) (ctx : SelCtx t.Reg)
    (first second : List (Lin.Instr (Loc t.Reg))) (pc : Nat)
    (code firstCode secondCode : List t.Instr) : Prop where
  /-- the first part selects to `firstCode` -/
  firstOk : t.kit.selectCode ctx pc first = .ok firstCode
  /-- the second part selects to `secondCode` starting at `pc + first.length` -/
  secondOk : t.kit.selectCode ctx (pc + first.length) second = .ok secondCode
  /-- the combined code is `firstCode ++ secondCode` -/
  codeEq : code = firstCode ++ secondCode

/-- The code selected for two pieces of Lin code one after the other is the code of the first
and then the code of the second. -/
private theorem selectCode_append_ok {t : SelTarget} (ctx : SelCtx t.Reg) :
    ∀ (first second : List (Lin.Instr (Loc t.Reg))) (pc : Nat) (code : List t.Instr),
      t.kit.selectCode ctx pc (first ++ second) = .ok code →
        ∃ firstCode secondCode, SelectCodeSplit t ctx first second pc code firstCode secondCode
  | [], _, _, _, h => ⟨[], _, ⟨rfl, by simpa using h, rfl⟩⟩
  | _ :: _, _, pc, code, h => by
    simp only [List.cons_append, SelKit.selectCode, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i instrCode hinstr
    split at h
    · cases h
    rename_i restCode hrest
    cases h
    obtain ⟨c1, c2, split⟩ := selectCode_append_ok ctx _ _ (pc + 1) restCode hrest
    refine ⟨instrCode ++ c1, c2, ?_, ?_, ?_⟩
    · simp [SelKit.selectCode, hinstr, split.firstOk, bind, Except.bind, pure, Except.pure]
    · rw [← split.secondOk]
      congr 1
      simp
      omega
    · simp [split.codeEq]

/-- Program-counter site inside a selected function, pairing the function, its selected
instructions, and an instruction index `pc`. This is data. -/
public structure PcSite (t : SelTarget) where
  /-- Lin function being inspected -/
  fn : Lin.Fn (Loc t.Reg)
  /-- selected target instructions for `fn` -/
  instrs : List t.Instr
  /-- Lin instruction index -/
  pc : Nat

/-- Four instruction slices partitioning a selected function around a single pattern. This is
data. -/
private structure CodeSplitData (t : SelTarget) where
  /-- selected prologue instructions -/
  pro : List t.Instr
  /-- instructions emitted for Lin instructions before `pc` -/
  upTo : List t.Instr
  /-- pattern emitted for the Lin instruction at `pc` -/
  pat : List t.Instr
  /-- instructions emitted for Lin instructions after `pc` -/
  after : List t.Instr

/-- Decomposition of a selected function's instruction list around the pattern for `ps.pc`. This
is proof-only evidence. -/
private structure CodeSplit (t : SelTarget) (ps : t.PcSite) (instr : Lin.Instr (Loc t.Reg))
    (cs : CodeSplitData t) : Prop where
  /-- the prologue selects to `cs.pro` -/
  proOk :
    t.kit.prologue (t.kit.ctxOf ps.fn) (ps.fn.params.map (t.kit.ctxOf ps.fn).spot) = .ok cs.pro
  /-- the instructions before `ps.pc` select to `cs.upTo` -/
  upToOk : t.kit.selectCode (t.kit.ctxOf ps.fn) 0 (ps.fn.code.take ps.pc) = .ok cs.upTo
  /-- the instruction at `ps.pc` selects to `cs.pat` -/
  patOk : t.kit.selectInstr (t.kit.ctxOf ps.fn) ps.pc instr = .ok cs.pat
  /-- the instructions up through `ps.pc` select to `cs.upTo ++ cs.pat` -/
  nextOk :
    t.kit.selectCode (t.kit.ctxOf ps.fn) 0 (ps.fn.code.take (ps.pc + 1)) = .ok (cs.upTo ++ cs.pat)
  /-- the full function code concatenates the four parts -/
  instrsEq : ps.instrs = cs.pro ++ cs.upTo ++ cs.pat ++ cs.after

/-- The selected code splits at the pattern of the instruction at `ps.pc`: the prologue, the code
of the instructions before `ps.pc`, the pattern, and the code after it. -/
private theorem code_split {t : SelTarget} {ps : t.PcSite} {instr : Lin.Instr (Loc t.Reg)}
    (h : t.kit.select ps.fn = .ok ps.instrs) (hget : ps.fn.code[ps.pc]? = some instr) :
    ∃ cs : CodeSplitData t, CodeSplit t ps instr cs := by
  have ok := select_ok h
  obtain ⟨pro, body, codeParts⟩ := ok.code
  obtain ⟨hpro, hbody, hinstrs⟩ := codeParts
  have hpc : ps.pc < ps.fn.code.length := (List.getElem?_eq_some_iff.mp hget).1
  have bodyEq :
    t.kit.selectCode (t.kit.ctxOf ps.fn) 0
        (ps.fn.code.take (ps.pc + 1) ++ ps.fn.code.drop (ps.pc + 1)) =
      .ok body := by
    rw [List.take_append_drop]
    exact hbody
  obtain ⟨upTo', after, splitOuter⟩ :=
    selectCode_append_ok _ (ps.fn.code.take (ps.pc + 1)) (ps.fn.code.drop (ps.pc + 1)) 0 body bodyEq
  have hsplit : ps.fn.code.take (ps.pc + 1) = ps.fn.code.take ps.pc ++ [instr] := by
    rw [List.take_add_one, hget, Option.toList_some]
  have upToEq :
    t.kit.selectCode (t.kit.ctxOf ps.fn) 0 (ps.fn.code.take ps.pc ++ [instr]) = .ok upTo' := by
    rw [← hsplit]
    exact splitOuter.firstOk
  obtain ⟨upTo, pat, splitInner⟩ := selectCode_append_ok _ _ _ 0 upTo' upToEq
  have hpat := splitInner.secondOk
  simp only [SelKit.selectCode, bind, Except.bind, pure, Except.pure, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hpc), Nat.zero_add] at hpat
  split at hpat
  · cases hpat
  rename_i v hv
  simp only [List.append_nil, Except.ok.injEq] at hpat
  subst hpat
  refine ⟨⟨pro, upTo, v, after⟩, hpro, splitInner.firstOk, hv, ?_, ?_⟩
  · rw [← splitInner.codeEq]
    exact splitOuter.firstOk
  · rw [hinstrs, splitOuter.codeEq, splitInner.codeEq]
    simp

/-- Evidence describing the pattern selected for instruction `instr` at `pc` inside `instrs`. This
is proof-only evidence. -/
public structure PatternAt (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr)
    (pc : Nat) (instr : Lin.Instr (Loc t.Reg)) (pat : List t.Instr) : Prop where
  /-- the instruction selects to `pat` -/
  selected : t.kit.selectInstr (t.kit.ctxOf fn) pc instr = .ok pat
  /-- `instrs` splits around `pat` at `patternStart fn pc` -/
  split : ∃ before after, instrs = before ++ pat ++ after ∧ before.length = t.patternStart fn pc
  /-- `pat` sits inside `instrs` at `patternStart fn pc` -/
  at_ : PieceAt instrs pat (t.patternStart fn pc)
  /-- the next pattern begins immediately after `pat` -/
  next : t.patternStart fn (pc + 1) = t.patternStart fn pc + pat.length

/-- The pattern of a Lin instruction sits at `patternStart`. The instructions `select` gives
are the code before `patternStart ps.fn ps.pc`, the pattern of the Lin instruction at `ps.pc`,
and the code after it, and the pattern of the next instruction starts right after this one. -/
public theorem pattern_at {t : SelTarget} {ps : t.PcSite} {instr : Lin.Instr (Loc t.Reg)}
    (h : t.kit.select ps.fn = .ok ps.instrs) (hget : ps.fn.code[ps.pc]? = some instr) :
    ∃ pat, t.PatternAt ps.fn ps.instrs ps.pc instr pat := by
  obtain ⟨cs, split⟩ := code_split h hget
  have start : t.patternStart ps.fn ps.pc = (cs.pro ++ cs.upTo).length := by
    simp [patternStart, split.proOk, split.upToOk, Except.toOption]
  refine ⟨cs.pat, split.patOk, ⟨cs.pro ++ cs.upTo, cs.after, split.instrsEq, start.symm⟩, ?_, ?_⟩
  · intro i hi
    rw [split.instrsEq, start, List.append_assoc (cs.pro ++ cs.upTo),
      List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hi)]
    simp
  · rw [start]
    simp [patternStart, split.proOk, split.nextOk, Except.toOption]
    omega

/-! ## Liveness holds only locations the code reads -/

/-- Membership in `insertSorted n l` holds iff the element equals `n` or lies in `l`. -/
private theorem mem_insertSorted {x n : Nat} {l : List Nat} :
    x ∈ insertSorted n l ↔ x = n ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons _ _ ih =>
    simp only [insertSorted]
    split
    · simp [List.mem_cons]
    · split
      · simp [*, List.mem_cons]
      · simp [ih, List.mem_cons, or_left_comm]

/-- Membership in `unionSorted extra base` holds iff the element lies in `extra` or `base`. -/
private theorem mem_unionSorted {x : Nat} (extra base : List Nat) :
    x ∈ unionSorted extra base ↔ x ∈ extra ∨ x ∈ base := by
  induction extra generalizing base with
  | nil => simp [unionSorted]
  | cons h t ih =>
    simp only [unionSorted, List.foldl_cons, List.mem_cons]
    change x ∈ unionSorted t (insertSorted h base) ↔ _
    rw [ih, mem_insertSorted]
    exact
      ⟨fun h => by rcases h with h | rfl | h <;> simp [*], fun h => by
        rcases h with (rfl | h) | h <;> simp [*]⟩

/-- Every slot an array of live sets holds is read by an instruction of the code. -/
private def LiveUsed (code : List (Lin.Instr Nat)) (live : Array (List Nat)) : Prop :=
  ∀ slots ∈ live.toList, ∀ x ∈ slots, ∃ instr ∈ code, x ∈ usesOf instr

/-- Every slot in `liveOutOf code live pc instr` comes from some entry of `live`. -/
private theorem mem_liveOutOf {code : List (Lin.Instr Nat)} {live : Array (List Nat)} {pc x : Nat}
    {instr : Lin.Instr Nat} (h : x ∈ liveOutOf code live pc instr) :
    ∃ slots ∈ live.toList, x ∈ slots := by
  unfold liveOutOf at h
  suffices
    ∀ (qs init : List Nat),
      x ∈ qs.foldl (fun acc q => unionSorted (live.getD q []) acc) init →
        x ∈ init ∨ ∃ slots ∈ live.toList, x ∈ slots
    by simpa using this _ _ h
  intro qs
  induction qs with
  | nil => exact fun _ h => .inl h
  | cons q _ ih =>
    intro init h
    rcases ih _ h with h | h
    · rcases (mem_unionSorted _ _).mp h with h | h
      · unfold Array.getD at h
        split at h
        · exact .inr ⟨_, Array.getElem_mem_toList .., h⟩
        · simp at h
      · exact .inl h
    · exact .inr h

/-- One liveness pass preserves `LiveUsed`. -/
private theorem livenessPass_used (code : List (Lin.Instr Nat)) (live : Array (List Nat))
    (used : LiveUsed code live) : LiveUsed code (livenessPass code live) := by
  unfold livenessPass
  suffices
    ∀ (items : List (Lin.Instr Nat × Nat)),
      (∀ item ∈ items, item.1 ∈ code) →
        ∀ acc,
          LiveUsed code acc →
            LiveUsed code
              (items.foldl
                (fun acc (instr, pc) =>
                  let out := liveOutOf code acc pc instr
                  acc.set! pc
                    (unionSorted (usesOf instr)
                      (unionSorted (out.filter fun x => !(defsOf instr).contains x) [])))
                acc)
    from
    this _
      (fun item h => by
        have := List.mem_zipIdx' (x := item.1) (i := item.2) (List.mem_reverse.mp h)
        rw [this.2]
        exact List.getElem_mem _)
      live used
  intro items
  induction items with
  | nil => exact fun _ _ h => h
  | cons item _ ih =>
    intro inCode acc h
    apply ih (fun i hi => inCode i (by simp [hi]))
    intro slots hslots x hx
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hslots
    rcases List.mem_or_eq_of_mem_set hslots with hslots | rfl
    · exact h slots hslots x hx
    simp only [mem_unionSorted, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · exact ⟨item.1, inCode item (by simp), hx⟩
    · obtain ⟨s, hs, hxs⟩ := mem_liveOutOf (List.mem_filter.mp hx).1
      exact h s hs x hxs

/-- Every slot in `liveness code` is read by some instruction of `code`. -/
private theorem liveness_used (code : List (Lin.Instr Nat)) :
    ∀ slots ∈ liveness code, ∀ x ∈ slots, ∃ instr ∈ code, x ∈ usesOf instr := by
  unfold liveness
  suffices ∀ fuel live, LiveUsed code live → LiveUsed code (livenessIter code fuel live) from
    this _ _
      (fun _ h => by
        simp at h
        obtain ⟨_, rfl⟩ := h
        simp)
  intro fuel
  induction fuel with
  | zero => exact fun _ h => h
  | succ _ ih =>
    intro live h
    simp only [livenessIter]
    split <;>
      first
      | exact h
      | exact ih _ (livenessPass_used code live h)

/-! ## Liveness of a selected function -/

/-- The numbered instruction reads the numbers of the locations the instruction reads. -/
private theorem usesOf_instrIndex {R : Type} (index : Loc R → Nat) (instr : Lin.Instr (Loc R)) :
    usesOf (instrIndex index instr) = (usesOf instr).map index := by
  have operandLocs_operandIndex (op : Lin.Operand (Loc R)) :
    operandLocs (operandIndex index op) = (operandLocs op).map index := by cases op <;> rfl
  cases instr <;>
    simp [instrIndex, usesOf, operandLocs_operandIndex, List.flatMap_map, List.map_flatMap]

/-- The numbered instruction writes the numbers of the locations the instruction writes. -/
private theorem defsOf_instrIndex {R : Type} (index : Loc R → Nat) (instr : Lin.Instr (Loc R)) :
    defsOf (instrIndex index instr) = (defsOf instr).map index := by
  cases instr <;> simp [instrIndex, defsOf]

/-- Distinct locations have distinct numbers. -/
private theorem locIndex_inj {t : SelTarget} (laws : t.Laws) {loc loc' : Loc t.Reg}
    (h : t.kit.locIndex loc = t.kit.locIndex loc') : loc = loc' := by
  cases loc <;> cases loc' <;> simp only [SelKit.locIndex, locIndex] at h
  · rw [laws.regNum_inj _ _ h]
  all_goals
    first
    | ( congr 1
        omega)
    | ( have := laws.regNum_lt ‹t.Reg›
        omega)

/-- A location is among the numbered ones exactly when its number is. -/
public theorem contains_map_locIndex {t : SelTarget} (laws : t.Laws) {locs : List (Loc t.Reg)}
    {loc : Loc t.Reg} :
    (locs.map t.kit.locIndex).contains (t.kit.locIndex loc) = true ↔ loc ∈ locs := by
  simp only [List.contains_iff_mem, List.mem_map]
  refine ⟨fun h => ?_, fun h => ⟨loc, h, rfl⟩⟩
  obtain ⟨l, hl, e⟩ := h
  rw [← locIndex_inj laws e]
  exact hl

/-- The numbered code of a function's liveness. -/
public theorem ctxOf_live_code {t : SelTarget} (fn : Lin.Fn (Loc t.Reg)) :
    (t.kit.ctxOf fn).live.code = fn.code.map (instrIndex t.kit.locIndex) :=
  rfl

/-- **Every live location is one selection accepts.** Liveness holds only locations that some
instruction reads, and `select` checked those. -/
public theorem live_locOk {t : SelTarget} (laws : t.Laws) {ps : t.PcSite} {loc : Loc t.Reg}
    (ok : t.SelectOk ps.fn ps.instrs)
    (live : ((t.kit.ctxOf ps.fn).live.liveBefore ps.pc).contains (t.kit.locIndex loc) = true) :
    t.kit.locOk ps.fn loc = true := by
  simp only [SelKit.ctxOf, LiveInfo.ofFn, LiveInfo.liveBefore, List.contains_iff_mem] at live
  obtain ⟨slots, hslots, hx⟩ :
    ∃ slots ∈ liveness (ps.fn.code.map (instrIndex t.kit.locIndex)), t.kit.locIndex loc ∈ slots :=
    by
    rw [List.getD_eq_getElem?_getD] at live
    cases h : (liveness (ps.fn.code.map (instrIndex t.kit.locIndex)))[ps.pc]? <;>
      simp only [h] at live
    · simp at live
    · exact ⟨_, List.mem_of_getElem? h, live⟩
  obtain ⟨_, hnum, huse⟩ := liveness_used _ slots hslots _ hx
  obtain ⟨instr, hinstr, rfl⟩ := List.mem_map.mp hnum
  rw [usesOf_instrIndex] at huse
  obtain ⟨loc', hloc', e⟩ := List.mem_map.mp huse
  rw [← locIndex_inj laws e]
  exact
    ok.locs _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨instr, hinstr, List.mem_append_left _ hloc'⟩))

/-- An operand whose location is live is one selection accepts. -/
public theorem operandOk_of_live {t : SelTarget} (laws : t.Laws) {ps : t.PcSite}
    {op : Lin.Operand (Loc t.Reg)} (ok : t.SelectOk ps.fn ps.instrs)
    (live :
      ∀ loc,
        op = .loc loc →
          ((t.kit.ctxOf ps.fn).live.liveBefore ps.pc).contains (t.kit.locIndex loc) = true) :
    t.OperandOk (t.frameOf ps.fn) op := by
  cases op with
  | imm _ => trivial
  | loc l =>
    have hok := live_locOk laws ok (live l rfl)
    cases l <;> simpa [OperandOk, LocOk, SelKit.locOk, frameOf, Frame.layout] using hok

/-- The liveness facts at one instruction of a selected function: what it reads is live before
it, and what is live after it is written by it or live before it. This is proof-only evidence. -/
public structure LiveAt (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (pc : Nat)
    (instr : Lin.Instr (Loc t.Reg)) : Prop where
  /-- every location the instruction reads is live before it -/
  reads :
    ∀ loc ∈ usesOf instr, ((t.kit.ctxOf fn).live.liveBefore pc).contains (t.kit.locIndex loc) = true
  /-- every location live before a successor is written by the instruction or live before it -/
  after :
    ∀ q ∈ successors (t.kit.ctxOf fn).live.code pc (instrIndex t.kit.locIndex instr),
      ∀ loc,
        ((t.kit.ctxOf fn).live.liveBefore q).contains (t.kit.locIndex loc) = true →
          loc ∈ defsOf instr ∨
            ((t.kit.ctxOf fn).live.liveBefore pc).contains (t.kit.locIndex loc) = true

/-- A function whose liveness passes the check has no fault at any instruction. -/
public theorem faultAt_of_check {info : LiveInfo} {clobbered params : List Nat}
    (check : info.check clobbered params = none) {pc : Nat} {instr : Lin.Instr Nat}
    (at_ : info.code[pc]? = some instr) : info.faultAt clobbered pc instr = none := by
  simp only [LiveInfo.check] at check
  split at check
  · cases check
  rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at check
  exact check (instr, pc) (List.mem_zipIdx_iff_getElem?.mpr at_)

/-- Every instruction in a function accepted by selection satisfies `LiveAt`. -/
public theorem liveAt {t : SelTarget} (laws : t.Laws) {ps : t.PcSite}
    {instr : Lin.Instr (Loc t.Reg)} (ok : t.SelectOk ps.fn ps.instrs)
    (at_ : ps.fn.code[ps.pc]? = some instr) : t.LiveAt ps.fn ps.pc instr := by
  have none :=
    faultAt_of_check ok.live (pc := ps.pc) (instr := instrIndex t.kit.locIndex instr)
      (by simp [ctxOf_live_code, at_])
  simp only [LiveInfo.faultAt] at none
  split at none
  · cases none
  rename_i noRead
  split at none
  · cases none
  rename_i closed
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_false, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at noRead closed
  refine
    ⟨fun loc h =>
      noRead _
        (by
          rw [usesOf_instrIndex]
          exact List.mem_map_of_mem h),
      fun q hq loc live =>
      (Classical.em _).elim .inr fun before => .inl (Classical.byContradiction fun notDef => ?_)⟩
  have hnot :=
    closed (t.kit.locIndex loc) (List.mem_flatMap.mpr ⟨q, hq, List.contains_iff_mem.mp live⟩)
      (by
        rw [defsOf_instrIndex]
        exact Bool.eq_false_iff.mpr fun h => notDef ((contains_map_locIndex laws).mp h))
  exact absurd hnot before

/-- Evidence that `loc` is live before a successor `q` of `instr` at `pc` in `fn`. This is
proof-only evidence. -/
public structure LiveSuccReq (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (pc q : Nat)
    (instr : Lin.Instr (Loc t.Reg)) (loc : Loc t.Reg) : Prop where
  /-- `instr` sits at `pc` in `fn.code` -/
  at_ : fn.code[pc]? = some instr
  /-- `q` is a control-flow successor of `instr` at `pc` -/
  succ : q ∈ successors (t.kit.ctxOf fn).live.code pc (instrIndex t.kit.locIndex instr)
  /-- `loc` is live before `q` -/
  live : ((t.kit.ctxOf fn).live.liveBefore q).contains (t.kit.locIndex loc) = true

/-- A location live before a successor of an instruction is live after it. -/
public theorem liveAfterAt_of_succ {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {pc q : Nat}
    {instr : Lin.Instr (Loc t.Reg)} {loc : Loc t.Reg} (req : t.LiveSuccReq fn pc q instr loc) :
    (t.kit.ctxOf fn).live.liveAfterAt pc (t.kit.locIndex loc) = true := by
  have code : (t.kit.ctxOf fn).live.code[pc]? = some (instrIndex t.kit.locIndex instr) := by
    simp [ctxOf_live_code, req.at_]
  simp only [LiveInfo.liveAfterAt, code, LiveInfo.liveAfter, List.contains_iff_mem,
    List.mem_flatMap]
  exact ⟨q, req.succ, by simpa using req.live⟩

/-- Labels are found in the numbered code where they are in the code. -/
public theorem findLabel_instrIndex {R : Type} (index : Loc R → Nat) (l : Nat)
    (code : List (Lin.Instr (Loc R))) :
    Lin.findLabel (code.map (instrIndex index)) l = Lin.findLabel code l := by
  induction code with
  | nil => rfl
  | cons instr rest ih => cases instr <;> simp [Lin.findLabel, instrIndex, ih]

/-! ## Where a label is in the selected code -/

/-- Concatenating two label-free instruction lists yields a label-free list. -/
public theorem NoLabels.append {t : SelTarget} {first second : List t.Instr}
    (one : t.NoLabels first) (two : t.NoLabels second) : t.NoLabels (first ++ second) := by
  intro instr h
  rcases List.mem_append.mp h with h | h
  · exact one instr h
  · exact two instr h

/-- Flat-mapping a label-free function over a list yields a label-free instruction list. -/
public theorem NoLabels.flatMap {t : SelTarget} {α : Type} {xs : List α} {f : α → List t.Instr}
    (each : ∀ x ∈ xs, t.NoLabels (f x)) : t.NoLabels (xs.flatMap f) := by
  intro instr h
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  exact each x hx instr h

/-- A single non-label instruction forms a label-free list. -/
public theorem NoLabels.single {t : SelTarget} {instr : t.Instr} (h : ∀ l, t.ctl instr ≠ .label l) :
    t.NoLabels [instr] := by
  intro i hi
  cases List.mem_singleton.mp hi
  exact h

/-- The code of a parallel move defines no label. -/
private theorem parallelMove_noLabels {t : SelTarget} (patterns : t.Patterns)
    {moves : List (Move (Spot t.Reg))} {code : List t.Instr}
    (h : t.kit.parallelMove t.kit.temp moves = .ok code) : t.NoLabels code := by
  simp only [MoveKit.parallelMove, Functor.map, Except.map] at h
  iterate 3 
    split at h
    · cases h
  cases hmap : parallelMoveGo (Spot.reg t.kit.temp) _ _ <;> rw [hmap] at h <;> cases h
  exact NoLabels.flatMap fun move _ => patterns.moveTo_noLabels _ _

/-- Evidence that `selectCallAt` selected a hidden-result C call using `regs`. This is proof-only
evidence. -/
public structure HiddenCallCase (t : SelTarget) (ctx : SelCtx t.Reg) (pc : Nat) (sym : String)
    (args : List (Src (Spot t.Reg))) (dsts : List (Loc t.Reg)) (pat : List t.Instr)
    (regs : List t.Reg) : Prop where
  /-- the calling convention specifies `regs` for hidden-result calls -/
  hiddenArgs : t.kit.conv.hiddenArgs = some regs
  /-- the callee is listed among the function's hidden-result calls -/
  isHidden : ctx.hiddenCalls.contains sym = true
  /-- `selectCallHidden` produces `pat` -/
  selected : t.kit.selectCallHidden ctx pc regs sym args dsts = .ok pat

/-- Call-site inputs to `SelKit.selectCallAt`. This is data. -/
public structure CallAtSite (t : SelTarget) where
  /-- selection context -/
  ctx : SelCtx t.Reg
  /-- Lin instruction index -/
  pc : Nat
  /-- called symbol name -/
  sym : String
  /-- source operands of the call -/
  args : List (Src (Spot t.Reg))
  /-- destination locations of the call -/
  dsts : List (Loc t.Reg)
  /-- emitted instruction pattern -/
  pat : List t.Instr

/-- The pattern of a call is an ordinary call's, or the pattern of a call of a C function whose
result goes through a hidden pointer when the target has one. -/
public theorem selectCallAt_cases {t : SelTarget} {cs : t.CallAtSite}
    (h : t.kit.selectCallAt cs.ctx cs.pc cs.sym cs.args cs.dsts = .ok cs.pat) :
    ((t.kit.conv.hiddenArgs.isSome → cs.ctx.hiddenCalls.contains cs.sym = false) ∧
        t.kit.selectCall cs.ctx cs.sym cs.args (cs.dsts.map cs.ctx.spot) = .ok cs.pat) ∨
      ∃ regs, t.HiddenCallCase cs.ctx cs.pc cs.sym cs.args cs.dsts cs.pat regs := by
  unfold SelKit.selectCallAt at h
  split at h
  · split at h
    · exact .inr ⟨_, ‹_›, ‹_›, h⟩
    · exact .inl ⟨fun _ => Bool.eq_false_iff.mpr ‹_›, h⟩
  · refine .inl ⟨fun hs => ?_, h⟩
    rename_i hnone
    simp [hnone] at hs

/-- A stop instruction defines no label. -/
private theorem noLabels_of_stop {t : SelTarget} {instr : t.Instr} (hstop : t.ctl instr = .stop) :
    t.NoLabels [instr] :=
  NoLabels.single fun _ e => by
    rw [hstop] at e
    cases e

/-- A call pattern defines no label. -/
private theorem selectCallAt_noLabels {t : SelTarget} (tp : t.TargetProof) {cs : t.CallAtSite}
    (h : t.kit.selectCallAt cs.ctx cs.pc cs.sym cs.args cs.dsts = .ok cs.pat) :
    t.NoLabels cs.pat := by
  have moveNo := tp.patterns.moveTo_noLabels
  have stackNo : ∀ regs args, t.NoLabels (t.kit.stackArgCode regs args) := fun _ _ =>
    NoLabels.flatMap fun _ _ => moveNo _ _
  rcases selectCallAt_cases h with ⟨-, h⟩ | ⟨_, hcase⟩
  · simp only [SelKit.selectCall, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
    iterate 4 
      split at h
      · cases h
    rw [← Except.ok.inj h]
    exact
      (((stackNo _ _).append (parallelMove_noLabels tp.patterns ‹_›)).append
            (noLabels_of_stop (tp.laws.ctl_call _))).append
        (parallelMove_noLabels tp.patterns ‹_›)
  · have h := hcase.selected
    simp only [SelKit.selectCallHidden, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
    iterate 2 
      split at h
      · cases h
    rw [← Except.ok.inj h]
    exact
      ((stackNo _ _).append (parallelMove_noLabels tp.patterns ‹_›)).append
        (noLabels_of_stop (tp.laws.ctl_call _))

/-- Inputs for inspecting a selected instruction pattern. This is data. -/
private structure PatSel (t : SelTarget) where
  /-- selection context -/
  ctx : SelCtx t.Reg
  /-- Lin instruction index -/
  pc : Nat
  /-- emitted instruction pattern -/
  pat : List t.Instr

/-- A system call pattern defines no label. -/
private theorem selectSyscall_noLabels {t : SelTarget} (tp : TargetProof t) {p : PatSel t}
    {args : List (Src (Spot t.Reg))} {dst : Spot t.Reg}
    (h : t.kit.selectSyscall p.ctx p.pc args dst = .ok p.pat) : t.NoLabels p.pat := by
  rcases p with ⟨ctx, pc, pat⟩
  have pieces := tp.patterns.pieces_noLabels ctx
  have moveNo := tp.patterns.moveTo_noLabels
  simp only [SelKit.selectSyscall, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  cases h
  exact
    (((((NoLabels.flatMap fun _ _ => moveNo _ _).append (pieces.2.2.2.2.2.1 _ _ ‹_›)).append
                  (noLabels_of_stop tp.laws.ctl_trap)).append
              pieces.2.2.2.2.2.2.1).append
          (NoLabels.flatMap fun _ _ => moveNo _ _)).append
      (moveNo _ _)

/-- A return pattern defines no label. -/
private theorem selectRet_noLabels {t : SelTarget} (tp : TargetProof t) {p : PatSel t}
    {vals : List (Src (Spot t.Reg))} (h : t.kit.selectRet p.ctx vals = .ok p.pat) :
    t.NoLabels p.pat := by
  rcases p with ⟨ctx, pc, pat⟩
  have pieces := tp.patterns.pieces_noLabels ctx
  simp only [SelKit.selectRet, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  iterate 2 
    split at h
    · cases h
  cases h
  exact
    ((parallelMove_noLabels tp.patterns ‹_›).append (pieces.2.2.2.2.2.2.2.2 _)).append
      (noLabels_of_stop tp.laws.ctl_ret)

/-- A `jnz` instruction selects to a pattern with no labels. -/
private theorem selectJnz_noLabels {t : SelTarget} (tp : TargetProof t) {p : PatSel t}
    {cond : Lin.Operand (Loc t.Reg)} {l : Nat}
    (h : t.kit.selectInstr p.ctx p.pc (.jnz cond l) = .ok p.pat) : t.NoLabels p.pat := by
  rcases p with ⟨ctx, pc, pat⟩
  have jmpNo : t.NoLabels [t.kit.jmp l] :=
    NoLabels.single fun _ e => by
      rw [tp.laws.ctl_jmp] at e
      cases e
  simp only [SelKit.selectInstr] at h
  split at h
  · cases h
    split
    · exact fun _ hm => absurd hm List.not_mem_nil
    · exact jmpNo
  · cases h
    exact (tp.patterns.pieces_noLabels ctx).2.2.2.1 _ _

/-- Evidence that label `x` appears on an instruction inside `p.pat`. This is proof-only
evidence. -/
private structure LabelInPat (t : SelTarget) (p : PatSel t) (instr : Lin.Instr (Loc t.Reg))
    (x : Nat) : Prop where
  /-- `selectInstr` emits `p.pat` for `instr` -/
  selected : t.kit.selectInstr p.ctx p.pc instr = .ok p.pat
  /-- some instruction in `p.pat` defines label `x` -/
  existsInstr : ∃ i ∈ p.pat, t.ctl i = .label x

/-- The only label in the pattern of an instruction at `p.pc` is the instruction's own, when it is
a label, or the pattern's fresh label `freshBase + p.pc`. -/
private theorem selectInstr_label {t : SelTarget} (tp : TargetProof t) {p : PatSel t}
    {instr : Lin.Instr (Loc t.Reg)} {x : Nat} (hl : LabelInPat t p instr x) :
    instr = .label x ∨ x = p.ctx.freshBase + p.pc := by
  rcases p with ⟨ctx, pc, pat⟩
  have h := hl.selected
  dsimp only at h
  obtain ⟨i, mem, isLabel⟩ := hl.existsInstr
  have pieces := tp.patterns.pieces_noLabels ctx
  have idxNo := tp.patterns.idx_noLabels ctx
  suffices no : instr = .label x ∨ x = ctx.freshBase + pc ∨ t.NoLabels pat
    by
    rcases no with no | no | no
    · exact .inl no
    · exact .inr no
    · exact absurd isLabel (no i mem x)
  cases instr
  case mov =>
    cases h
    exact .inr (.inr (tp.patterns.moveTo_noLabels _ _))
  case bin dst op lhs rhs =>
    cases h
    exact .inr (.inl (tp.patterns.bin_labels ctx pc _ op _ _ i mem x isLabel))
  case frameAddr => exact .inr (.inr (pieces.1 _ _ pat h))
  case load d w a o => exact .inr (.inr (pieces.2.1 (ctx.spot d) w (ctx.src a) o pat h))
  case store w a o s => exact .inr (.inr (pieces.2.2.1 w (ctx.src a) o (ctx.src s) pat h))
  case loadIdx d w b j sc o =>
    exact .inr (.inr (idxNo.1 (ctx.spot d) w (ctx.src b) (ctx.src j) sc o pat h))
  case storeIdx w b j sc o s =>
    exact .inr (.inr (idxNo.2 w (ctx.src b) (ctx.src j) sc o (ctx.src s) pat h))
  case jcmp c a b l =>
    cases h
    exact .inr (.inr (pieces.2.2.2.2.1 c (ctx.src a) (ctx.src b) l))
  case tick =>
    cases h
    exact .inr (.inr fun _ hm => absurd hm List.not_mem_nil)
  case jmp l =>
    cases h
    exact
      .inr
        (.inr
          (NoLabels.single fun _ e => by
            rw [tp.laws.ctl_jmp] at e
            cases e))
  case label l =>
    cases h
    simp only [List.mem_singleton] at mem
    subst mem
    rw [tp.laws.ctl_label] at isLabel
    cases isLabel
    exact .inl rfl
  case jnz => exact .inr (.inr (selectJnz_noLabels tp (p := ⟨ctx, pc, pat⟩) h))
  case call => exact .inr (.inr (selectCallAt_noLabels tp (cs := ⟨ctx, pc, _, _, _, pat⟩) h))
  case syscall => exact .inr (.inr (selectSyscall_noLabels tp (p := ⟨ctx, pc, pat⟩) h))
  case ret => exact .inr (.inr (selectRet_noLabels tp (p := ⟨ctx, pc, pat⟩) h))

/-- The prologue defines no label. -/
private theorem prologue_noLabels {t : SelTarget} (patterns : t.Patterns) {ctx : SelCtx t.Reg}
    {params : List (Spot t.Reg)} {code : List t.Instr} (h : t.kit.prologue ctx params = .ok code) :
    t.NoLabels code := by
  simp only [SelKit.prologue, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  iterate 2 
    split at h
    · cases h
  cases h
  exact
    ((patterns.pieces_noLabels ctx).2.2.2.2.2.2.2.1 _).append (parallelMove_noLabels patterns ‹_›)

/-- A label in the code selected for a list of instructions comes from one of them: it is that
instruction's own label or its pattern's fresh label. -/
private theorem selectCode_label {t : SelTarget} (tp : TargetProof t) {ctx : SelCtx t.Reg} {x : Nat}
    {i : t.Instr} (isLabel : t.ctl i = .label x) :
    ∀ (code : List (Lin.Instr (Loc t.Reg))) (start : Nat) (out : List t.Instr),
      t.kit.selectCode ctx start code = .ok out →
        i ∈ out →
        ∃ p instr, code[p]? = some instr ∧ (instr = .label x ∨ x = ctx.freshBase + (start + p))
  | [], _, out, h, mem => by
    simp only [SelKit.selectCode, Except.ok.injEq] at h
    subst h
    simp at mem
  | instr :: rest, start, out, h, mem => by
    simp only [SelKit.selectCode, bind, Except.bind, pure, Except.pure] at h
    iterate 2 
      split at h
      · cases h
    rename_i pat hpat _ restCode hrest
    cases h
    rcases List.mem_append.mp mem with mem | mem
    · exact
        ⟨0, instr, rfl, by
          simpa using selectInstr_label tp (p := ⟨ctx, start, pat⟩) ⟨hpat, ⟨i, mem, isLabel⟩⟩⟩
    · obtain ⟨p, found, hfound⟩ := selectCode_label tp isLabel rest (start + 1) restCode hrest mem
      exact ⟨p + 1, found, by simpa using hfound.1, hfound.2.imp id fun e => by omega⟩

/-- The first `label l` of a Lin function is where `findLabel` finds it. -/
private theorem findLabel_spec {L : Type} [DecidableEq L] {l : Nat} :
    ∀ {code : List (Lin.Instr L)} {q : Nat},
      Lin.findLabel code l = some q →
        code[q]? = some (.label l) ∧ ∀ p, p < q → code[p]? ≠ some (.label l)
  | [], _, h => by simp [Lin.findLabel] at h
  | instr :: rest, q, h => by
    by_cases here : instr = .label l
    · subst here
      simp only [Lin.findLabel, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun p lt => by omega⟩
    have later : (Lin.findLabel rest l).map (· + 1) = some q := by
      cases instr with
      | label l' =>
        simp only [Lin.findLabel] at h
        split at h <;>
          first
          | exact absurd (congrArg Lin.Instr.label ‹_›) here
          | exact h
      | _ => exact h
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp later
    obtain ⟨at_, before⟩ := findLabel_spec hq'
    refine ⟨by simpa using at_, fun p lt => ?_⟩
    cases p with
    | zero => simpa using here
    | succ p => simpa using before p (by omega)

/-- A member of a list is at most its maximum. -/
public theorem le_foldr_max {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Every label the Lin code names is below the first fresh label. -/
private theorem label_lt_freshBase {t : SelTarget} {ps : t.PcSite} {instr : Lin.Instr (Loc t.Reg)}
    {l : Nat} (at_ : ps.fn.code[ps.pc]? = some instr) (mem : l ∈ SelKit.instrLabels instr) :
    l < (t.kit.ctxOf ps.fn).freshBase := by
  have :=
    le_foldr_max (l := ps.fn.code.flatMap SelKit.instrLabels)
      (List.mem_flatMap.mpr ⟨instr, List.mem_of_getElem? at_, mem⟩)
  simp only [SelKit.ctxOf]
  omega

/-- The index of a label in code with no such label before a piece is its index in the piece,
past what comes before. -/
public theorem labelIndex_append {t : SelTarget} {before pat after : List t.Instr} {x k : Nat}
    (none : ∀ i ∈ before, t.ctl i ≠ .label x) (first : t.labelIndex pat x = some k) :
    t.labelIndex (before ++ pat ++ after) x = some (before.length + k) := by
  unfold labelIndex at first ⊢
  rw [List.append_assoc, List.findIdx?_append, List.findIdx?_eq_none_iff.mpr fun i hi => ?_,
    List.findIdx?_append, first]
  · simp
    omega
  · cases h : t.ctl i with
    | label l' =>
      refine beq_false_of_ne fun e => none i hi ?_
      rw [← e]
      exact h
    | plain
    | jump _
    | branch _ _
    | stop => simp

/-- Hypotheses for locating label `x` inside the pattern of instruction `ps.pc`. This is
proof-only evidence. -/
private structure LabelAtSpec (t : SelTarget) (ps : t.PcSite) (x k : Nat) : Prop where
  /-- some instruction at `ps.pc` selects to a pattern placing label `x` at index `k` -/
  atFirst :
    ∃ instr,
      ps.fn.code[ps.pc]? = some instr ∧
        ∀ pat,
          t.kit.selectInstr (t.kit.ctxOf ps.fn) ps.pc instr = .ok pat → t.labelIndex pat x = some k
  /-- no earlier Lin instruction defines label `x` -/
  noLin : ∀ p, p < ps.pc → ps.fn.code[p]? ≠ some (.label x)
  /-- no earlier Lin instruction uses `x` as its fresh label -/
  noFresh : ∀ p, p < ps.pc → x ≠ (t.kit.ctxOf ps.fn).freshBase + p

/-- A label sits at `patternStart ps.fn ps.pc + k` when the pattern of the instruction at `ps.pc`
holds label `x` first at index `k`, and no instruction before `ps.pc` is `label x` or has `x` as
its fresh label. -/
private theorem labelIndex_at {t : SelTarget} (tp : t.TargetProof) {ps : t.PcSite} {x k : Nat}
    (h : t.kit.select ps.fn = .ok ps.instrs) (spec : LabelAtSpec t ps x k) :
    t.labelIndex ps.instrs x = some (t.patternStart ps.fn ps.pc + k) := by
  obtain ⟨instr, at_, first⟩ := spec.atFirst
  obtain ⟨cs, split⟩ := code_split h at_
  rw [split.instrsEq,
    show t.patternStart ps.fn ps.pc = (cs.pro ++ cs.upTo).length by
      simp [patternStart, split.proOk, split.upToOk, Except.toOption]]
  refine labelIndex_append (fun i hi isLabel => ?_) (first cs.pat split.patOk)
  rcases List.mem_append.mp hi with hi | hi
  · exact prologue_noLabels tp.patterns split.proOk i hi x isLabel
  · obtain ⟨j, found, hfound⟩ := selectCode_label tp isLabel _ 0 cs.upTo split.upToOk hi
    have hj := hfound.1
    have which := hfound.2
    have lt : j < ps.pc := by
      have hlen := (List.getElem?_eq_some_iff.mp hj).1
      simp at hlen
      omega
    simp only [List.getElem?_take, lt, ↓reduceIte] at hj
    rcases which with rfl | hfresh
    · exact spec.noLin j lt hj
    · exact spec.noFresh j lt (by simpa using hfresh)

/-- Evidence that an instruction at `ps.pc` names Lin label `l`, which `findLabel` locates at
index `q`. This is proof-only evidence. -/
public structure LinLabelAt (t : SelTarget) (ps : t.PcSite) (l q : Nat) : Prop where
  /-- the function selects to `ps.instrs` -/
  sel : t.kit.select ps.fn = .ok ps.instrs
  /-- some instruction at `ps.pc` names label `l` -/
  named : ∃ instr, ps.fn.code[ps.pc]? = some instr ∧ l ∈ SelKit.instrLabels instr
  /-- `findLabel` locates label `l` at index `q` -/
  found : Lin.findLabel ps.fn.code l = some q

/-- **A jump to a Lin label lands at the pattern of the label.** -/
public theorem labelIndex_lin {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {ps : t.PcSite} {l q : Nat} (req : t.LinLabelAt ps l q) :
    t.labelIndex ps.instrs l = some (t.patternStart ps.fn q) := by
  obtain ⟨instr, at_, named⟩ := req.named
  have spec : LabelAtSpec t ⟨ps.fn, ps.instrs, q⟩ l 0 :=
    { atFirst :=
        ⟨.label l, (findLabel_spec req.found).1, fun pat hpat => by
          simp only [SelKit.selectInstr, Except.ok.injEq] at hpat
          subst hpat
          simp [labelIndex, laws.ctl_label]⟩
      noLin := (findLabel_spec req.found).2
      noFresh := fun _ _ _ => by
        have := label_lt_freshBase (ps := ps) at_ named
        dsimp only at *
        omega }
  simpa using labelIndex_at ⟨laws, patterns⟩ (ps := ⟨ps.fn, ps.instrs, q⟩) req.sel spec

/-- Evidence that the non-label instruction at `ps.pc` selects to some pattern placing label `l`
first at index `k`. This is proof-only evidence. -/
public structure PatternLabelAt (t : SelTarget) (ps : t.PcSite) (l k : Nat) : Prop where
  /-- the function selects to `ps.instrs` -/
  sel : t.kit.select ps.fn = .ok ps.instrs
  /-- `ps.fn.code[ps.pc]?` is a non-label instruction whose selected pattern places `l` at `k` -/
  patOk :
    ∃ instr pat,
      ps.fn.code[ps.pc]? = some instr ∧
        (∀ x, instr ≠ .label x) ∧
        t.kit.selectInstr (t.kit.ctxOf ps.fn) ps.pc instr = .ok pat ∧ t.labelIndex pat l = some k

/-- **The labels of a pattern of an instruction that is not a label are where the pattern puts
them in the selected code**, so a run of the pattern's own list runs in the selected code. -/
public theorem pattern_labels {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {ps : t.PcSite} {l k : Nat} (req : t.PatternLabelAt ps l k) :
    t.labelIndex ps.instrs l = some (t.patternStart ps.fn ps.pc + k) := by
  obtain ⟨instr, pat, hpatRest⟩ := req.patOk
  have at_ := hpatRest.1
  have notLabel := hpatRest.2.1
  have hpat := hpatRest.2.2.1
  have first := hpatRest.2.2.2
  obtain ⟨i, mem, isLabel⟩ : ∃ i ∈ pat, t.ctl i = .label l := by
    unfold labelIndex at first
    obtain ⟨hk, holds, -⟩ := List.findIdx?_eq_some_iff_getElem.mp first
    refine ⟨pat[k], List.getElem_mem hk, ?_⟩
    cases hctl : t.ctl pat[k] with
    | label l' =>
      simp only [hctl, beq_iff_eq] at holds
      rw [holds]
    | plain
    | jump _
    | branch _ _
    | stop => simp [hctl] at holds
  have fresh :=
    (selectInstr_label ⟨laws, patterns⟩ (p := ⟨t.kit.ctxOf ps.fn, ps.pc, pat⟩)
          ⟨hpat, ⟨i, mem, isLabel⟩⟩).resolve_left
      (notLabel l)
  have spec : LabelAtSpec t ps l k :=
    { atFirst :=
        ⟨instr, at_, fun pat' hpat' => by
          rw [hpat] at hpat'
          cases hpat'
          exact first⟩
      noLin := fun p _ e => by
        have :=
          label_lt_freshBase (ps := ⟨ps.fn, ps.instrs, p⟩) e (l := l) (by simp [SelKit.instrLabels])
        dsimp only at *
        omega
      noFresh := fun _ _ _ => by
        dsimp only at *
        omega }
  exact labelIndex_at ⟨laws, patterns⟩ req.sel spec

/-- A spill slot offset is a multiple of `t.wordBytes`. -/
public theorem spillOffset_mod (t : SelTarget) (frame : Frame t.Reg)
    (hwb : frame.wordBytes = t.wordBytes) (n : Nat) : frame.spillOffset n % t.wordBytes = 0 := by
  simp only [Frame.spillOffset, hwb, ← Nat.mul_add, Nat.mul_mod_right]

/-- A save slot offset is a multiple of `t.wordBytes`. -/
public theorem saveOffset_mod (t : SelTarget) (frame : Frame t.Reg)
    (hwb : frame.wordBytes = t.wordBytes) (i : Nat) : frame.saveOffset i % t.wordBytes = 0 := by
  simp only [Frame.saveOffset, hwb, ← Nat.mul_add, Nat.mul_mod_right]

/-- An incoming stack offset is a multiple of `t.wordBytes` when the frame is 16-byte aligned. -/
public theorem incomingOffset_mod {t : SelTarget} (hbits : t.wordBits = 32 ∨ t.wordBits = 64)
    (frame : Frame t.Reg) (hwb : frame.wordBytes = t.wordBytes) (j : Nat) :
    frame.incomingOffset j % t.wordBytes = 0 := by
  have := frame.stackBytes_aligned
  have hs : frame.stackBytes % t.wordBytes = 0 := by
    rcases hbits with h | h <;> simp [wordBytes, h] at * <;> omega
  simp only [Frame.stackBytes] at hs
  rw [Frame.incomingOffset, hwb, Nat.add_mod, hs, Nat.mul_mod_right]
  simp

end SelTarget

end Millipede.Backend
