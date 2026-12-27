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
@[expose] public def patternStart (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (pc : Nat) : Nat :=
  let ctx := t.kit.ctxOf fn
  ((t.kit.prologue ctx (fn.params.map ctx.spot)).toOption.getD []).length +
    ((t.kit.selectCode ctx 0 (fn.code.take pc)).toOption.getD []).length

/-- The address of the start of the pattern of the Lin instruction at `pc` in placed code. -/
@[expose] public def patternAddr (t : SelTarget) (placement : Placement) (asm : AsmOut) (fn : Lin.Fn (Loc t.Reg))
    (pc : Nat) : BitVec t.wordBits :=
  codeAddr placement asm (t.patternStart fn pc) t.wordBits

/-- What `select` checked of a function it accepts, and the prologue and the patterns its
instructions are made of. This is proof-only evidence. -/
public structure SelectOk (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (instrs : List t.Instr) : Prop where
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
  iterate 7 (split at h; · cases h)
  cases h
  rename_i _ noBad fewResults _ _ fits _ noFault _ pro hpro _ body hbody
  refine
    ⟨fun loc mem => by
      simpa using List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr noBad) loc mem,
      Nat.not_lt.mp fewResults, Nat.not_le.mp fits, Option.eq_none_iff_forall_ne_some.mpr noFault,
      pro, body, hpro, hbody, rfl⟩

/-- The code selected for two pieces of Lin code one after the other is the code of the first
and then the code of the second. -/
private theorem selectCode_append_ok {t : SelTarget} (ctx : SelCtx t.Reg) :
    ∀ (first second : List (Lin.Instr (Loc t.Reg))) (pc : Nat) (code : List t.Instr),
      t.kit.selectCode ctx pc (first ++ second) = .ok code →
        ∃ firstCode secondCode,
          t.kit.selectCode ctx pc first = .ok firstCode ∧
            t.kit.selectCode ctx (pc + first.length) second = .ok secondCode ∧
            code = firstCode ++ secondCode
  | [], _, _, _, h => ⟨[], _, rfl, by simpa using h, rfl⟩
  | _ :: _, _, pc, code, h => by
    simp only [List.cons_append, SelKit.selectCode, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i instrCode hinstr; split at h; · cases h
    rename_i restCode hrest; cases h
    obtain ⟨c1, c2, h1, h2, rfl⟩ := selectCode_append_ok ctx _ _ (pc + 1) restCode hrest
    exact
      ⟨instrCode ++ c1, c2, by
        simp [SelKit.selectCode, hinstr, h1, bind, Except.bind, pure, Except.pure], by
        rw [← h2]; congr 1; simp; omega, by simp⟩

/-- The selected code splits at the pattern of the instruction at `pc`: the prologue, the code of
the instructions before `pc`, the pattern, and the code after it. -/
private theorem code_split {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (h : t.kit.select fn = .ok instrs) {pc : Nat} {instr : Lin.Instr (Loc t.Reg)}
    (hget : fn.code[pc]? = some instr) :
    ∃ pro upTo pat after,
      t.kit.prologue (t.kit.ctxOf fn) (fn.params.map (t.kit.ctxOf fn).spot) = .ok pro ∧
        t.kit.selectCode (t.kit.ctxOf fn) 0 (fn.code.take pc) = .ok upTo ∧
        t.kit.selectInstr (t.kit.ctxOf fn) pc instr = .ok pat ∧
        t.kit.selectCode (t.kit.ctxOf fn) 0 (fn.code.take (pc + 1)) = .ok (upTo ++ pat) ∧
        instrs = pro ++ upTo ++ pat ++ after := by
  obtain ⟨-, -, -, -, pro, body, hpro, hbody, rfl⟩ := select_ok h
  have hpc : pc < fn.code.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨upTo', after, hupTo', -, rfl⟩ :=
    selectCode_append_ok _ (fn.code.take (pc + 1)) (fn.code.drop (pc + 1)) 0 body
      (by
        rw [List.take_append_drop]; exact hbody)
  have hsplit : fn.code.take (pc + 1) = fn.code.take pc ++ [instr] := by
    rw [List.take_add_one, hget, Option.toList_some]
  obtain ⟨upTo, pat, hupTo, hpat, rfl⟩ := selectCode_append_ok _ _ _ 0 upTo' (hsplit ▸ hupTo')
  simp only [SelKit.selectCode, bind, Except.bind, pure, Except.pure, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hpc), Nat.zero_add] at hpat
  split at hpat; · cases hpat
  rename_i v hv
  simp only [List.append_nil, Except.ok.injEq] at hpat; subst hpat
  exact ⟨pro, upTo, v, after, hpro, hupTo, hv, hupTo', by simp⟩

/-- **The pattern of a Lin instruction sits at `patternStart`.** The instructions `select` gives
are the code before `patternStart fn pc`, the pattern of the Lin instruction at `pc`, and the code
after it, and the pattern of the next instruction starts right after this one. -/
public theorem pattern_at {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (h : t.kit.select fn = .ok instrs) {pc : Nat} {instr : Lin.Instr (Loc t.Reg)}
    (hget : fn.code[pc]? = some instr) :
    ∃ pat,
      t.kit.selectInstr (t.kit.ctxOf fn) pc instr = .ok pat ∧
        (∃ before after, instrs = before ++ pat ++ after ∧ before.length = t.patternStart fn pc) ∧
        PieceAt instrs pat (t.patternStart fn pc) ∧
        t.patternStart fn (pc + 1) = t.patternStart fn pc + pat.length := by
  obtain ⟨pro, upTo, pat, after, hpro, hupTo, hpat, hnext, rfl⟩ := code_split h hget
  have start : t.patternStart fn pc = (pro ++ upTo).length := by
    simp [patternStart, hpro, hupTo, Except.toOption]
  exact
    ⟨pat, hpat, ⟨pro ++ upTo, after, rfl, start.symm⟩, fun i hi => by
      rw [start, List.append_assoc (pro ++ upTo), List.getElem?_append_right (by simp),
        List.getElem?_append_left (by simpa using hi)];
      simp, by
      rw [start]; simp [patternStart, hpro, hnext, Except.toOption]; omega⟩

/-! ## Liveness holds only locations the code reads -/

private theorem mem_insertSorted {x n : Nat} {l : List Nat} : x ∈ insertSorted n l ↔ x = n ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons _ _ ih =>
    simp only [insertSorted]; split
    · simp [List.mem_cons]
    · split
      · simp [*, List.mem_cons]
      · simp [ih, List.mem_cons, or_left_comm]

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

private theorem mem_liveOutOf {code : List (Lin.Instr Nat)} {live : Array (List Nat)} {pc x : Nat}
    {instr : Lin.Instr Nat} (h : x ∈ liveOutOf code live pc instr) :
    ∃ slots ∈ live.toList, x ∈ slots := by
  unfold liveOutOf at h
  suffices
    ∀ (qs init : List Nat),
      x ∈ qs.foldl (fun acc q => unionSorted (live.getD q []) acc) init →
        x ∈ init ∨ ∃ slots ∈ live.toList, x ∈ slots
    by simpa using this _ _ h
  intro qs;
  induction qs with
  | nil => exact fun _ h => .inl h
  | cons q _ ih =>
    intro init h; rcases ih _ h with h | h
    · rcases (mem_unionSorted _ _).mp h with h | h
      · unfold Array.getD at h; split at h
        · exact .inr ⟨_, Array.getElem_mem_toList .., h⟩
        · simp at h
      · exact .inl h
    · exact .inr h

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
        rw [this.2]; exact List.getElem_mem _)
      live used
  intro items;
  induction items with
  | nil => exact fun _ _ h => h
  | cons item _ ih =>
    intro inCode acc h; apply ih (fun i hi => inCode i (by simp [hi]))
    intro slots hslots x hx
    simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hslots
    rcases List.mem_or_eq_of_mem_set hslots with hslots | rfl
    · exact h slots hslots x hx
    simp only [mem_unionSorted, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · exact ⟨item.1, inCode item (by simp), hx⟩
    · obtain ⟨s, hs, hxs⟩ := mem_liveOutOf (List.mem_filter.mp hx).1; exact h s hs x hxs

private theorem liveness_used (code : List (Lin.Instr Nat)) :
    ∀ slots ∈ liveness code, ∀ x ∈ slots, ∃ instr ∈ code, x ∈ usesOf instr := by
  unfold liveness
  suffices ∀ fuel live, LiveUsed code live → LiveUsed code (livenessIter code fuel live) from
    this _ _
      (fun _ h => by
        simp at h; obtain ⟨_, rfl⟩ := h; simp)
  intro fuel;
  induction fuel with
  | zero => exact fun _ h => h
  | succ _ ih =>
    intro live h; simp only [livenessIter]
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
    | (congr 1; omega)
    | (have := laws.regNum_lt ‹t.Reg›; omega)

/-- A location is among the numbered ones exactly when its number is. -/
public theorem contains_map_locIndex {t : SelTarget} (laws : t.Laws) {locs : List (Loc t.Reg)}
    {loc : Loc t.Reg} :
    (locs.map t.kit.locIndex).contains (t.kit.locIndex loc) = true ↔ loc ∈ locs := by
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨l, hl, e⟩ => locIndex_inj laws e ▸ hl, fun h => ⟨loc, h, rfl⟩⟩

/-- The numbered code of a function's liveness. -/
public theorem ctxOf_live_code {t : SelTarget} (fn : Lin.Fn (Loc t.Reg)) :
    (t.kit.ctxOf fn).live.code = fn.code.map (instrIndex t.kit.locIndex) :=
  rfl

/-- **Every live location is one selection accepts.** Liveness holds only locations that some
instruction reads, and `select` checked those. -/
public theorem live_locOk {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (ok : t.SelectOk fn instrs) {pc : Nat} {loc : Loc t.Reg}
    (live : ((t.kit.ctxOf fn).live.liveBefore pc).contains (t.kit.locIndex loc) = true) :
    t.kit.locOk fn loc = true := by
  simp only [SelKit.ctxOf, LiveInfo.ofFn, LiveInfo.liveBefore, List.contains_iff_mem] at live
  obtain ⟨slots, hslots, hx⟩ :
    ∃ slots ∈ liveness (fn.code.map (instrIndex t.kit.locIndex)), t.kit.locIndex loc ∈ slots := by
    rw [List.getD_eq_getElem?_getD] at live
    cases h : (liveness (fn.code.map (instrIndex t.kit.locIndex)))[pc]? <;> simp only [h] at live
    · simp at live
    · exact ⟨_, List.mem_of_getElem? h, live⟩
  obtain ⟨_, hnum, huse⟩ := liveness_used _ slots hslots _ hx
  obtain ⟨instr, hinstr, rfl⟩ := List.mem_map.mp hnum; rw [usesOf_instrIndex] at huse
  obtain ⟨loc', hloc', e⟩ := List.mem_map.mp huse; rw [← locIndex_inj laws e]
  exact
    ok.locs _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨instr, hinstr, List.mem_append_left _ hloc'⟩))

/-- An operand whose location is live is one selection accepts. -/
public theorem operandOk_of_live {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {instrs : List t.Instr} (ok : t.SelectOk fn instrs) {pc : Nat}
    (op : Lin.Operand (Loc t.Reg))
    (live :
      ∀ loc,
        op = .loc loc →
          ((t.kit.ctxOf fn).live.liveBefore pc).contains (t.kit.locIndex loc) = true) :
    t.OperandOk (t.frameOf fn) op := by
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
  simp only [LiveInfo.check] at check; split at check; · cases check
  rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at check
  exact check (instr, pc) (List.mem_zipIdx_iff_getElem?.mpr at_)

public theorem liveAt {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (ok : t.SelectOk fn instrs) {pc : Nat} {instr : Lin.Instr (Loc t.Reg)}
    (at_ : fn.code[pc]? = some instr) : t.LiveAt fn pc instr := by
  have none :=
    faultAt_of_check ok.live (pc := pc) (instr := instrIndex t.kit.locIndex instr)
      (by simp [ctxOf_live_code, at_])
  simp only [LiveInfo.faultAt] at none
  split at none; · cases none
  rename_i noRead; split at none; · cases none
  rename_i closed
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_false, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at noRead closed
  refine
    ⟨fun loc h =>
      noRead _
        (by
          rw [usesOf_instrIndex]; exact List.mem_map_of_mem h),
      fun q hq loc live =>
      (Classical.em _).elim .inr fun before => .inl (Classical.byContradiction fun notDef => ?_)⟩
  have hnot :=
    closed (t.kit.locIndex loc) (List.mem_flatMap.mpr ⟨q, hq, List.contains_iff_mem.mp live⟩)
      (by
        rw [defsOf_instrIndex];
        exact Bool.eq_false_iff.mpr fun h => notDef ((contains_map_locIndex laws).mp h))
  exact absurd hnot before

/-- A location live before a successor of an instruction is live after it. -/
public theorem liveAfterAt_of_succ {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {pc q : Nat}
    {instr : Lin.Instr (Loc t.Reg)} (at_ : fn.code[pc]? = some instr)
    (succ : q ∈ successors (t.kit.ctxOf fn).live.code pc (instrIndex t.kit.locIndex instr))
    {loc : Loc t.Reg}
    (live : ((t.kit.ctxOf fn).live.liveBefore q).contains (t.kit.locIndex loc) = true) :
    (t.kit.ctxOf fn).live.liveAfterAt pc (t.kit.locIndex loc) = true := by
  have code : (t.kit.ctxOf fn).live.code[pc]? = some (instrIndex t.kit.locIndex instr) := by
    simp [ctxOf_live_code, at_]
  simp only [LiveInfo.liveAfterAt, code, LiveInfo.liveAfter, List.contains_iff_mem,
    List.mem_flatMap]
  exact ⟨q, succ, by simpa using live⟩

/-- Labels are found in the numbered code where they are in the code. -/
public theorem findLabel_instrIndex {R : Type} (index : Loc R → Nat) (l : Nat)
    (code : List (Lin.Instr (Loc R))) :
    Lin.findLabel (code.map (instrIndex index)) l = Lin.findLabel code l := by
  induction code with
  | nil => rfl
  | cons instr rest ih => cases instr <;> simp [Lin.findLabel, instrIndex, ih]

/-! ## Where a label is in the selected code -/

public theorem NoLabels.append {t : SelTarget} {first second : List t.Instr} (one : t.NoLabels first)
    (two : t.NoLabels second) : t.NoLabels (first ++ second) := by
  intro instr h; rcases List.mem_append.mp h with h | h
  · exact one instr h
  · exact two instr h

public theorem NoLabels.flatMap {t : SelTarget} {α : Type} {xs : List α} {f : α → List t.Instr}
    (each : ∀ x ∈ xs, t.NoLabels (f x)) : t.NoLabels (xs.flatMap f) := by
  intro instr h; obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h; exact each x hx instr h

public theorem NoLabels.single {t : SelTarget} {instr : t.Instr} (h : ∀ l, t.ctl instr ≠ .label l) :
    t.NoLabels [instr] := by
  intro i hi; cases List.mem_singleton.mp hi; exact h

/-- The code of a parallel move defines no label. -/
private theorem parallelMove_noLabels {t : SelTarget} (patterns : t.Patterns)
    {moves : List (Move (Spot t.Reg))} {code : List t.Instr}
    (h : t.kit.parallelMove t.kit.temp moves = .ok code) : t.NoLabels code := by
  simp only [MoveKit.parallelMove, Functor.map, Except.map] at h
  iterate 3 (split at h; · cases h)
  cases hmap : parallelMoveGo (Spot.reg t.kit.temp) _ _ <;> rw [hmap] at h <;> cases h
  exact NoLabels.flatMap fun move _ => patterns.moveTo_noLabels _ _

/-- The pattern of a call is an ordinary call's, or the pattern of a call of a C function whose
result goes through a hidden pointer when the target has one. -/
public theorem selectCallAt_cases {t : SelTarget} {ctx : SelCtx t.Reg} {pc : Nat} {sym : String}
    {args : List (Src (Spot t.Reg))} {dsts : List (Loc t.Reg)} {pat : List t.Instr}
    (h : t.kit.selectCallAt ctx pc sym args dsts = .ok pat) :
    ((t.kit.conv.hiddenArgs.isSome → ctx.hiddenCalls.contains sym = false) ∧
        t.kit.selectCall ctx sym args (dsts.map ctx.spot) = .ok pat) ∨
      ∃ regs,
        t.kit.conv.hiddenArgs = some regs ∧
          ctx.hiddenCalls.contains sym = true ∧
          t.kit.selectCallHidden ctx pc regs sym args dsts = .ok pat := by
  unfold SelKit.selectCallAt at h
  split at h
  · split at h
    · exact .inr ⟨_, ‹_›, ‹_›, h⟩
    · exact .inl ⟨fun _ => Bool.eq_false_iff.mpr ‹_›, h⟩
  · exact
      .inl
        ⟨fun hs => by
          rename_i hnone; simp [hnone] at hs, h⟩

/-- The only label in the pattern of an instruction at `pc` is the instruction's own, when it is
a label, or the pattern's fresh label `freshBase + pc`. -/
private theorem selectInstr_label {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {ctx : SelCtx t.Reg} {pc : Nat} {instr : Lin.Instr (Loc t.Reg)} {pat : List t.Instr}
    (h : t.kit.selectInstr ctx pc instr = .ok pat) {x : Nat} {i : t.Instr} (mem : i ∈ pat)
    (isLabel : t.ctl i = .label x) : instr = .label x ∨ x = ctx.freshBase + pc := by
  have pieces := patterns.pieces_noLabels ctx
  have moveNo := patterns.moveTo_noLabels
  have stop : ∀ j, t.ctl j = .stop → t.NoLabels [j] := fun j hj =>
    NoLabels.single fun l e => by
      rw [hj] at e; cases e
  -- every pattern but a label's and a binary operation's defines no label
  suffices no : instr = .label x ∨ x = ctx.freshBase + pc ∨ t.NoLabels pat
    by
    rcases no with no | no | no
    · exact .inl no
    · exact .inr no
    · exact absurd isLabel (no i mem x)
  cases instr
  case mov =>
    cases h; exact .inr (.inr (moveNo _ _))
  case bin =>
    cases h; exact .inr (.inl (patterns.bin_labels _ _ _ _ _ _ i mem x isLabel))
  case frameAddr => exact .inr (.inr (pieces.1 _ _ _ h))
  case load => exact .inr (.inr (pieces.2.1 _ _ _ _ _ h))
  case store => exact .inr (.inr (pieces.2.2.1 _ _ _ _ _ h))
  case loadIdx => exact .inr (.inr ((patterns.idx_noLabels ctx).1 _ _ _ _ _ _ _ h))
  case storeIdx => exact .inr (.inr ((patterns.idx_noLabels ctx).2 _ _ _ _ _ _ _ h))
  case jcmp =>
    cases h; exact .inr (.inr (pieces.2.2.2.2.1 _ _ _ _))
  case tick =>
    cases h; exact .inr (.inr fun _ hm => absurd hm List.not_mem_nil)
  case jmp =>
    cases h
    exact
      .inr
        (.inr
          (NoLabels.single fun l e => by
            rw [laws.ctl_jmp] at e; cases e))
  case label l =>
    cases h
    simp only [List.mem_singleton] at mem; subst mem; rw [laws.ctl_label] at isLabel
    cases isLabel; exact .inl rfl
  case jnz cond l =>
    refine .inr (.inr ?_)
    simp only [SelKit.selectInstr] at h
    split at h
    · cases h; split
      · exact fun _ hm => absurd hm List.not_mem_nil
      · exact
          NoLabels.single fun l e => by
            rw [laws.ctl_jmp] at e; cases e
    · cases h; exact pieces.2.2.2.1 _ _
  case call =>
    refine .inr (.inr ?_)
    have stackNo : ∀ regs args, t.NoLabels (t.kit.stackArgCode regs args) := fun _ _ =>
      NoLabels.flatMap fun _ _ => moveNo _ _
    rcases selectCallAt_cases h with ⟨-, h⟩ | ⟨_, -, -, h⟩
    · simp only [SelKit.selectCall, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
      iterate 4 (split at h; · cases h)
      cases h
      exact
        (((stackNo _ _).append (parallelMove_noLabels patterns ‹_›)).append
              (stop _ (laws.ctl_call _))).append
          (parallelMove_noLabels patterns ‹_›)
    · simp only [SelKit.selectCallHidden, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
      iterate 2 (split at h; · cases h)
      cases h
      exact
        ((stackNo _ _).append (parallelMove_noLabels patterns ‹_›)).append
          (stop _ (laws.ctl_call _))
  case syscall =>
    refine .inr (.inr ?_)
    simp only [SelKit.selectInstr, SelKit.selectSyscall, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    cases h
    exact
      (((((NoLabels.flatMap fun _ _ => moveNo _ _).append (pieces.2.2.2.2.2.1 _ _ ‹_›)).append
                    (stop _ laws.ctl_trap)).append
                pieces.2.2.2.2.2.2.1).append
            (NoLabels.flatMap fun _ _ => moveNo _ _)).append
        (moveNo _ _)
  case ret =>
    refine .inr (.inr ?_)
    simp only [SelKit.selectInstr, SelKit.selectRet, bind, Except.bind, pure, Except.pure,
      SelCtx.refuse] at h
    iterate 2 (split at h; · cases h)
    cases h
    exact
      ((parallelMove_noLabels patterns ‹_›).append (pieces.2.2.2.2.2.2.2.2 _)).append
        (stop _ laws.ctl_ret)

/-- The prologue defines no label. -/
private theorem prologue_noLabels {t : SelTarget} (patterns : t.Patterns) {ctx : SelCtx t.Reg}
    {params : List (Spot t.Reg)} {code : List t.Instr} (h : t.kit.prologue ctx params = .ok code) :
    t.NoLabels code := by
  simp only [SelKit.prologue, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  iterate 2 (split at h; · cases h)
  cases h
  exact
    ((patterns.pieces_noLabels ctx).2.2.2.2.2.2.2.1 _).append (parallelMove_noLabels patterns ‹_›)

/-- A label in the code selected for a list of instructions comes from one of them: it is that
instruction's own label or its pattern's fresh label. -/
private theorem selectCode_label {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {ctx : SelCtx t.Reg} {x : Nat} {i : t.Instr} (isLabel : t.ctl i = .label x) :
    ∀ (code : List (Lin.Instr (Loc t.Reg))) (start : Nat) (out : List t.Instr),
      t.kit.selectCode ctx start code = .ok out →
        i ∈ out →
        ∃ p instr, code[p]? = some instr ∧ (instr = .label x ∨ x = ctx.freshBase + (start + p))
  | [], _, out, h, mem => by
    simp only [SelKit.selectCode, Except.ok.injEq] at h; subst h; simp at mem
  | instr :: rest, start, out, h, mem => by
    simp only [SelKit.selectCode, bind, Except.bind, pure, Except.pure] at h
    iterate 2 (split at h; · cases h)
    rename_i pat hpat _ restCode hrest; cases h
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨0, instr, rfl, by simpa using selectInstr_label laws patterns hpat mem isLabel⟩
    · obtain ⟨p, found, hp, which⟩ :=
        selectCode_label laws patterns isLabel rest (start + 1) restCode hrest mem
      exact ⟨p + 1, found, by simpa using hp, which.imp id fun e => by omega⟩

/-- The first `label l` of a Lin function is where `findLabel` finds it. -/
private theorem findLabel_spec {L : Type} [DecidableEq L] {l : Nat} :
    ∀ {code : List (Lin.Instr L)} {q : Nat},
      Lin.findLabel code l = some q →
        code[q]? = some (.label l) ∧ ∀ p, p < q → code[p]? ≠ some (.label l)
  | [], _, h => by simp [Lin.findLabel] at h
  | instr :: rest, q, h => by
    by_cases here : instr = .label l
    · subst here; simp only [Lin.findLabel, ↓reduceIte, Option.some.injEq] at h; subst h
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
private theorem label_lt_freshBase {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {pc : Nat}
    {instr : Lin.Instr (Loc t.Reg)} (at_ : fn.code[pc]? = some instr) {l : Nat}
    (mem : l ∈ SelKit.instrLabels instr) : l < (t.kit.ctxOf fn).freshBase := by
  have :=
    le_foldr_max (l := fn.code.flatMap SelKit.instrLabels)
      (List.mem_flatMap.mpr ⟨instr, List.mem_of_getElem? at_, mem⟩)
  simp only [SelKit.ctxOf]; omega

/-- The index of a label in code with no such label before a piece is its index in the piece,
past what comes before. -/
public theorem labelIndex_append {t : SelTarget} {before pat after : List t.Instr} {x k : Nat}
    (none : ∀ i ∈ before, t.ctl i ≠ .label x) (first : t.labelIndex pat x = some k) :
    t.labelIndex (before ++ pat ++ after) x = some (before.length + k) := by
  unfold labelIndex at first ⊢
  rw [List.append_assoc, List.findIdx?_append, List.findIdx?_eq_none_iff.mpr fun i hi => ?_,
    List.findIdx?_append, first]
  · simp; omega
  · cases h : t.ctl i with
    | label l' => exact beq_false_of_ne (fun e => none i hi (e ▸ h))
    | plain
    | jump _
    | branch _ _
    | stop => simp

/-- **Where a label is in the selected code.** When the pattern of the instruction at `pc` holds
label `x` first at index `k`, and no instruction before `pc` is `label x` or has `x` as its fresh
label, the selected code holds label `x` first at `patternStart fn pc + k`. -/
private theorem labelIndex_at {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (h : t.kit.select fn = .ok instrs) {pc : Nat}
    {instr : Lin.Instr (Loc t.Reg)} (at_ : fn.code[pc]? = some instr) {x k : Nat}
    (first :
      ∀ pat, t.kit.selectInstr (t.kit.ctxOf fn) pc instr = .ok pat → t.labelIndex pat x = some k)
    (noLin : ∀ p, p < pc → fn.code[p]? ≠ some (.label x))
    (noFresh : ∀ p, p < pc → x ≠ (t.kit.ctxOf fn).freshBase + p) :
    t.labelIndex instrs x = some (t.patternStart fn pc + k) := by
  obtain ⟨pro, upTo, pat, after, hpro, hupTo, hpat, -, rfl⟩ := code_split h at_
  rw [show t.patternStart fn pc = (pro ++ upTo).length by
      simp [patternStart, hpro, hupTo, Except.toOption]]
  refine labelIndex_append (fun i hi isLabel => ?_) (first pat hpat)
  rcases List.mem_append.mp hi with hi | hi
  · exact prologue_noLabels patterns hpro i hi x isLabel
  · obtain ⟨j, found, hj, which⟩ := selectCode_label laws patterns isLabel _ 0 upTo hupTo hi
    have lt : j < pc := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
    simp only [List.getElem?_take, lt, ↓reduceIte] at hj
    exact which.elim (fun e => noLin j lt (e ▸ hj)) fun e => noFresh j lt (by simpa using e)

/-- **A jump to a Lin label lands at the pattern of the label.** -/
public theorem labelIndex_lin {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (h : t.kit.select fn = .ok instrs) {pc : Nat}
    {instr : Lin.Instr (Loc t.Reg)} (at_ : fn.code[pc]? = some instr) {l : Nat}
    (named : l ∈ SelKit.instrLabels instr) {q : Nat} (found : Lin.findLabel fn.code l = some q) :
    t.labelIndex instrs l = some (t.patternStart fn q) := by
  simpa using
    labelIndex_at laws patterns h (findLabel_spec found).1 (k := 0)
      (fun pat hpat => by
        simp only [SelKit.selectInstr, Except.ok.injEq] at hpat; subst hpat
        simp [labelIndex, laws.ctl_label])
      (findLabel_spec found).2 fun _ _ _ => by
      have := label_lt_freshBase at_ named; omega

/-- **The labels of a pattern of an instruction that is not a label are where the pattern puts
them in the selected code**, so a run of the pattern's own list runs in the selected code. -/
public theorem pattern_labels {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (h : t.kit.select fn = .ok instrs) {pc : Nat}
    {instr : Lin.Instr (Loc t.Reg)} (at_ : fn.code[pc]? = some instr)
    (notLabel : ∀ x, instr ≠ .label x) {pat : List t.Instr}
    (hpat : t.kit.selectInstr (t.kit.ctxOf fn) pc instr = .ok pat) :
    ∀ l k,
      t.labelIndex pat l = some k → t.labelIndex instrs l = some (t.patternStart fn pc + k) := by
  intro l k first
  obtain ⟨i, mem, isLabel⟩ : ∃ i ∈ pat, t.ctl i = .label l := by
    unfold labelIndex at first
    obtain ⟨hk, holds, -⟩ := List.findIdx?_eq_some_iff_getElem.mp first
    refine ⟨pat[k], List.getElem_mem hk, ?_⟩
    cases hctl : t.ctl pat[k] with
    | label l' =>
      simp only [hctl, beq_iff_eq] at holds; exact holds ▸ rfl
    | plain
    | jump _
    | branch _ _
    | stop => simp [hctl] at holds
  have fresh := (selectInstr_label laws patterns hpat mem isLabel).resolve_left (notLabel l)
  refine
    labelIndex_at laws patterns h at_
      (fun pat' hpat' => by
        rw [hpat] at hpat'; cases hpat'; exact first)
      (fun p _ e => by
        have := label_lt_freshBase e (l := l) (by simp [SelKit.instrLabels]); omega)
      fun _ _ e => by omega

/-- A spill slot offset is a multiple of `t.wordBytes`. -/
public theorem spillOffset_mod (t : SelTarget) (frame : Frame t.Reg)
    (hwb : frame.wordBytes = t.wordBytes) (n : Nat) :
    frame.spillOffset n % t.wordBytes = 0 := by
  simp only [Frame.spillOffset, hwb, ← Nat.mul_add, Nat.mul_mod_right]

/-- A save slot offset is a multiple of `t.wordBytes`. -/
public theorem saveOffset_mod (t : SelTarget) (frame : Frame t.Reg)
    (hwb : frame.wordBytes = t.wordBytes) (i : Nat) :
    frame.saveOffset i % t.wordBytes = 0 := by
  simp only [Frame.saveOffset, hwb, ← Nat.mul_add, Nat.mul_mod_right]

/-- An incoming stack offset is a multiple of `t.wordBytes` when the frame is 16-byte aligned. -/
public theorem incomingOffset_mod {t : SelTarget} (hbits : t.wordBits = 32 ∨ t.wordBits = 64)
    (frame : Frame t.Reg) (hwb : frame.wordBytes = t.wordBytes) (j : Nat) :
    frame.incomingOffset j % t.wordBytes = 0 := by
  have := frame.stackBytes_aligned
  have hs : frame.stackBytes % t.wordBytes = 0 := by
    rcases hbits with h | h <;> simp [wordBytes, h] at * <;> omega
  simp only [Frame.stackBytes] at hs
  rw [Frame.incomingOffset, hwb, Nat.add_mod, hs, Nat.mul_mod_right]; simp

end SelTarget

end Millipede.Backend
