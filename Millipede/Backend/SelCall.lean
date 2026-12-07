module

public import Millipede.Backend.SelReturn

/-!
# The pattern of a call

`call_pattern` proves that the pattern of a Lin `call` simulates Lin's step on the machine. The
pattern stores the arguments past the argument registers to the outgoing words of the frame,
moves the others to the argument registers at once, calls the symbol, and moves the result words
to the destinations at once. `call_args_run` places the arguments, `call_runs` runs the call and
the callee with the target's `Patterns.call_step` or `Patterns.ccall_step`, reaching the callee
only through `CalleesRealise`, `agrees_after_callee` keeps the frame across the callee, and
`agrees_after_call` gives agreement with Lin's state after the call.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Lin's step at a call or a system call -/

/-- Lin's step at a call or a system call of a placed selected function, from a machine state at
the start of the instruction's pattern that agrees with Lin's state. This is proof-only
evidence. -/
structure CallStepAt (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin lin' : Lin.State (Loc t.Reg) 64) (mach : t.State) : Prop where
  /-- the function is selected, assembled and placed, and its callees realise their meanings -/
  placed : t.SelPlaced image
  /-- the machine is at the start of the pattern of Lin's next instruction and agrees with Lin -/
  at_ : t.AtPattern image frameAt lin mach
  /-- the call's stack holds the function's frame and its callees' stacks -/
  stack : t.stackNeed image.placement image.fn ≤ frameAt.top - frameAt.low
  /-- the call's stack starts at least the stack of a return address above zero -/
  low : t.retBytes ≤ frameAt.low
  /-- Lin steps from `lin` to `lin'`, with some junk words for the destroyed locations -/
  step : ∃ junk, Lin.step (t.frameSetting image.env image.calls image.fn frameAt junk)
    image.fn.code lin = some (.running lin')

/-- The machine answers Lin's step at a call or a system call: it runs `steps` steps from `mach`
to `mach'`, keeping the stack pointer in the call's stack, and reaches the start of the next
pattern in a state that agrees with Lin's state after the step, or ends the process at an `exit`
whose events begin Lin's. -/
def CallStepDone (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt)
    (lin' : Lin.State (Loc t.Reg) 64) (mach : t.State) (steps : Nat) (mach' : t.State) : Prop :=
  t.stepN image.env steps mach = some mach' ∧
    t.SpWithin image.env mach steps frameAt.low frameAt.top ∧
    (t.AtPattern image frameAt lin' mach' ∨
      t.ExitedEarly { results := [], mem := lin'.mem, world := lin'.world } mach')

/-- An early exit stays one against an outcome whose events extend the outcome's. -/
theorem ExitedEarly.extend {t : SelTarget} {outcome outcome' : CallOutcome 64} {final : t.State}
    (exit : t.ExitedEarly outcome final) (world : outcome.world <+: outcome'.world) :
    t.ExitedEarly outcome' final :=
  ⟨exit.ended, exit.eventsPrefix.trans world, exit.lastExits⟩

/-- A run of the machine from `mach` that reaches the address of the instruction of index `index`
of the selected code, running, with the code placed and the stack pointer in the call's stack.
This is proof-only evidence. -/
structure Reached (t : SelTarget) (image : t.SelImage) (frameAt : t.FrameAt) (mach : t.State)
    (steps index : Nat) (mid : t.State) : Prop where
  /-- the machine runs from `mach` to `mid` -/
  ran : t.stepN image.env steps mach = some mid
  /-- the stack pointer stays in the call's stack -/
  within : t.SpWithin image.env mach steps frameAt.low frameAt.top
  /-- `mid` is at the instruction -/
  pc : t.pc mid = codeAddr image.placement image.asm index
  /-- the process is running -/
  running : t.exitStatus mid = none
  /-- the code is placed -/
  codeIn : t.CodeIn image.env (t.mem mid) image.placement.code

/-- **The machine answers Lin's step** when a run reaches an instruction from which `stepCode`
runs to the start of the next pattern, in a state that agrees with Lin's state after the step. -/
theorem Reached.done {t : SelTarget} (laws : t.Laws) {image : t.SelImage} (placed : t.SelPlaced image)
    {frameAt : t.FrameAt} {lin' : Lin.State (Loc t.Reg) 64} {mach mid after : t.State}
    {steps index : Nat} (reached : t.Reached image frameAt mach steps index mid)
    (run : t.CodeStepsIn image.instrs frameAt.low frameAt.top index mid
      (t.patternStart image.fn lin'.pc) after)
    (agrees : t.Agrees (t.kit.ctxOf image.fn) frameAt lin' after) :
    ∃ steps mach', t.CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨more, hmore, within⟩ := run.machine laws (placed.placedIn reached.codeIn)
    reached.running agrees.spIn
  have self : t.withPc mid (codeAddr image.placement image.asm index) = mid := by
    rw [← reached.pc, laws.withPc_pc]
  rw [self] at hmore within
  have kept := MemKept.of_stepN laws more hmore
  exact ⟨steps + more, t.withPc after (codeAddr image.placement image.asm
    (t.patternStart image.fn lin'.pc)), by rw [stepN_add, reached.ran, Option.bind_some]; exact hmore,
    reached.within.append reached.ran within,
    .inl ⟨((placed.placedIn reached.codeIn).of_kept kept).codeIn, agrees.withPc laws _,
      laws.pc_withPc _ _⟩⟩

/-- An index past every instruction of a function, where no location is live. -/
def pastCode (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) : Nat :=
  (t.kit.ctxOf fn).live.before.length

theorem liveBefore_pastCode (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) :
    (t.kit.ctxOf fn).live.liveBefore (t.pastCode fn) = [] := by
  simp [LiveInfo.liveBefore, pastCode]

/-- What Lin's step at a call does: the call environment gives an outcome, the destinations take
its result words over the words a call keeps or the junk words of the call, and the memory and the
events are the outcome's. -/
theorem lin_step_call {L : Type} [DecidableEq L] {setting : Lin.Setting L 64}
    {code : List (Lin.Instr L)} {lin lin' : Lin.State L 64} {sym : String}
    {args : List (Lin.Operand L)} {dsts : List L} (hget : code[lin.pc]? = some (.call sym args dsts))
    (h : Lin.step setting code lin = some (.running lin')) :
    ∃ outcome vals, setting.calls sym lin.world (Lin.Operand.evalList lin.vals args) lin.mem =
        some outcome ∧
      Lin.setVals (fun l => if setting.clobbered l then setting.junk (lin.calls + 1) l
        else lin.vals l) dsts outcome.results = some vals ∧
      lin' = { lin with pc := lin.pc + 1, vals, mem := outcome.mem, world := outcome.world,
                        calls := lin.calls + 1 } := by
  simp only [Lin.step, hget] at h
  split at h; · cases h
  simp only [Option.map_eq_some_iff, Lin.Config.running.injEq] at h
  obtain ⟨vals, hvals, rfl⟩ := h
  exact ⟨_, vals, by assumption, hvals, rfl⟩

/-- Liveness that passes the check at a call has no location of `clobbered` live after the call
unless the call writes it. -/
theorem faultAt_call {info : LiveInfo} {clobbered : List Nat} {pc : Nat} {sym : String}
    {args : List (Lin.Operand Nat)} {dsts : List Nat}
    (h : info.faultAt clobbered pc (.call sym args dsts) = none) :
    (info.liveAfter pc (.call sym args dsts)).any
      (fun l => clobbered.contains l && !dsts.contains l) = false := by
  revert h
  simp only [LiveInfo.faultAt]
  cases (info.liveAfter pc (.call sym args dsts)).any (fun l => clobbered.contains l && !dsts.contains l)
  · simp
  · intro h; split at h; · cases h
    split at h <;> simp at h

/-- **What is live after a call.** A location live after a call is one of its destinations, or it
was live before the call and is not a caller-saved register, which the liveness check refuses. -/
theorem live_after_call {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {instrs : List t.Instr} (ok : t.SelectOk fn instrs) {pc : Nat} {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : fn.code[pc]? = some (.call sym args dsts)) {loc : Loc t.Reg}
    (live : ((t.kit.ctxOf fn).live.liveBefore (pc + 1)).contains (t.kit.locIndex loc) = true) :
    loc ∈ dsts ∨ (((t.kit.ctxOf fn).live.liveBefore pc).contains (t.kit.locIndex loc) = true ∧
      ∀ r, loc = .reg r → r ∉ t.kit.conv.callerSaved) := by
  have succ : pc + 1 ∈ successors (t.kit.ctxOf fn).live.code pc
      (instrIndex t.kit.locIndex (.call sym args dsts)) := by simp [instrIndex, successors]
  rcases (liveAt laws ok hget).after (pc + 1) succ loc live with hdef | hbefore
  · exact .inl (by simpa [defsOf] using hdef)
  by_cases hd : loc ∈ dsts
  · exact .inl hd
  refine .inr ⟨hbefore, fun r hr hcaller => hd ?_⟩
  subst hr
  -- the liveness check refuses a caller-saved register live after the call and not written by it
  have noKill := faultAt_call (faultAt_of_check ok.live (pc := pc)
    (instr := instrIndex t.kit.locIndex (.call sym args dsts)) (by simp [ctxOf_live_code, hget]))
  simp only [List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and,
    Bool.not_eq_false] at noKill
  have := noKill (t.kit.locIndex (.reg r))
    (List.mem_flatMap.mpr ⟨pc + 1, by simp [successors], List.contains_iff_mem.mp live⟩)
    (List.contains_iff_mem.mpr (List.mem_map_of_mem hcaller))
  exact (contains_map_locIndex laws).mp this

/-! ## Moves around a call -/

/-- Spots a set of moves may name are apart when their registers are not scratch registers but the
temporary and their frame words lie in the frame at multiples of eight. -/
theorem SpotsApart.of_frame {t : SelTarget} {place : t.MoveSpots}
    (noWrap : place.base.toNat + place.size < 2 ^ 64)
    (regs : ∀ r, Spot.reg r ∈ place.spots → r ∉ t.kit.conv.scratch ∨ r = t.kit.temp)
    (slots : ∀ o, Spot.slot o ∈ place.spots → o % 8 = 0 ∧ o + 8 ≤ place.size) :
    t.SpotsApart place :=
  ⟨regs, fun o o' ho ho' ne _ => by
    have := slots o ho; have := slots o' ho'
    rw [wordAt_addr _ (by omega)]; omega⟩

/-- The spot of a location selection accepts: an allocatable register, or a spill slot at a
multiple of eight above the outgoing words and the save slots and below the data block. -/
theorem spot_of_locOk {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {loc : Loc t.Reg}
    (ok : t.kit.locOk fn loc = true) :
    (∀ r, (t.kit.ctxOf fn).spot loc = .reg r → loc = .reg r ∧ r ∈ t.kit.conv.allocatable) ∧
    ∀ o, (t.kit.ctxOf fn).spot loc = .slot o → ∃ n, loc = .stack n ∧
      o = (t.frameOf fn).spillOffset n ∧ o % 8 = 0 ∧
      8 * (t.frameOf fn).outArgWords + 8 * (t.frameOf fn).saveSlots ≤ o ∧
      o + 8 ≤ (t.frameOf fn).dataOffset := by
  have fw := frame_words (t.frameOf fn)
  cases loc with
  | reg r =>
    refine ⟨fun r' e => ?_, fun o e => (by cases e)⟩
    simp only [SelCtx.spot, Spot.reg.injEq] at e; subst e; exact ⟨rfl, by simpa [SelKit.locOk] using ok⟩
  | stack n =>
    refine ⟨fun r e => (by cases e), fun o e => ?_⟩
    simp only [SelCtx.spot, Spot.slot.injEq] at e; subst e
    have := ((locOk_spot laws ok).2.2 n rfl).2
    exact ⟨n, rfl, rfl, by simp only [ctxOf_frame, Frame.spillOffset]; omega,
      by simp only [ctxOf_frame, Frame.spillOffset]; omega, this⟩

/-- Moves none of which reads a destination of another, with distinct destinations, leave each
destination holding its source's word and every other spot as it was. -/
theorem execMoves_apart {S : Type} [DecidableEq S] (store : S → BitVec 64) :
    ∀ (seq : List (Move S)), (∀ m ∈ seq, ∀ m' ∈ seq, m.src.reads m'.dst = false) →
      (seq.map (·.dst)).Nodup →
      (∀ m ∈ seq, execMoves store seq m.dst = m.src.eval store) ∧
        ∀ s, s ∉ seq.map (·.dst) → execMoves store seq s = store s
  | [], _, _ => ⟨by simp, fun _ _ => rfl⟩
  | m :: rest, noReads, nodup => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    obtain ⟨restDsts, restOthers⟩ := execMoves_apart (m.exec store) rest
      (fun a ha b hb => noReads a (by simp [ha]) b (by simp [hb])) nodup.2
    have unread : ∀ a ∈ rest, a.src.eval (m.exec store) = a.src.eval store := fun a ha =>
      Src.eval_set store m.dst _ a.src (noReads a (by simp [ha]) m (by simp))
    refine ⟨fun a ha => ?_, fun s hs => ?_⟩
    · simp only [execMoves, List.foldl_cons] at restDsts restOthers ⊢
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [restOthers _ nodup.1]; simp [Move.exec]
      · rw [restDsts a ha, unread a ha]
    · simp only [execMoves, List.foldl_cons, List.map_cons, List.mem_cons, not_or] at restOthers hs ⊢
      rw [restOthers s hs.2]; simp [Move.exec, hs.1]

/-- Every source of a sequence of moves is known when every source is among `known`. -/
theorem SpotsKnown.of_all {S : Type} :
    ∀ (seq : List (Move S)) (known : List S), (∀ m ∈ seq, ∀ s, m.src = .loc s → s ∈ known) →
      SpotsKnown known seq
  | [], _, _ => trivial
  | m :: rest, known, all =>
    ⟨all m (by simp), SpotsKnown.of_all rest _ fun m' hm s hs =>
      List.mem_cons_of_mem _ (all m' (by simp [hm]) s hs)⟩

/-- A move of sources to registers moves the source of an index to the register of that index. -/
theorem mem_regMoves {R : Type} {regs : List R} {srcs : List (Src (Spot R))} {m : Move (Spot R)}
    (hm : m ∈ regMoves regs srcs) :
    ∃ i, ∃ (h : i < regs.length) (h' : i < srcs.length), m = { dst := .reg regs[i], src := srcs[i] } := by
  obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
  simp only [List.getElem_zip, Prod.mk.injEq] at e
  simp only [List.length_zip, Nat.lt_min] at hi
  exact ⟨i, hi.1, hi.2, by rw [← e.1, ← e.2]⟩

/-- The destinations of moves to distinct registers are distinct. -/
theorem regMoves_nodup {R : Type} {regs : List R} (nodup : regs.Nodup) (srcs : List (Src (Spot R))) :
    ((regMoves regs srcs).map (·.dst)).Nodup := by
  have : (regMoves regs srcs).map (·.dst) = ((regs.zip srcs).map Prod.fst).map Spot.reg := by
    simp [regMoves]
  rw [this]
  exact List.Pairwise.map Spot.reg (fun _ _ h e => h (Spot.reg.inj e)) (nodup_zip_fst nodup srcs)

/-- The move of the source of an index to the register of that index is among the moves. -/
theorem regMoves_mem {R : Type} (regs : List R) (srcs : List (Src (Spot R))) (i : Nat)
    (h : i < regs.length) (h' : i < srcs.length) :
    { dst := .reg regs[i], src := srcs[i] } ∈ regMoves regs srcs :=
  List.mem_map.mpr ⟨(regs[i], srcs[i]), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, rfl⟩

/-- Moves to registers write no word. -/
theorem regMoves_words {t : SelTarget} (regs : List t.Reg) (srcs : List (Src (Spot t.Reg)))
    (base : BitVec 64) : ((regMoves regs srcs).map (·.dst)).flatMap (t.spotWords base) = [] := by
  simp only [regMoves, List.map_map, List.flatMap_map, List.flatMap_eq_nil_iff]
  intro _ _; rfl

/-! ## The arguments -/

/-- The moves of the arguments past the argument registers to the outgoing words of the frame. -/
def stackMoves (t : SelTarget) (srcs : List (Src (Spot t.Reg))) : List (Move (Spot t.Reg)) :=
  ((srcs.drop t.kit.conv.args.length).zipIdx).map fun (src, i) => { dst := .slot (8 * i), src }

theorem stackArgCode_eq (t : SelTarget) (srcs : List (Src (Spot t.Reg))) :
    t.kit.stackArgCode srcs = t.kit.movesCode (t.stackMoves srcs) := by
  simp [SelKit.stackArgCode, MoveKit.movesCode, stackMoves, List.flatMap_map]

theorem stackMoves_length (t : SelTarget) (srcs : List (Src (Spot t.Reg))) :
    (t.stackMoves srcs).length = srcs.length - t.kit.conv.args.length := by
  simp [stackMoves]

theorem stackMoves_getElem (t : SelTarget) (srcs : List (Src (Spot t.Reg))) (i : Nat)
    (h : i < (t.stackMoves srcs).length) :
    (t.stackMoves srcs)[i] = ⟨.slot (8 * i),
      srcs[t.kit.conv.args.length + i]'(by rw [stackMoves_length] at h; omega)⟩ := by
  simp [stackMoves, List.getElem_zipIdx]

theorem stackMoves_dsts (t : SelTarget) (srcs : List (Src (Spot t.Reg))) :
    (t.stackMoves srcs).map (·.dst) =
      (List.range (srcs.length - t.kit.conv.args.length)).map fun i => Spot.slot (8 * i) := by
  apply List.ext_getElem (by simp [stackMoves_length])
  intro i h h'
  simp [stackMoves_getElem]

/-- A stack move stores an argument to an outgoing word. -/
theorem mem_stackMoves {t : SelTarget} {srcs : List (Src (Spot t.Reg))} {m : Move (Spot t.Reg)}
    (hm : m ∈ t.stackMoves srcs) :
    ∃ i, i < srcs.length - t.kit.conv.args.length ∧ m.dst = .slot (8 * i) ∧ m.src ∈ srcs := by
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hm
  rw [stackMoves_getElem]
  exact ⟨i, by rw [stackMoves_length] at h; exact h, rfl, List.getElem_mem _⟩

/-- The outgoing words of a call fit in the frame's outgoing area. -/
theorem outArgWords_le {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {pc : Nat}
    {sym : String} {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : fn.code[pc]? = some (.call sym args dsts)) :
    args.length - t.kit.conv.args.length ≤ (t.frameOf fn).outArgWords ∧
      8 * (t.frameOf fn).outArgWords ≤ (t.frameOf fn).dataOffset := by
  refine ⟨?_, by simp only [Frame.dataOffset, roundUp16]; omega⟩
  rw [← laws.frameConv_argRegCount]
  exact le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩)

/-- The code before a call has placed the argument words where the convention puts them, with the
caller's stack pointer the body's, writing only the argument registers, scratch registers and the
outgoing words. This is proof-only evidence. -/
structure ArgsPlaced (t : SelTarget) (frameAt : t.FrameAt) (words : List (BitVec 64))
    (mach mid : t.State) : Prop where
  /-- the argument words are where a callee finds them -/
  args : t.ArgsAt mid frameAt.sp words
  /-- only the argument registers, scratch registers and the outgoing words are written -/
  writes : ∃ regs words', t.Writes regs words' mach mid ∧
    (∀ r ∈ regs, r ∈ t.kit.conv.args ∨ r ∈ t.kit.conv.scratch) ∧
    ∀ w ∈ words', ∃ i, i < words.length - t.kit.conv.args.length ∧ w = frameAt.sp.toNat + 8 * i

/-- **The arguments of a call are placed.** From a state that agrees with Lin at a call, the stores
of the stack arguments and the parallel move of the register arguments leave every argument word
where the convention puts it. The stores read only Lin's locations, which no store writes, and the
parallel move writes no word. -/
theorem call_args_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (ok : t.SelectOk fn instrs)
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : fn.code[lin.pc]? = some (.call sym args dsts)) {argCode : List t.Instr}
    (hcode : t.kit.parallelMove t.kit.temp
      (regMoves t.kit.conv.args (args.map (t.kit.ctxOf fn).src)) = .ok argCode) :
    ∃ mid, t.Straight (t.kit.stackArgCode (args.map (t.kit.ctxOf fn).src) ++ argCode) mach mid ∧
      t.ArgsPlaced frameAt (Lin.Operand.evalList lin.vals args) mach mid := by
  let ctx := t.kit.ctxOf fn
  let srcs := args.map ctx.src
  let uses := usesOf (Lin.Instr.call sym args dsts)
  let known := uses.map ctx.spot
  let outs : List (Spot t.Reg) := (List.range (args.length - t.kit.conv.args.length)).map fun i => Spot.slot (8 * i)
  have reads := (liveAt laws ok hget).reads
  have usesOk : ∀ l ∈ uses, t.kit.locOk fn l = true := fun l hl => live_locOk laws ok (reads l hl)
  have srcsLen : srcs.length = args.length := by simp [srcs]
  have outsEq : (t.stackMoves srcs).map (·.dst) = outs := by rw [stackMoves_dsts, srcsLen]
  obtain ⟨outLe, outBelow⟩ := outArgWords_le laws hget
  have dataLe := (frame_words (t.frameOf fn)).2.2.2
  have body := agrees.inBody
  have argAlloc := fun r (h : r ∈ t.kit.conv.args) => laws.allocatable_ok r (laws.args_ok r h).1
  have outAt : ∀ s ∈ outs, ∃ i, i < args.length - t.kit.conv.args.length ∧ s = .slot (8 * i) := by
    intro s hs; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs; exact ⟨i, List.mem_range.mp hi, rfl⟩
  -- the spots of Lin's locations lie above the outgoing words
  have knownNotOut : ∀ s ∈ known, s ∉ outs := by
    intro s hs hout
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    obtain ⟨i, lt, e⟩ := outAt _ hout
    obtain ⟨_, -, -, -, above, -⟩ := (spot_of_locOk laws (usesOk l hl)).2 _ e
    omega
  -- the words Lin's arguments hold
  let store : Spot t.Reg → BitVec 64 := fun s => (t.spotValue mach s).getD 0
  have argAt : ∀ a ∈ args, (ctx.src a).eval store = a.eval lin.vals ∧
      ∀ s, ctx.src a = .loc s → s ∈ known := by
    intro a ha
    have used : ∀ l, a = .loc l → l ∈ uses := fun l e =>
      List.mem_flatMap.mpr ⟨a, ha, by simp [e, operandLocs]⟩
    cases a with
    | imm _ => exact ⟨rfl, fun _ e => by cases e⟩
    | loc l =>
      refine ⟨by simp [store, ctx, Src.eval, SelCtx.src, Lin.Operand.eval,
        agrees.live l (reads l (used l rfl))], fun s e => ?_⟩
      cases e; exact List.mem_map_of_mem (used l rfl)
  have srcKnown : ∀ src ∈ srcs, ∀ s, src = .loc s → s ∈ known := fun src hsrc s e => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsrc
    exact (argAt a ha).2 s e
  -- the spots the moves name are apart
  let place : t.MoveSpots :=
    { base := frameAt.sp
      size := (t.frameOf fn).stackBytes
      spots := .reg t.kit.temp :: (known ++ outs ++ t.kit.conv.args.map Spot.reg)
      known := known }
  have apart : t.SpotsApart place := by
    refine SpotsApart.of_frame body.noWrap (fun r hr => ?_) (fun o ho => ?_)
    · rcases List.mem_cons.mp hr with e | hr
      · cases e; exact .inr rfl
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨l, hl, e⟩ := List.mem_map.mp hr
          exact .inl (laws.allocatable_ok r ((spot_of_locOk laws (usesOk l hl)).1 r e).2).2
        · obtain ⟨i, -, e⟩ := outAt _ hr; cases e
      · obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e; exact .inl (argAlloc r hr').2
    · rcases List.mem_cons.mp ho with e | ho
      · cases e
      rcases List.mem_append.mp ho with ho | ho
      · rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨l, hl, e⟩ := List.mem_map.mp ho
          obtain ⟨_, -, -, h8, -, hle⟩ := (spot_of_locOk laws (usesOk l hl)).2 o e
          exact ⟨h8, by show o + 8 ≤ (t.frameOf fn).stackBytes; omega⟩
        · obtain ⟨i, lt, e⟩ := outAt _ ho; cases e
          exact ⟨by omega, by show 8 * i + 8 ≤ (t.frameOf fn).stackBytes; omega⟩
      · obtain ⟨r', -, e⟩ := List.mem_map.mp ho; cases e
  have knownIn : ∀ s ∈ place.known, s ∈ place.spots := fun s hs =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hs))
  -- the stack arguments, which read only Lin's locations
  obtain ⟨mid1, run1, holds1, regs1, writes1, which1⟩ := movesCode_runs laws patterns place
    (t.stackMoves srcs) mach store
    { apart := apart
      knownIn := knownIn
      body := body
      dstsIn := fun m hm => List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_right _ (outsEq ▸ List.mem_map_of_mem hm)))
      dstOk := fun m hm => by
        obtain ⟨i, lt, e, -⟩ := mem_stackMoves hm
        rw [e]; show 8 * i + 8 ≤ (t.frameOf fn).stackBytes; rw [srcsLen] at lt; omega
      holds := fun s hs => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
        simp [store, ctx, agrees.live l (reads l hl)] }
    (SpotsKnown.of_all _ _ fun m hm s e => by
      obtain ⟨-, -, -, hsrc⟩ := mem_stackMoves hm
      exact srcKnown _ hsrc s e)
  have noReads : ∀ m ∈ t.stackMoves srcs, ∀ m' ∈ t.stackMoves srcs, m.src.reads m'.dst = false := by
    intro m hm m' hm'
    obtain ⟨-, -, -, hsrc⟩ := mem_stackMoves hm
    cases h : m.src.reads m'.dst
    · rfl
    · exact absurd (outsEq ▸ List.mem_map_of_mem (f := (·.dst)) hm')
        (knownNotOut _ (srcKnown _ hsrc _ ((Src.reads_iff _ _).mp h)))
  obtain ⟨stackDone, stackOthers⟩ := execMoves_apart store _ noReads (by
    rw [outsEq]; exact List.Pairwise.map _ (fun a b h e => h (by simp at e; omega)) List.nodup_range)
  -- the register arguments, from spots the stores kept
  obtain ⟨mid, run2, done2⟩ := parallelMove_runs laws patterns place (regMoves t.kit.conv.args srcs)
    { tempIn := List.mem_cons_self ..
      distinct := regMoves_nodup laws.args_nodup srcs
      noTemp := fun m hm e => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves hm
        exact (argAlloc _ (List.getElem_mem h)).2 (by rw [Spot.reg.inj e]; exact laws.temp_scratch)
      srcsKnown := fun m hm s e => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves hm
        exact srcKnown _ (List.getElem_mem h') s e }
    (state := mid1) (store := store)
    { apart := apart
      knownIn := knownIn
      dstsIn := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves hm
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map_of_mem (List.getElem_mem h)))
      dstOk := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves hm
        exact .inl (laws.args_ok _ (List.getElem_mem h)).1
      holds := fun s hs => by
        rw [holds1 s (List.mem_append_left _ hs),
          stackOthers s fun h => knownNotOut s hs (outsEq ▸ h)]
      body := body.of_writes writes1 run1.sp }
    hcode
  obtain ⟨regs2, writes2, which2⟩ := done2.writes
  rw [regMoves_words] at writes2
  have sp1 : t.regs mid1 t.sp = some frameAt.sp := run1.sp.trans agrees.sp
  have spMid : t.regs mid t.sp = some frameAt.sp := run2.sp.trans sp1
  refine ⟨mid, by rw [stackArgCode_eq]; exact run1.append run2, ⟨⟨fun i h h' => ?_, fun i h above => ?_⟩, ?_⟩⟩
  · -- the first words are in the argument registers
    simp only [Lin.Operand.evalList, List.length_map] at h'
    have := done2.dsts _ (regMoves_mem _ srcs i h (by rw [srcsLen]; exact h'))
    simp only [spotValue] at this
    rw [this, show srcs[i] = ctx.src args[i] by simp [srcs], (argAt _ (List.getElem_mem _)).1]
    simp [Lin.Operand.evalList]
  · -- the other words are in the outgoing words, which the parallel move does not write
    simp only [Lin.Operand.evalList, List.length_map] at h
    have lt : i - t.kit.conv.args.length < (t.stackMoves srcs).length := by rw [stackMoves_length, srcsLen]; omega
    have stored := holds1 _ (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem lt)))
    rw [stackDone _ (List.getElem_mem lt), stackMoves_getElem] at stored
    simp only [Nat.add_sub_cancel' above] at stored
    rw [show srcs[i] = ctx.src args[i] by simp [srcs], (argAt _ (List.getElem_mem _)).1] at stored
    have kept := writes2.slot_apart spMid sp1 (writes1.defined agrees.defined)
      (offset := 8 * (i - t.kit.conv.args.length)) (by simp)
    simp only [spotValue, spMid, sp1, Option.bind_some] at kept stored
    rw [kept, stored]
    simp [Lin.Operand.evalList]
  · -- only the argument registers, scratch registers and the outgoing words are written
    refine ⟨regs1 ++ regs2, _, writes1.trans writes2, fun r hr => ?_, fun w hw => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rcases which1 r hr with h | h
        · obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp h
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
          obtain ⟨i, -, e, -⟩ := mem_stackMoves hm
          rw [e] at hr; simp [spotRegs] at hr
        · exact .inr h
      · rcases which2 r hr with h | h
        · obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp h
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
          obtain ⟨i, hi, hi', rfl⟩ := mem_regMoves hm
          simp only [spotRegs, List.mem_singleton] at hr; subst hr
          exact .inl (List.getElem_mem hi)
        · exact .inr h
    · simp only [List.append_nil, outsEq, outs, List.flatMap_map, List.mem_flatMap, List.mem_range,
        spotWords, List.mem_singleton] at hw
      obtain ⟨i, lt, rfl⟩ := hw
      exact ⟨i, by simpa [Lin.Operand.evalList] using lt, rfl⟩

/-! ## The call and the callee -/

/-- A view of memory survives a change of hidden bytes that keeps the regions. -/
theorem viewOfHidden {linMem machMem machMem' : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) (regions : machMem'.regions = machMem.regions)
    (bytes : ∀ a, hidden a = false → machMem'.bytes a = machMem.bytes a) :
    MemView linMem machMem' hidden :=
  ⟨fun a h => (bytes a h).trans (view.agree a h),
   fun a h => by rw [(access_of_regions regions _ _).1]; exact view.readable a h,
   fun a h => by rw [(access_of_regions regions _ _).2]; exact view.writable a h⟩

/-- Hiding a range that is already hidden hides nothing more. -/
theorem hide_hidden {hidden : Nat → Bool} {low count : Nat}
    (inside : ∀ a, inRange low count a = true → hidden a = true) :
    (fun a => hidden a || inRange low count a) = hidden :=
  funext fun a => by cases e : inRange low count a <;> simp [inside a, e]

/-- A return as `ExitOk` says from one entry is one from another entry with the same kept
registers and regions and the same bytes outside a wider stack. -/
theorem ExitOk.reenter {t : SelTarget} {entry entry' final : t.State} {sp retAddr : BitVec 64}
    {need need' : Nat} {hidden : Nat → Bool} {outcome : CallOutcome 64}
    (exit : t.ExitOk entry sp retAddr need hidden outcome final) (wider : need ≤ need')
    (kept : ∀ r ∈ t.keptRegs, t.regs entry r = t.regs entry' r)
    (regions : (t.mem entry).regions = (t.mem entry').regions)
    (bytes : ∀ a, inRange (sp.toNat + t.retBytes - need') need' a = false →
      (t.mem entry).bytes a = (t.mem entry').bytes a) :
    t.ExitOk entry' sp retAddr need' hidden outcome final :=
  { exit with
    kept := fun r hr => (exit.kept r hr).trans (kept r hr)
    mem := fun a outside => by
      rw [exit.mem a (by rw [inRange_false_iff] at outside ⊢; omega), bytes a outside]
    regions := exit.regions.trans regions }

/-- A call as the caller's code makes it at its call instruction: the state there, the index of
the instruction, the symbol, the stack pointer, the argument words, and the memory Lin sees with
the addresses it does not. This is data. -/
structure CallFrom (t : SelTarget) where
  /-- the machine state at the call instruction -/
  state : t.State
  /-- the index of the call instruction in the selected code -/
  index : Nat
  /-- the symbol the call names -/
  sym : String
  /-- the stack pointer at the call -/
  sp : BitVec 64
  /-- the argument words -/
  args : List (BitVec 64)
  /-- the memory Lin sees at the call -/
  linMem : Memory
  /-- the addresses hidden from Lin -/
  hidden : Nat → Bool

/-- The state at the call instruction of a placed selected function is ready for a call under the
convention: it runs at the instruction, the stack pointer is a multiple of 16 with the callee's
stack below it writable and hidden from Lin, no byte is undefined, the kept registers hold values,
the argument words are in place, and Lin's memory is a view of the machine's. This is proof-only
evidence. -/
structure CallReady (t : SelTarget) (image : t.SelImage) (call : t.CallFrom) : Prop where
  /-- the instruction is a call of the symbol -/
  instr : image.instrs[call.index]? = some (t.kit.call call.sym)
  /-- the function's code calls the symbol -/
  called : call.sym ∈ callSyms image.fn.code
  /-- the state is at the instruction -/
  pc : t.pc call.state = codeAddr image.placement image.asm call.index
  /-- the process is running -/
  running : t.exitStatus call.state = none
  /-- the code is placed -/
  codeIn : t.CodeIn image.env (t.mem call.state) image.placement.code
  /-- the stack pointer is at `call.sp` -/
  sp : t.regs call.state t.sp = some call.sp
  /-- it is a multiple of 16 -/
  aligned : call.sp.toNat % 16 = 0
  /-- the callee's stack and a return address fit below it -/
  below : image.placement.symbolStack call.sym + t.retBytes ≤ call.sp.toNat
  /-- the callee's stack may be written -/
  writable : (t.mem call.state).writable (call.sp.toNat - image.placement.symbolStack call.sym)
    (image.placement.symbolStack call.sym) = true
  /-- no byte is undefined -/
  defined : ∀ a, t.undef call.state a = false
  /-- the kept registers hold values -/
  keptDefined : ∀ r ∈ t.keptRegs, (t.regs call.state r).isSome
  /-- the argument words are in place -/
  args : t.ArgsAt call.state call.sp call.args
  /-- the outgoing words do not wrap -/
  argsFit : call.sp.toNat + 8 * (call.args.length - t.kit.conv.args.length) < 2 ^ 64
  /-- Lin's memory is a view of the machine's -/
  view : MemView call.linMem (t.mem call.state) call.hidden
  /-- the callee's stack is hidden from Lin -/
  hiddenStack : ∀ a, inRange (call.sp.toNat - image.placement.symbolStack call.sym)
    (image.placement.symbolStack call.sym) a = true → call.hidden a = true

/-- **A call returns as `ExitOk` says.** From the call instruction of a placed selected function,
ready under the convention, the machine runs the call of the symbol to a return as `ExitOk` says
of the state at the call, or to an `exit` on the way, keeping the stack pointer within the callee's
stack. At the entry of a C function the machine makes the call in one step, as `ccall_step` says;
otherwise it enters the callee with `call_step`, whose code realises its meaning. -/
theorem call_runs {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {image : t.SelImage}
    (placed : t.SelPlaced image) {call : t.CallFrom} (ready : t.CallReady image call)
    {outcome : CallOutcome 64}
    (meaning : image.calls call.sym (t.world call.state) call.args call.linMem = some outcome) :
    ∃ steps final, t.stepN image.env steps call.state = some final ∧
      t.SpWithin image.env call.state steps
        (call.sp.toNat - image.placement.symbolStack call.sym) call.sp.toNat ∧
      (t.ExitOk call.state (call.sp - BitVec.ofNat 64 t.retBytes)
          (codeAddr image.placement image.asm (call.index + 1))
          (image.placement.symbolStack call.sym) call.hidden outcome final ∨
        t.ExitedEarly outcome final) := by
  obtain ⟨bytes, hpatch, -⟩ := placed.placed
  obtain ⟨addr, haddr⟩ := laws.call_symbol image.placement image.instrs image.asm bytes call.index
    call.sym placed.assembled hpatch ready.instr
  have room := placed.callees.stackRoom call.sym ready.called addr _ _ _ _ haddr meaning
  have below := ready.below
  have spLt := call.sp.isLt
  have spSub : (call.sp - BitVec.ofNat 64 t.retBytes).toNat = call.sp.toNat - t.retBytes := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have callerWritable : (t.mem call.state).writable (call.sp.toNat - t.retBytes) t.retBytes =
      true := writable_sub ready.writable (by omega) (by omega)
  have start : t.SpIn (call.sp.toNat - image.placement.symbolStack call.sym) call.sp.toNat
      call.state := ⟨call.sp, ready.sp, by omega, by omega⟩
  have stackIn : ∀ low, low ≤ image.placement.symbolStack call.sym → ∀ a,
      inRange (call.sp.toNat - low) low a = true → call.hidden a = true := fun low le a h =>
    ready.hiddenStack a (by simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; omega)
  cases hc : t.cCall image.env addr with
  | some cMeaning =>
    -- a C function: the machine makes the call in this one step
    obtain ⟨next, hstep, exit⟩ := patterns.ccall_step image.env image.placement image.instrs
      image.asm call.state call.index call.sym addr call.sp cMeaning call.args call.linMem
      call.hidden outcome (placed.placedIn ready.codeIn) ready.instr ready.pc ready.running haddr hc
      ready.sp ready.aligned (by omega) callerWritable ready.defined ready.keptDefined ready.args
      (by rw [hide_hidden (stackIn _ room)]; exact ready.view)
      (placed.callees.realiseC call.sym ready.called addr cMeaning haddr hc _ _ _ _ meaning)
    refine ⟨1, next, by simp [stepN, hstep], SpWithin.one start hstep
      ⟨call.sp, by rw [exit.spKept, BitVec.sub_add_cancel], by omega, by omega⟩,
      .inl (exit.reenter room (fun _ _ => rfl) rfl fun _ _ => rfl)⟩
  | none =>
    -- the callee's code: the call enters it, and it realises its meaning from there
    obtain ⟨next, hstep, pcN, spN, retN, regsN, bytesN, regionsN, undefN, worldN, exitN⟩ :=
      patterns.call_step image.env image.placement image.instrs image.asm call.state call.index
        call.sym addr call.sp (placed.placedIn ready.codeIn) ready.instr ready.pc ready.running haddr
        hc ready.sp ready.aligned (by omega) callerWritable ready.defined
    have outside : ∀ a, inRange (call.sp.toNat - image.placement.symbolStack call.sym)
        (image.placement.symbolStack call.sym) a = false →
        (t.mem next).bytes a = (t.mem call.state).bytes a := fun a h =>
      bytesN a (by rw [inRange_false_iff] at h ⊢; omega)
    have top : (call.sp - BitVec.ofNat 64 t.retBytes).toNat + t.retBytes = call.sp.toNat := by
      omega
    obtain ⟨steps, final, hrun, hexit, within⟩ := placed.callees.realise call.sym ready.called
      addr haddr hc next (call.sp - BitVec.ofNat 64 t.retBytes)
      (codeAddr image.placement image.asm (call.index + 1)) call.args call.linMem call.hidden
      outcome ((placed.placedIn ready.codeIn).of_kept (laws.step_kept _ _ _ hstep)).codeIn
      { pc := pcN
        running := exitN
        spAt := spN
        aligned := by rw [top]; exact ready.aligned
        retAt := retN
        args := by
          rw [BitVec.sub_add_cancel]
          refine ⟨fun i h h' => ?_, fun i h above => ?_⟩
          · rw [regsN _ (.inl (List.getElem_mem h))]; exact ready.args.regArgs i h h'
          · have fits := ready.argsFit
            rw [← ready.args.stackArgs i h above]
            simp only [wordAt, wordAt_addr call.sp (show call.sp.toNat + 8 * (i -
              t.kit.conv.args.length) < 2 ^ 64 by omega)]
            exact load8_congr regionsN (fun j _ => bytesN _ (by rw [inRange_false_iff]; omega))
              (fun j _ => by rw [undefN, ready.defined])
        keptDefined := fun r hr => by rw [regsN r (.inr hr)]; exact ready.keptDefined r hr
        stackRoom := ⟨by omega, by
          rw [top, (access_of_regions regionsN _ _).2]; exact ready.writable⟩
        noWrap := by rw [top]; exact spLt }
      (by
        rw [top, hide_hidden (stackIn _ (Nat.le_refl _))]
        exact viewOfHidden ready.view regionsN fun a h => outside a (by
          cases e : inRange _ _ a
          · rfl
          · rw [ready.hiddenStack a e] at h; cases h))
      undefN (by rw [worldN]; exact meaning)
    rw [top] at within
    have one : t.stepN image.env 1 call.state = some next := by simp [stepN, hstep]
    refine ⟨1 + steps, final, by rw [stepN_add, one, Option.bind_some]; exact hrun,
      (SpWithin.one start hstep ⟨_, spN, by omega, by omega⟩).append one within,
      hexit.imp_left fun exit => exit.reenter (Nat.le_refl _) (fun r hr => regsN r (.inr hr))
        regionsN fun a h => outside a (by rwa [top] at h)⟩

/-! ## The frame across a call -/

/-- A caller-saved or scratch register is not callee-saved. -/
theorem not_callee {t : SelTarget} (laws : t.Laws) {r : t.Reg}
    (h : r ∈ t.kit.conv.callerSaved ∨ r ∈ t.kit.conv.scratch) : r ∉ t.kit.conv.calleeSaved :=
  fun callee => by
    have alloc := laws.allocatable_ok r (laws.calleeSaved_ok r callee)
    rcases h with h | h
    · exact (laws.saved_ok r alloc.1 alloc.2).2 ⟨h, callee⟩
    · exact alloc.2 h

/-- A location an instruction of a selected function reads or writes is one selection accepts. -/
theorem instr_locOk {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (ok : t.SelectOk fn instrs) {pc : Nat} {instr : Lin.Instr (Loc t.Reg)}
    (hget : fn.code[pc]? = some instr) {loc : Loc t.Reg} (mem : loc ∈ defsOf instr) :
    t.kit.locOk fn loc = true :=
  ok.locs _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨instr, List.mem_of_getElem? hget, List.mem_append_right _ mem⟩))

/-- A callee-saved register an instruction writes is one the prologue saves. -/
theorem defs_saved {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {pc : Nat}
    {instr : Lin.Instr (Loc t.Reg)} (hget : fn.code[pc]? = some instr) {r : t.Reg}
    (mem : Loc.reg r ∈ defsOf instr) (callee : r ∈ t.kit.conv.calleeSaved) :
    r ∈ (t.frameOf fn).savedRegs := by
  simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter, List.contains_iff_mem,
    List.mem_append, List.mem_flatMap]
  refine ⟨by rw [laws.frameConv_calleeSaved]; exact callee, .inr ⟨instr, List.mem_of_getElem? hget, ?_⟩⟩
  cases instr <;> simp only [defsOf, List.mem_singleton, List.not_mem_nil] at mem <;>
    first
    | (subst mem; simp [instrWrittenRegs, locRegs])
    | exact List.mem_flatMap.mpr ⟨_, mem, by simp [locRegs]⟩

/-- A byte of the call's stack below the frame is hidden from Lin. -/
theorem FrameAt.below_hidden {t : SelTarget} {frameAt : t.FrameAt} {frame : Frame t.Reg} {a : Nat}
    (frameTop : frameAt.sp.toNat + frame.stackBytes = frameAt.top) (low : frameAt.low ≤ a)
    (high : a < frameAt.sp.toNat) : frameAt.hidden frame a = true := by
  have := dataOffset_le frame
  have range : frameAt.inStack a = true := by simp [FrameAt.inStack, inRange]; omega
  simp only [FrameAt.hidden, range, ite_true]; simp [FrameAt.inData, inRange]; omega

/-- A change of the machine from `state` to `next` around a call or a system call that keeps what
agreement past the code needs: the stack pointer, the callee-saved registers, the regions, and every
hidden byte outside the stack below the frame, with the kept registers holding values, every byte
defined, the process running and Lin's memory `linMem` a view of the machine's. This is proof-only
evidence. -/
structure FrameKept (t : SelTarget) (frameAt : t.FrameAt) (frame : Frame t.Reg)
    (state next : t.State) (linMem : Memory) : Prop where
  /-- the stack pointer is kept -/
  sp : t.regs next t.sp = t.regs state t.sp
  /-- the callee-saved registers are kept -/
  callee : ∀ r ∈ t.kit.conv.calleeSaved, t.regs next r = t.regs state r
  /-- a kept register that holds a value still holds one -/
  defRegs : ∀ r ∈ t.keptRegs, (t.regs state r).isSome → (t.regs next r).isSome
  /-- Lin's memory is a view of the machine's -/
  view : MemView linMem (t.mem next) (frameAt.hidden frame)
  /-- a hidden byte outside the stack below the frame is kept -/
  hidden : ∀ a, frameAt.hidden frame a = true → (a < frameAt.low ∨ frameAt.sp.toNat ≤ a) →
    (t.mem next).bytes a = (t.mem state).bytes a
  /-- the regions are kept -/
  regions : (t.mem next).regions = (t.mem state).regions
  /-- no byte is undefined -/
  defined : ∀ a, t.undef next a = false
  /-- the process is running -/
  running : t.exitStatus next = none

/-- **Agreement past the code survives a change that keeps the frame**, with Lin's memory and
events those the change gives, when Lin's memory keeps its regions. -/
theorem Agrees.past {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {state next : t.State} {linMem : Memory} {world : World}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (kept : t.FrameKept frameAt (t.frameOf fn) state next linMem) (sameWorld : t.world next = world)
    (regions : linMem.regions = lin.mem.regions) :
    t.Agrees (t.kit.ctxOf fn) frameAt { lin with pc := t.pastCode fn, mem := linMem, world } next := by
  have frameTop := agrees.frameTop
  have low := agrees.stackWritable.1
  have dl := dataOffset_le (t.frameOf fn)
  exact
    { live := fun loc h => by simp [liveBefore_pastCode] at h
      sp := kept.sp.trans agrees.sp
      mem := kept.view
      callerKept := fun a caller outside => by
        rw [kept.hidden a (FrameAt.callerHidden_hidden caller outside) (by
          simp [FrameAt.inStack, inRange] at outside; rw [ctxOf_frame] at frameTop; omega)]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [kept.hidden a (FrameAt.savedArea_hidden inSaved frameTop low) (by
          simp [FrameAt.savedArea, inRange] at inSaved; omega)]
        exact agrees.savedKept a inSaved
      world := sameWorld
      running := kept.running
      frameTop := frameTop
      stackWritable := ⟨low, by
        rw [(access_of_regions kept.regions _ _).2]; exact agrees.stackWritable.2⟩
      noWrap := agrees.noWrap
      defined := kept.defined
      regions := kept.regions.trans agrees.regions
      aligned := agrees.aligned
      keptDefined := fun r hr => kept.defRegs r hr (agrees.keptDefined r hr)
      unsavedKept := fun r callee notSaved => by
        rw [kept.callee r callee]; exact agrees.unsavedKept r callee notSaved
      leaveView := fun a h => agrees.leaveView a (by
        simpa [leaveFrame, Memory.readable, regions] using h)
      entered := agrees.entered }

/-- A frame word below the data block reads the same across a change that keeps the frame. -/
theorem FrameKept.slot {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {state next : t.State} {linMem : Memory}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (kept : t.FrameKept frameAt (t.frameOf fn) state next linMem) {o : Nat}
    (below : o + 8 ≤ (t.frameOf fn).dataOffset) :
    t.spotValue next (.slot o) = t.spotValue state (.slot o) := by
  have frameTop : frameAt.sp.toNat + (t.frameOf fn).stackBytes = frameAt.top := agrees.frameTop
  have := (frame_words (t.frameOf fn)).2.2.2
  have := agrees.noWrap
  simp only [spotValue, kept.sp, agrees.sp, Option.bind_some, wordAt,
    wordAt_addr _ (show frameAt.sp.toNat + o < 2 ^ 64 by omega)]
  exact load8_congr kept.regions (fun i lt => kept.hidden _ (FrameAt.private_byte
      (frame := t.frameOf fn) (w := frameAt.sp.toNat + o) ⟨by omega, by omega⟩ (by omega)
      (by omega) frameTop agrees.stackWritable.1).2.1 (by omega))
    (fun i _ => by rw [kept.defined, agrees.defined])

/-- The code before a call, from `mach` to `callState`, writes argument and scratch registers and
outgoing words, and keeps the stack pointer. -/
def CallPre (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt) (mach callState : t.State) :
    Prop :=
  ∃ regs words, t.Writes regs words mach callState ∧ t.regs callState t.sp = t.regs mach t.sp ∧
    (∀ r ∈ regs, r ∈ t.kit.conv.args ∨ r ∈ t.kit.conv.scratch) ∧
    ∀ w ∈ words, frameAt.sp.toNat ≤ w ∧ w + 8 ≤ frameAt.sp.toNat + 8 * (t.frameOf fn).outArgWords

/-- **The state at a call agrees with Lin but for the locations**, which Lin's state past the code
does not hold: the code before the call writes no callee-saved register and only words below the
data block. -/
theorem agrees_at_call {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) 64} {mach callState : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) (pre : t.CallPre fn frameAt mach callState) :
    t.Agrees (t.kit.ctxOf fn) frameAt { lin with pc := t.pastCode fn } callState := by
  obtain ⟨regs, words, pre, preSp, preRegs, preWords⟩ := pre
  have outBelow : 8 * (t.frameOf fn).outArgWords ≤ (t.frameOf fn).dataOffset := by
    simp only [Frame.dataOffset, roundUp16]; omega
  exact agrees.of_writes ⟨⟨regs, words, pre, fun r hr callee => absurd callee (not_callee laws
    ((preRegs r hr).imp_left fun h => (laws.args_ok r h).2)), fun w hw =>
      ⟨(preWords w hw).1, by have := (preWords w hw).2; rw [ctxOf_frame]; omega⟩⟩, preSp⟩
    ⟨rfl, rfl⟩ fun loc h => by simp [liveBefore_pastCode] at h

/-- A call made from a state `mach` that agrees with Lin at a `call`: the code before the call
wrote argument and scratch registers and outgoing words, and the callee, entered from `callState`,
returned to `final` as `ExitOk` says, with its stack, which holds at least a return address, below
the frame and the frame hidden from it, keeping the regions of Lin's memory. This is proof-only
evidence. -/
structure CallMade (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) 64) (mach callState final : t.State) (outcome : CallOutcome 64) :
    Prop where
  /-- the state before the call's code agrees with Lin -/
  agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach
  /-- the code before the call writes argument and scratch registers and outgoing words -/
  pre : t.CallPre fn frameAt mach callState
  /-- the callee returned, with its stack below the frame -/
  exit : ∃ need retAddr, t.ExitOk callState (frameAt.sp - BitVec.ofNat 64 t.retBytes) retAddr need
      (frameAt.hidden (t.frameOf fn)) outcome final ∧
    t.retBytes ≤ need ∧ frameAt.low + need ≤ frameAt.sp.toNat
  /-- the call keeps the regions of Lin's memory -/
  keepsRegions : outcome.mem.regions = lin.mem.regions

namespace CallMade

variable {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt}
  {lin : Lin.State (Loc t.Reg) 64} {mach callState final : t.State} {outcome : CallOutcome 64}

/-- The caller's stack pointer less the stack of a return address, and back. -/
theorem spSub (made : t.CallMade fn frameAt lin mach callState final outcome) :
    (frameAt.sp - BitVec.ofNat 64 t.retBytes).toNat + t.retBytes = frameAt.sp.toNat := by
  obtain ⟨_, _, -, room, needLow⟩ := made.exit
  have := frameAt.sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- A callee-saved register holds after the callee what it held before the call's code. -/
theorem regKept (laws : t.Laws) (made : t.CallMade fn frameAt lin mach callState final outcome)
    {r : t.Reg} (callee : r ∈ t.kit.conv.calleeSaved) : t.regs final r = t.regs mach r := by
  obtain ⟨regs, words, pre, -, preRegs, -⟩ := made.pre
  obtain ⟨_, _, exit, -⟩ := made.exit
  rw [exit.kept r (List.mem_cons_of_mem _ callee), pre.regs r fun h => not_callee laws
    ((preRegs r h).imp_left fun h => (laws.args_ok r h).2) callee]

/-- The frame across the callee, as `FrameKept` says, with Lin's memory the outcome's. -/
theorem frameKept (made : t.CallMade fn frameAt lin mach callState final outcome) :
    t.FrameKept frameAt (t.frameOf fn) callState final outcome.mem := by
  obtain ⟨regs, words, pre, preSp, -, -⟩ := made.pre
  obtain ⟨need, retAddr, exit, room, needLow⟩ := made.exit
  have top := made.spSub
  have frameTop : frameAt.sp.toNat + (t.frameOf fn).stackBytes = frameAt.top := made.agrees.frameTop
  refine ⟨by rw [exit.spKept, BitVec.sub_add_cancel, preSp, made.agrees.sp],
    fun r h => exit.kept r (List.mem_cons_of_mem _ h), fun r hr h => by rw [exit.kept r hr]; exact h,
    ⟨fun a h => ?_, exit.readable, exit.writable⟩,
    fun a h out => by rw [exit.mem a (by rw [inRange_false_iff]; omega)]; simp [h],
    exit.regions, exit.defined, exit.running⟩
  -- a byte Lin sees is outside the callee's stack, which is hidden, so it is the outcome's
  have notIn : inRange (frameAt.sp.toNat - need) need a = false := by
    cases e : inRange (frameAt.sp.toNat - need) need a
    · rfl
    · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at e
      cases (FrameAt.below_hidden frameTop (by omega) (by omega)).symm.trans h
  rw [exit.mem a (by rw [top]; exact notIn)]
  simp [h]

/-- A spill slot holds after the callee what it held before the call's code. -/
theorem slotKept (laws : t.Laws) (made : t.CallMade fn frameAt lin mach callState final outcome)
    {n : Nat} (hn : n < (t.frameOf fn).spillSlots) :
    t.spotValue final (.slot ((t.frameOf fn).spillOffset n)) =
      t.spotValue mach (.slot ((t.frameOf fn).spillOffset n)) := by
  obtain ⟨regs, words, pre, preSp, -, preWords⟩ := made.pre
  have agrees := made.agrees
  have below := (t.frameOf fn).spill_below_data n hn
  have := (frame_words (t.frameOf fn)).2.2.2
  have frameTop : frameAt.sp.toNat + (t.frameOf fn).stackBytes = frameAt.top := agrees.frameTop
  have noWrap := agrees.noWrap
  rw [made.frameKept.slot (agrees_at_call laws agrees made.pre) below,
    pre.slot_apart (preSp.trans agrees.sp) agrees.sp agrees.defined (by
      rw [wordAt_addr _ (by omega)]; intro w hw; have := preWords w hw
      simp only [Frame.spillOffset] at this ⊢; omega)]

end CallMade

/-- **The frame survives the callee.** When the callee returns as `ExitOk` says, with its stack
below the frame and hidden from Lin, the state agrees with Lin's state with the outcome's memory
and events on everything but the locations, which Lin's state, taken past the code, does not
hold. -/
theorem agrees_after_callee {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) 64} {mach callState final : t.State}
    {outcome : CallOutcome 64} (made : t.CallMade fn frameAt lin mach callState final outcome) :
    t.Agrees (t.kit.ctxOf fn) frameAt
      { lin with pc := t.pastCode fn, mem := outcome.mem, world := outcome.world } final := by
  obtain ⟨_, _, exit, -⟩ := made.exit
  exact (agrees_at_call laws made.agrees made.pre).past made.frameKept exit.world made.keepsRegions

/-! ## The results -/

/-- The moves of a call's result words from the result registers to the destinations' spots. -/
def resultMoves {R : Type} (dsts : List (Spot R)) (regs : List R) : List (Move (Spot R)) :=
  (dsts.zip regs).map fun (dst, r) => { dst, src := .loc (.reg r) }

theorem resultMoves_getElem {R : Type} (dsts : List (Spot R)) (regs : List R) (j : Nat)
    (h : j < (resultMoves dsts regs).length) :
    (resultMoves dsts regs)[j] = ⟨dsts[j]'(by simp [resultMoves] at h; omega),
      .loc (.reg (regs[j]'(by simp [resultMoves] at h; omega)))⟩ := by
  simp [resultMoves]

/-- A call's results are ready to move: the state is in the body of the frame, the destinations
are distinct locations selection accepts, as many as the result words and no more than the result
registers, and the result words are in the result registers. This is proof-only evidence. -/
structure ResultsReady (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (final : t.State) (dsts : List (Loc t.Reg)) (results : List (BitVec 64)) : Prop where
  /-- the state is in the body of the frame -/
  body : t.InBody frameAt.sp (t.frameOf fn).stackBytes final
  /-- every destination is a location selection accepts -/
  ok : ∀ loc ∈ dsts, t.kit.locOk fn loc = true
  /-- the destinations' spots are distinct -/
  distinct : (dsts.map (t.kit.ctxOf fn).spot).Nodup
  /-- there are as many destinations as result words, no more than the result registers -/
  count : dsts.length = results.length ∧ dsts.length ≤ t.kit.conv.results.length
  /-- the result words are in the result registers -/
  held : ∀ i (h : i < results.length) (h' : i < t.kit.conv.results.length),
    t.regs final t.kit.conv.results[i] = some results[i]

/-- The result moves after a call: the destinations are distinct, the moves write only them and
scratch registers, keep the stack pointer and leave each result word in its destination's spot.
This is proof-only evidence. -/
structure ResultsMoved (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (dsts : List (Loc t.Reg)) (results : List (BitVec 64)) (final after : t.State) : Prop where
  /-- the destinations are distinct -/
  distinct : dsts.Nodup
  /-- only the destinations and scratch registers are written -/
  writes : t.MovesWrite frameAt.sp (dsts.map (t.kit.ctxOf fn).spot) final after
  /-- the stack pointer is kept -/
  sp : t.regs after t.sp = t.regs final t.sp
  /-- each destination holds its result word -/
  holds : ∀ j (h : j < dsts.length) (h' : j < results.length),
    t.spotValue after ((t.kit.ctxOf fn).spot dsts[j]) = some results[j]

/-- **The result moves place the result words.** After a callee returns, the parallel move of the
result words leaves each in its destination's spot, writing only the destinations and scratch
registers. -/
theorem call_results_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt} {final : t.State} {dsts : List (Loc t.Reg)}
    {results : List (BitVec 64)} (ready : t.ResultsReady fn frameAt final dsts results)
    {code : List t.Instr} (hcode : t.kit.parallelMove t.kit.temp
      (resultMoves (dsts.map (t.kit.ctxOf fn).spot) t.kit.conv.results) = .ok code) :
    ∃ after, t.Straight code final after ∧ t.ResultsMoved fn frameAt dsts results final after := by
  let ctx := t.kit.ctxOf fn
  let spots := dsts.map ctx.spot
  let moves := resultMoves spots t.kit.conv.results
  obtain ⟨count, few⟩ := ready.count
  have len : moves.length = dsts.length := by simp [moves, resultMoves, spots]; omega
  have moveAt : ∀ j (h : j < moves.length), moves[j] =
      { dst := ctx.spot (dsts[j]'(by omega)), src := .loc (.reg (t.kit.conv.results[j]'(by omega))) } :=
    fun j h => by simp [moves, resultMoves_getElem, spots]
  have moveOf : ∀ m ∈ moves, ∃ j, ∃ (h : j < moves.length), m = moves[j] := fun m hm =>
    let ⟨j, h, e⟩ := List.mem_iff_getElem.mp hm; ⟨j, h, e.symm⟩
  have dstsEq : moves.map (·.dst) = spots :=
    List.ext_getElem (by simp [len, spots]) fun j h h' => by simp [moveAt, spots]
  have resultAlloc := fun r (h : r ∈ t.kit.conv.results) => laws.allocatable_ok r (laws.results_ok r h).1
  have dataLe := (frame_words (t.frameOf fn)).2.2.2
  let place : t.MoveSpots :=
    { base := frameAt.sp
      size := (t.frameOf fn).stackBytes
      spots := .reg t.kit.temp :: (spots ++ t.kit.conv.results.map Spot.reg)
      known := (t.kit.conv.results.take dsts.length).map Spot.reg }
  have apart : t.SpotsApart place := by
    refine SpotsApart.of_frame ready.body.noWrap (fun r hr => ?_) (fun o ho => ?_)
    · rcases List.mem_cons.mp hr with e | hr
      · cases e; exact .inr rfl
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨l, hl, e⟩ := List.mem_map.mp hr
        exact .inl (laws.allocatable_ok r ((spot_of_locOk laws (ready.ok l hl)).1 r e).2).2
      · obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e; exact .inl (resultAlloc r hr').2
    · rcases List.mem_cons.mp ho with e | ho
      · cases e
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨l, hl, e⟩ := List.mem_map.mp ho
        obtain ⟨_, -, -, h8, -, hle⟩ := (spot_of_locOk laws (ready.ok l hl)).2 o e
        exact ⟨h8, by show o + 8 ≤ (t.frameOf fn).stackBytes; omega⟩
      · obtain ⟨r', -, e⟩ := List.mem_map.mp ho; cases e
  obtain ⟨after, run, done⟩ := parallelMove_runs laws patterns place moves
    { tempIn := List.mem_cons_self ..
      distinct := dstsEq ▸ ready.distinct
      noTemp := fun m hm e => by
        obtain ⟨j, h, rfl⟩ := moveOf m hm
        rw [moveAt] at e
        obtain ⟨-, alloc⟩ := (spot_of_locOk laws (ready.ok _ (List.getElem_mem _))).1 _ e
        exact (laws.allocatable_ok _ alloc).2 laws.temp_scratch
      srcsKnown := fun m hm s e => by
        obtain ⟨j, h, rfl⟩ := moveOf m hm
        rw [moveAt] at e; cases e
        exact List.mem_map_of_mem (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩) }
    (state := final) (store := fun s => (t.spotValue final s).getD 0)
    { apart := apart
      knownIn := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_of_mem_take hr)))
      dstsIn := fun m hm => by
        obtain ⟨j, h, rfl⟩ := moveOf m hm
        rw [moveAt]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
      dstOk := fun m hm => by
        obtain ⟨j, h, rfl⟩ := moveOf m hm
        rw [moveAt]; exact (locOk_spot laws (ready.ok _ (List.getElem_mem _))).1
      holds := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        simp only [List.length_take] at hj
        simp [spotValue, ready.held j (by omega) (by omega)]
      body := ready.body }
    hcode
  refine ⟨after, run, ⟨List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) ready.distinct,
    by have := done.writes; rw [dstsEq] at this; exact this, run.sp, fun j h h' => ?_⟩⟩
  have := done.dsts _ (List.getElem_mem (l := moves) (show j < moves.length by omega))
  rw [moveAt] at this
  simpa [Src.eval, spotValue, ready.held j h' (by omega)] using this

/-- **A call agrees with Lin's step after it.** When the callee returns as `ExitOk` says and the
result moves place the result words in the destinations, the state agrees with Lin's state after
the call: a destination holds its word, and every other location live after the call is one the
call keeps. A kept register is callee-saved, which the callee gives back, and a kept spill slot
is hidden from Lin and outside the callee's stack, which the callee keeps. -/
theorem agrees_after_call {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {instrs : List t.Instr} (ok : t.SelectOk fn instrs) {frameAt : t.FrameAt}
    {lin : Lin.State (Loc t.Reg) 64} {mach callState final after : t.State}
    {outcome : CallOutcome 64} (made : t.CallMade fn frameAt lin mach callState final outcome)
    {sym : String} {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : fn.code[lin.pc]? = some (.call sym args dsts)) {junk vals : Loc t.Reg → Word 64}
    (hvals : Lin.setVals (fun l => if t.kit.conv.callClobbers l then junk l else lin.vals l)
      dsts outcome.results = some vals)
    (moved : t.ResultsMoved fn frameAt dsts outcome.results final after) :
    t.Agrees (t.kit.ctxOf fn) frameAt
      { lin with pc := lin.pc + 1, vals, mem := outcome.mem, world := outcome.world,
                 calls := lin.calls + 1 } after := by
  have back := agrees_after_callee laws made
  obtain ⟨postRegs, post, postIn⟩ := moved.writes
  obtain ⟨len, hset⟩ := setVals_getElem hvals moved.distinct
  have dstOk : ∀ loc ∈ dsts, t.kit.locOk fn loc = true := fun loc h =>
    instr_locOk ok hget (by simpa [defsOf] using h)
  -- a register a result move writes is a destination's or scratch
  have postReg : ∀ r ∈ postRegs, Loc.reg r ∈ dsts ∨ r ∈ t.kit.conv.scratch := fun r hr =>
    (postIn r hr).imp_left fun h => by
      obtain ⟨s, hs, hr'⟩ := List.mem_flatMap.mp h
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
      cases l with
      | reg _ => simp only [SelCtx.spot, spotRegs, List.mem_singleton] at hr'; subst hr'; exact hl
      | stack _ => simp [SelCtx.spot, spotRegs] at hr'
  -- a word a result move writes is a destination's spill slot
  have postWord : ∀ w ∈ (dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords frameAt.sp),
      ∃ n, Loc.stack n ∈ dsts ∧ w = frameAt.sp.toNat + (t.frameOf fn).spillOffset n := by
    intro w hw
    obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    cases l with
    | reg _ => simp [SelCtx.spot, spotWords] at hw
    | stack n => simp only [SelCtx.spot, spotWords, List.mem_singleton] at hw; exact ⟨n, hl, hw⟩
  have frameTop : frameAt.sp.toNat + (t.frameOf fn).stackBytes = frameAt.top := back.frameTop
  have noWrap := back.noWrap
  have dataLe := (frame_words (t.frameOf fn)).2.2.2
  refine back.of_writes ⟨⟨postRegs, _, post, fun r hr callee => .inl ?_, fun w hw => ?_⟩,
    moved.sp⟩ ⟨rfl, rfl⟩ fun loc live => ?_
  · rcases postReg r hr with h | h
    · exact defs_saved laws hget (by simpa [defsOf] using h) callee
    · exact absurd callee (not_callee laws (.inr h))
  · obtain ⟨n, hn, rfl⟩ := postWord w hw
    obtain ⟨_, ⟨⟩, -, -, -, below⟩ := (spot_of_locOk laws (dstOk _ hn)).2 _ rfl
    have below : (t.frameOf fn).spillOffset n + 8 ≤ (t.frameOf fn).dataOffset := below
    exact ⟨by omega, by rw [ctxOf_frame]; omega⟩
  -- a destination holds its word, and another live location is one the call keeps
  by_cases hdst : loc ∈ dsts
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdst
    show t.spotValue after _ = some (vals dsts[j])
    rw [hset j hj (by omega)]; exact moved.holds j hj (by omega)
  rcases live_after_call laws ok hget live with h | ⟨before, notCaller⟩
  · exact absurd h hdst
  have locOk := live_locOk laws ok before
  show t.spotValue after _ = some (vals loc)
  rw [setVals_other hvals hdst]
  have kept : t.kit.conv.callClobbers loc = false := by
    cases loc <;> simp_all [RegConv.callClobbers]
  simp only [kept, Bool.false_eq_true, ite_false]
  rw [← made.agrees.live loc before]
  cases loc with
  | reg r =>
    -- a kept register is callee-saved, and the result moves do not write it
    obtain ⟨notScratch, notReserved⟩ := (locOk_spot laws locOk).2.1 r rfl
    have callee := (laws.saved_ok r notReserved notScratch).1.resolve_left (notCaller r rfl)
    show t.regs after r = t.regs mach r
    rw [post.regs r fun hr => (postReg r hr).elim hdst notScratch, made.regKept laws callee]
  | stack n =>
    -- a kept spill slot is apart from the result moves' words, and the callee keeps it
    have spill := (locOk_spot laws locOk).2.2 n rfl
    show t.spotValue after (.slot ((t.frameOf fn).spillOffset n)) =
      t.spotValue mach (.slot ((t.frameOf fn).spillOffset n))
    rw [← made.slotKept laws spill.1]
    refine post.slot_apart (moved.sp.trans back.sp) back.sp back.defined fun w hw => ?_
    obtain ⟨n', hn', rfl⟩ := postWord w hw
    have := (frame_words (t.frameOf fn)).2.1 n n' fun e => hdst (e ▸ hn')
    rw [wordAt_addr _ (by omega)]; omega

/-! ## The call -/

/-- What `selectCall` gave: no more result words than result registers, at distinct spots, the
code of the register arguments and of the results, and the pattern made of them. This is
proof-only evidence. -/
structure CallPattern (t : SelTarget) (sym : String) (srcs : List (Src (Spot t.Reg)))
    (dsts : List (Spot t.Reg)) (argCode resultCode pat : List t.Instr) : Prop where
  /-- no more result words than result registers -/
  few : dsts.length ≤ t.kit.conv.results.length
  /-- the result spots are distinct -/
  distinct : allDistinct dsts = true
  /-- the register arguments move at once -/
  args : t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.args srcs) = .ok argCode
  /-- the results move at once -/
  results : t.kit.parallelMove t.kit.temp (resultMoves dsts t.kit.conv.results) = .ok resultCode
  /-- the pattern -/
  shape : pat = t.kit.stackArgCode srcs ++ argCode ++ [t.kit.call sym] ++ resultCode

theorem selectCall_ok {t : SelTarget} {ctx : SelCtx t.Reg} {sym : String}
    {srcs : List (Src (Spot t.Reg))} {dsts : List (Spot t.Reg)} {pat : List t.Instr}
    (h : t.kit.selectCall ctx sym srcs dsts = .ok pat) :
    ∃ argCode resultCode, t.CallPattern sym srcs dsts argCode resultCode pat := by
  simp only [SelKit.selectCall, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i few
  split at h
  · cases h
  rename_i distinct
  split at h
  · cases h
  rename_i argCode hargs
  split at h
  · cases h
  rename_i resultCode hresults
  cases h
  exact ⟨argCode, resultCode, by simp at few; omega, by simpa using distinct, hargs, hresults, rfl⟩

/-- A run that keeps the stack pointer in bounds keeps it in wider bounds. -/
theorem SpWithin.widen {t : SelTarget} {env : t.Env} {state : t.State} {steps low high low' high' : Nat}
    (within : t.SpWithin env state steps low high) (hlow : low' ≤ low) (hhigh : high ≤ high') :
    t.SpWithin env state steps low' high' := fun k s hk hs => (within k s hk hs).widen hlow hhigh

/-- What code writes it writes whatever the next address is set to after it. -/
theorem Writes.withPc {t : SelTarget} (laws : t.Laws) {regs : List t.Reg} {words : List Nat}
    {state next : t.State} (writes : t.Writes regs words state next) (addr : BitVec 64) :
    t.Writes regs words state (t.withPc next addr) := by
  refine ⟨⟨fun r h => ?_, fun r h => ?_, ?_, ?_⟩, fun a h => ?_, ?_, fun h a => ?_⟩ <;>
    simp only [laws.regs_withPc, laws.world_withPc, laws.exitStatus_withPc, laws.mem_withPc,
      laws.undef_withPc]
  · exact writes.regs r h
  · exact writes.defRegs r h
  · exact writes.world
  · exact writes.exitStatus
  · exact writes.bytes a h
  · exact writes.regions
  · exact writes.defined h a

/-- **The pattern of a call simulates Lin's step.** From a state that agrees with Lin at a `call`,
at the start of its pattern, the machine places the arguments, runs the call and the callee, and
moves the results, reaching the start of the next pattern in a state that agrees with Lin's state
after the call; or the callee ends the process at an `exit`. While the callee runs, the stack
pointer stays in its stack, which lies in the call's stack below the frame. -/
theorem call_pattern {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {image : t.SelImage}
    {frameAt : t.FrameAt} {lin lin' : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach) {sym : String}
    {args : List (Lin.Operand (Loc t.Reg))} {dsts : List (Loc t.Reg)}
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts)) :
    ∃ steps mach', t.CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨junk, hstep⟩ := at_.step
  have placed := at_.placed
  have ok := select_ok placed.selected
  have agrees := at_.at_.agrees
  have frameTop : frameAt.sp.toNat + (t.frameOf image.fn).stackBytes = frameAt.top := agrees.frameTop
  have lowLe := agrees.stackWritable.1
  have := at_.stack; have := at_.low; have noWrap := agrees.noWrap
  have symStack : (t.frameOf image.fn).stackBytes + image.placement.symbolStack sym ≤
      t.stackNeed image.placement image.fn := by
    unfold stackNeed
    apply Nat.add_le_add_left; apply le_foldr_max
    exact List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩
  obtain ⟨outLe, outBelow⟩ := outArgWords_le laws hget
  have dataLe := (frame_words (t.frameOf image.fn)).2.2.2
  -- the pattern and Lin's step
  obtain ⟨pat, hpat, -, hat, hnext⟩ := pattern_at placed.selected hget
  obtain ⟨argCode, resultCode, shape⟩ := selectCall_ok hpat
  obtain ⟨outcome, vals, hcall, hvals, rfl⟩ := lin_step_call hget hstep
  rw [shape.shape] at hat hnext
  have parts := PieceAt.append hat
  have parts' := PieceAt.append parts.1
  -- the arguments, in `stepCode` and so on the machine
  obtain ⟨mid, runArgs, placedArgs⟩ := call_args_run laws patterns ok agrees hget shape.args
  obtain ⟨first, hfirst, withinFirst⟩ := (runArgs.codeSteps parts'.1 agrees.spIn).machine laws
    (placed.placedIn at_.at_.codeIn) agrees.running (agrees.spIn.of_sp runArgs.sp)
  rw [show codeAddr image.placement image.asm (t.patternStart image.fn lin.pc) = t.pc mach from
    at_.at_.pc.symm, laws.withPc_pc] at hfirst withinFirst
  let index := t.patternStart image.fn lin.pc +
    (t.kit.stackArgCode (args.map (t.kit.ctxOf image.fn).src) ++ argCode).length
  let callState := t.withPc mid (codeAddr image.placement image.asm index)
  obtain ⟨regsPre, wordsPre, writesPre, whichPre, wordsIn⟩ := placedArgs.writes
  have preCall : t.CallPre image.fn frameAt mach callState :=
    ⟨regsPre, wordsPre, writesPre.withPc laws _, by rw [laws.regs_withPc]; exact runArgs.sp,
      whichPre, fun w hw => by
        obtain ⟨i, lt, rfl⟩ := wordsIn w hw
        simp only [Lin.Operand.evalList, List.length_map] at lt; omega⟩
  have agreesCall := agrees_at_call laws agrees preCall
  -- the call and the callee
  let call : t.CallFrom := ⟨callState, index, sym, frameAt.sp, Lin.Operand.evalList lin.vals args,
    lin.mem, frameAt.hidden (t.frameOf image.fn)⟩
  have ready : t.CallReady image call :=
    { instr := by
        show image.instrs[index]? = _; simpa [index] using parts'.2 0 (by simp)
      called := mem_callSyms hget
      pc := laws.pc_withPc _ _
      running := agreesCall.running
      codeIn := ((placed.placedIn at_.at_.codeIn).of_kept (MemKept.of_stepN laws first hfirst)).codeIn
      sp := agreesCall.sp
      aligned := agreesCall.inBody.aligned
      below := show image.placement.symbolStack sym + t.retBytes ≤ frameAt.sp.toNat by omega
      writable := writable_sub agreesCall.stackWritable.2
        (show frameAt.low ≤ frameAt.sp.toNat - image.placement.symbolStack sym by omega)
        (show frameAt.sp.toNat - image.placement.symbolStack sym + image.placement.symbolStack sym ≤
          frameAt.low + (frameAt.top - frameAt.low) by omega)
      defined := agreesCall.defined
      keptDefined := agreesCall.keptDefined
      args := ⟨fun i h h' => by rw [laws.regs_withPc]; exact placedArgs.args.regArgs i h h',
        fun i h above => by
          have := placedArgs.args.stackArgs i h above
          show t.wordAt (t.withPc mid (codeAddr image.placement image.asm index)) frameAt.sp _ =
            some (Lin.Operand.evalList lin.vals args)[i]
          simp only [wordAt, load8, anyUndef, laws.mem_withPc, laws.undef_withPc] at this ⊢
          exact this⟩
      argsFit := by simp only [call, Lin.Operand.evalList, List.length_map]; omega
      view := agreesCall.mem
      hiddenStack := fun a h => by
        simp only [call, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
        exact FrameAt.below_hidden frameTop (by omega) (by omega) }
  obtain ⟨bytes, hpatch, -⟩ := placed.placed
  obtain ⟨addr, haddr⟩ := laws.call_symbol image.placement image.instrs image.asm bytes index sym
    placed.assembled hpatch ready.instr
  have room := placed.callees.stackRoom sym (mem_callSyms hget) addr _ _ _ _ haddr hcall
  obtain ⟨steps, final, hrun, withinCall, hcase⟩ := call_runs laws patterns placed ready (by
    rw [show t.world callState = lin.world from agreesCall.world]; exact hcall)
  have ran : t.stepN image.env (first + steps) mach = some final := by
    rw [stepN_add, hfirst, Option.bind_some]; exact hrun
  have within := withinFirst.append hfirst (withinCall.widen
    (show frameAt.low ≤ frameAt.sp.toNat - image.placement.symbolStack sym by omega)
    (show frameAt.sp.toNat ≤ frameAt.top by omega))
  rcases hcase with exit | early
  · -- the callee returned: the frame is as before the call, and the results move
    have made : t.CallMade image.fn frameAt lin mach callState final outcome :=
      ⟨agrees, preCall, ⟨_, _, exit, room,
        show frameAt.low + image.placement.symbolStack sym ≤ frameAt.sp.toNat by omega⟩,
        placed.callees.keepsRegions sym (mem_callSyms hget) _ _ _ _ hcall⟩
    have back := agrees_after_callee laws made
    have distinct := allDistinct_nodup shape.distinct
    obtain ⟨after, runResults, moved⟩ := call_results_run laws patterns (final := final)
      ⟨back.inBody, fun loc h => instr_locOk ok hget (by simpa [defsOf] using h), distinct,
        ⟨(setVals_getElem hvals (List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) distinct)).1,
          by simpa using shape.few⟩, exit.results⟩ shape.results
    refine Reached.done laws placed ⟨ran, within, exit.pc, exit.running,
      ((placed.placedIn at_.at_.codeIn).of_kept (MemKept.of_stepN laws _ ran)).codeIn⟩ ?_
      (agrees_after_call laws ok made hget hvals moved)
    have := runResults.codeSteps parts.2 back.spIn
    have start : t.patternStart image.fn lin.pc + (t.kit.stackArgCode
        (args.map (t.kit.ctxOf image.fn).src) ++ argCode ++ [t.kit.call sym]).length = index + 1 := by
      simp [index]; omega
    have stop : index + 1 + resultCode.length = t.patternStart image.fn (lin.pc + 1) := by
      rw [hnext]; simp [index]; omega
    rw [start, stop] at this; exact this
  · exact ⟨first + steps, final, ran, within, .inr (early.extend (List.prefix_refl _))⟩

end SelTarget

end Millipede.Backend
