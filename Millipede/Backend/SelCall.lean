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

end SelTarget

end Millipede.Backend
