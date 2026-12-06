module

public import Millipede.Target.X64.SelEntry
public import Millipede.Target.X64.SelPattern

/-!
# The return pattern

`selectReturn` proves `SelectReturn.Statement`: from a state that agrees with Lin at a `ret`, the
machine moves the result words to `rax` and `rdx` with `parallelMove_runs`, releases the body of
the frame, pops the saved registers and `rbp` with `pops_run`, and returns to the return address
that the prologue left on the stack. The bytes the pops read are those the prologue pushed, which
`Agrees.savedKept` keeps and `pushedMem_readNat` reads back, so every saved register gets its value
at entry back.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)

/-! ## Pops -/

/-- What a run of pops leaves: `rsp` raised by eight bytes a word, each popped register holding
its word, and everything else as it was. This is proof-only evidence. -/
structure PoppedAll (top count : Nat) (regs : List Reg) (word : Nat → BitVec 64)
    (state final : MachState) : Prop where
  /-- `rsp` is raised -/
  rsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * count))
  /-- every register not popped is kept -/
  others : ∀ r, r ∉ regs → r ≠ .rsp → final.regs r = state.regs r
  /-- the register popped `j`-th holds the word at its place, when no register is popped twice -/
  popped : regs.Nodup → ∀ j (h : j < regs.length),
    final.regs regs[j] = some (word (count + regs.length - j - 1))
  /-- the memory is kept -/
  mem : final.mem = state.mem
  /-- the marks of undefined bytes are kept -/
  undef : final.undef = state.undef
  /-- the events are kept -/
  world : final.world = state.world
  /-- the exit status is kept -/
  exitStatus : final.exitStatus = state.exitStatus

/-- **Pops run.** From `rsp` at `top - 8 * n`, pops of registers other than `rsp`, from stack
words that hold defined words, raise `rsp` and leave each popped register holding its word. The
word at `top - 8 * (k + 1)` is `word k`. -/
theorem pops_run (top : Nat) (fits : top < 2 ^ 64) (word : Nat → BitVec 64) :
    ∀ (regs : List Reg) (n : Nat) (state : MachState),
      state.regs .rsp = some (BitVec.ofNat 64 (top - 8 * n)) → regs.length ≤ n → 8 * n ≤ top →
      (∀ r ∈ regs, r ≠ .rsp) →
      (∀ j, j < regs.length →
        state.loadAt 8 (top - 8 * (n - j)) = some (some (word (n - j - 1)))) →
      ∃ final, execStraight (regs.map .pop) state = some final ∧
        PoppedAll top (n - regs.length) regs word state final := by
  intro regs
  induction regs with
  | nil =>
    intro n state held _ _ _ _
    exact ⟨state, rfl, ⟨by simpa using held, fun _ _ _ => rfl, fun _ _ h => by simp at h, rfl, rfl,
      rfl, rfl⟩⟩
  | cons r rest ih =>
    intro n state held len fitsN notRsp loads
    simp only [List.length_cons] at len
    have first := loads 0 (by simp)
    simp only [Nat.sub_zero] at first
    let raised : MachState :=
      { (state.setReg .rsp (BitVec.ofNat 64 (top - 8 * (n - 1)))).setRegOpt r
          (some (word (n - 1))) with rip := state.rip }
    have toNat : (BitVec.ofNat 64 (top - 8 * n)).toNat = top - 8 * n := by
      simp only [BitVec.toNat_ofNat]; omega
    have add : BitVec.ofNat 64 (top - 8 * n) + 8#64 = BitVec.ofNat 64 (top - 8 * (n - 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have runFirst : execPlain state state.rip (.pop r) = some raised := by
      simp [execPlain, MachState.pop, held, toNat, first, add, raised]
    have rNe := notRsp r (by simp)
    have raisedRsp : raised.regs .rsp = some (BitVec.ofNat 64 (top - 8 * (n - 1))) := by
      simp [raised, MachState.setRegOpt, MachState.setReg, Ne.symm rNe]
    obtain ⟨final, runRest, popped⟩ := ih (n - 1) raised raisedRsp (by omega) (by omega)
      (fun r' hr' => notRsp r' (by simp [hr']))
      (fun j hj => by
        rw [show raised.loadAt 8 = state.loadAt 8 from rfl,
          show n - 1 - j = n - (j + 1) by omega]
        exact loads (j + 1) (by simp; omega))
    refine ⟨final, by simp [execStraight, runFirst, runRest], ?_⟩
    have raisedOthers : ∀ r', r' ≠ r → r' ≠ .rsp → raised.regs r' = state.regs r' := by
      intro r' ne ne'; simp [raised, MachState.setRegOpt, MachState.setReg, ne, ne']
    refine ⟨by rw [popped.rsp, List.length_cons, show n - 1 - rest.length = n - (rest.length + 1) by omega],
      fun r' notIn ne => ?_, fun nodup j hj => ?_, popped.mem, popped.undef, popped.world,
      popped.exitStatus⟩
    · simp only [List.mem_cons, not_or] at notIn
      rw [popped.others r' notIn.2 ne, raisedOthers r' notIn.1 ne]
    · have restNodup := (List.nodup_cons.mp nodup)
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [popped.others r restNodup.1 rNe]
        simp [raised, MachState.setRegOpt]
        congr 1; omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        rw [popped.popped restNodup.2 j (by simpa using hj)]
        congr 2; simp; omega

/-! ## Lin's return and its pattern -/

/-- Lin returns only at a `ret`, with the words of its operands, its memory without the data
block's region, and its events. -/
theorem step_returned {setting : Lin.Setting (Loc Reg) 64} {code : List (Lin.Instr (Loc Reg))}
    {state : Lin.State (Loc Reg) 64} {dataAddr dataBytes : Nat} {out : Lin.Returned 64}
    (h : (Lin.step setting code state).map (Lin.Config.leave dataAddr dataBytes) =
      some (.returned out)) :
    ∃ vals, code[state.pc]? = some (.ret vals) ∧
      out.outcome.results = Lin.Operand.evalList state.vals vals ∧
      out.outcome.mem = leaveFrame state.mem dataAddr dataBytes ∧
      out.outcome.world = state.world := by
  simp only [Lin.step] at h
  split at h
  · simp at h
  rename_i instr hget
  cases instr
  case ret vals =>
    simp only [Option.map_some, Lin.Config.leave, Option.some.injEq, Lin.Config.returned.injEq] at h
    exact ⟨vals, hget, by rw [← h], by rw [← h], by rw [← h]⟩
  all_goals
    simp only [Lin.State.next, Lin.State.jump, Option.map_eq_some_iff] at h
    obtain ⟨config, hconfig, hleave⟩ := h
    cases config
    · simp [Lin.Config.leave] at hleave
    first
    | (simp [Lin.State.jump] at hconfig; done)
    | (split at hconfig <;> simp [Lin.State.jump, Option.map_eq_some_iff] at hconfig <;> done)

/-- What the pattern of a return is: at most two result words moved at once, then the
epilogue. -/
theorem selectRet_ok {ctx : SelCtx} {srcs : List Src} {pat : List Instr}
    (h : selectRet ctx srcs = .ok pat) :
    srcs.length ≤ resultRegs.length ∧ ∃ code, parallelMove .r10 .r11
      ((resultRegs.zip srcs).map fun (r, src) => { dst := .reg r, src }) = .ok code ∧
      pat = code ++ epilogue ctx.frame := by
  unfold selectRet at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i few
  split at h
  · cases h
  rename_i code hcode
  cases h
  exact ⟨by simp at few; omega, code, hcode, rfl⟩

/-! ## The result moves -/

theorem resultMoves_distinct (srcs : List Src) (few : srcs.length ≤ resultRegs.length) :
    (((resultRegs.zip srcs).map fun (r, src) => ({ dst := .reg r, src } : Move)).map
      (·.dst)).Nodup := by
  match srcs, few with
  | [], _ => simp
  | [_], _ => simp [resultRegs]
  | [_, _], _ => simp [resultRegs]

theorem mem_resultMoves {srcs : List Src} {m : Move}
    (hm : m ∈ (resultRegs.zip srcs).map fun (r, src) => ({ dst := .reg r, src } : Move)) :
    ∃ r ∈ resultRegs, ∃ src ∈ srcs, m = { dst := .reg r, src } := by
  obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
  exact ⟨r, List.of_mem_zip hp |>.1, src, List.of_mem_zip hp |>.2, rfl⟩

/-- **The result moves run.** At a `ret`, from a state that agrees with Lin, the parallel move of
the result words leaves each in its result register, writing nothing but the result registers
and the scratch registers, and keeps `rsp`. -/
theorem return_moves (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (selOk : SelectOk fn instrs)
    (fits : (Frame.ofFn fn).stackBytes < 2 ^ 31) (frameAt : FrameAt)
    (lin : Lin.State (Loc Reg) 64) (mach : MachState)
    (agrees : Agrees (SelCtx.ofFn fn) frameAt lin mach) (vals : List (Lin.Operand (Loc Reg)))
    (hget : fn.code[lin.pc]? = some (.ret vals)) (code : List Instr)
    (hcode : parallelMove .r10 .r11 ((resultRegs.zip (vals.map (SelCtx.ofFn fn).src)).map
      fun (r, src) => { dst := .reg r, src }) = .ok code)
    (few : vals.length ≤ resultRegs.length) :
    ∃ mach1, execStraight code mach = some mach1 ∧
      (∀ i (h : i < vals.length) (h' : i < resultRegs.length),
        mach1.regs resultRegs[i] = some (Lin.Operand.eval lin.vals vals[i])) ∧
      Writes [.r11, .r10, .rax, .rdx] [] mach mach1 ∧
      ∀ k st, k < code.length → execStraight (code.take k) mach = some st →
        st.regs .rsp = some frameAt.rsp := by
  let moves : List Move := (resultRegs.zip (vals.map (SelCtx.ofFn fn).src)).map
    fun (r, src) => { dst := .reg r, src }
  let uses := Backend.usesOf (Lin.Instr.ret vals)
  let known : List Spot := uses.map (SelCtx.ofFn fn).spot
  let spots : List Spot := [.reg .rax, .reg .rdx] ++ known ++ [.reg .r10]
  have reads := (liveAt selOk hget).reads
  have usesOk : ∀ l ∈ uses, locOk fn l = true := fun l hl => live_locOk selOk (reads l hl)
  have resultReg : ∀ r ∈ resultRegs, r = .rax ∨ r = .rdx := by simp [resultRegs]
  have apart : SpotsApart .r11 frameAt.rsp spots := by
    apply SpotsApart.frame
    · intro r hr
      simp only [spots, known, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
        or_false] at hr
      rcases hr with ((e | e) | ⟨l, hl, e⟩) | e
      · cases e; decide
      · cases e; decide
      · have := (spot_ok fn l (usesOk l hl) fits).1 r e; exact ⟨this.1, this.2.1⟩
      · cases e; decide
    · intro m hm
      simp only [spots, known, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
        or_false] at hm
      rcases hm with ((e | e) | ⟨l, hl, e⟩) | e
      · cases e
      · cases e
      · exact (spot_ok fn l (usesOk l hl) fits).2 m e
      · cases e
  let store : Spot → BitVec 64 := fun s => (mach.spotValue s).getD 0
  have holdsLoc : ∀ l ∈ uses, store ((SelCtx.ofFn fn).spot l) = lin.vals l := fun l hl => by
    simp [store, agrees.live l (reads l hl)]
  have srcEval : ∀ v ∈ vals, ((SelCtx.ofFn fn).src v).eval store = Lin.Operand.eval lin.vals v := by
    intro v hv
    cases v with
    | loc l =>
      exact holdsLoc l (List.mem_flatMap.mpr ⟨.loc l, hv, by simp [Backend.operandLocs]⟩)
    | imm value => rfl
  have srcIn : ∀ v ∈ vals, ∀ s, (SelCtx.ofFn fn).src v = .loc s → s ∈ known := by
    intro v hv s hs
    cases v with
    | loc l =>
      simp only [SelCtx.src, Lin.Operand.loc.injEq] at hs
      subst hs
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨.loc l, hv, by simp [Backend.operandLocs]⟩)
    | imm _ => cases hs
  obtain ⟨mach1, run, dsts, -, writes⟩ := parallelMove_runs apart (by simp [spots]) moves code hcode
    (resultMoves_distinct _ (by simpa using few))
    (fun m hm e => by
      obtain ⟨r, hr, _, _, rfl⟩ := mem_resultMoves hm
      cases e; simp [resultRegs] at hr)
    (fun m hm => by
      obtain ⟨r, hr, _, _, rfl⟩ := mem_resultMoves hm
      rcases resultReg r hr with rfl | rfl <;> simp [spots])
    known (fun s hs => by simp [spots, hs])
    (fun m hm s hs => by
      obtain ⟨r, hr, src, hsrc, rfl⟩ := mem_resultMoves hm
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hsrc
      exact srcIn v hv s hs)
    mach store (fun m hm word e => by obtain ⟨_, _, _, _, rfl⟩ := mem_resultMoves hm; cases e)
    (fun s hs => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
      simp [store, agrees.live l (reads l hl)])
    agrees.rsp agrees.defined
  refine ⟨mach1, run, fun i h h' => ?_, writes.mono (fun r hr => ?_) (fun w hw => ?_),
    fun k st _ ran => ?_⟩
  · have hm : moves[i]'(by simp [moves]; omega) ∈ moves := List.getElem_mem _
    have := dsts _ hm
    simp only [moves, List.getElem_map, List.getElem_zip] at this
    rw [srcEval _ (List.getElem_mem _)] at this
    simpa [MachState.spotValue] using this
  · simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hr
    rcases hr with rfl | rfl | ⟨_, ⟨m, hm, rfl⟩, hr⟩
    · simp
    · simp
    · obtain ⟨r', hr', _, _, rfl⟩ := mem_resultMoves hm
      simp only [Spot.regs, List.mem_singleton] at hr
      subst hr
      rcases resultReg _ hr' with rfl | rfl <;> simp
  · simp only [List.mem_flatMap, List.mem_map] at hw
    obtain ⟨_, ⟨m, hm, rfl⟩, hw⟩ := hw
    obtain ⟨_, _, _, _, rfl⟩ := mem_resultMoves hm
    simp [Spot.words] at hw
  · rw [execStraight_rsp (fun i hi => parallelMove_keepsRsp hcode (by decide) (by decide)
      (fun m hm r e => by
        obtain ⟨r', hr', _, _, rfl⟩ := mem_resultMoves hm
        cases e; rcases resultReg _ hr' with rfl | rfl <;> decide) i
      (List.mem_of_mem_take hi)) ran]
    exact agrees.rsp

/-! ## The epilogue -/

/-- The epilogue before its `ret`: release the body, then pop the saved registers and `rbp`. -/
def epilogueHead (frame : Frame) : List Instr :=
  (if frame.bodyBytes = 0 then [] else [.aluRI .add .rsp frame.bodyBytes]) ++
    (frame.savedRegs.reverse ++ [Reg.rbp]).map Instr.pop

theorem epilogue_eq (frame : Frame) : epilogue frame = epilogueHead frame ++ [.ret] := by
  simp [epilogue, epilogueHead]

theorem savedRegs_nodup (fn : Lin.Fn (Loc Reg)) : (Frame.ofFn fn).savedRegs.Nodup :=
  List.Nodup.sublist List.filter_sublist (by decide)

/-- What the epilogue before its `ret` leaves: `rsp` at the return address, `rbp` and the saved
registers holding the words the prologue pushed, and everything else as it was. This is
proof-only evidence. -/
structure Restored (frame : Frame) (entry : MachState) (rsp : BitVec 64)
    (state final : MachState) : Prop where
  /-- `rsp` points at the return address -/
  rspAt : final.regs .rsp = some rsp
  /-- `rbp` holds its word at entry -/
  rbp : final.regs Reg.rbp = some ((entry.regs Reg.rbp).getD 0)
  /-- each saved register holds its word at entry -/
  saved : ∀ r ∈ frame.savedRegs, final.regs r = some ((entry.regs r).getD 0)
  /-- every other register is kept -/
  others : ∀ r, r ∉ frame.savedRegs → r ≠ Reg.rbp → r ≠ Reg.rsp → final.regs r = state.regs r
  /-- the memory is kept -/
  mem : final.mem = state.mem
  /-- the marks of undefined bytes are kept -/
  undef : final.undef = state.undef
  /-- the events are kept -/
  world : final.world = state.world
  /-- the exit status is kept -/
  exitStatus : final.exitStatus = state.exitStatus

/-- **The epilogue runs up to its `ret`.** From the body's `rsp`, with the saved area holding the
words the prologue pushed, releasing the body and popping the saved registers and `rbp` restores
them, with `rsp` within the frame before each instruction. -/
theorem epilogue_run (fn : Lin.Fn (Loc Reg)) (entry state : MachState) (rsp : BitVec 64)
    (held : state.regs .rsp = some (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)))
    (room : (Frame.ofFn fn).stackBytes ≤ rsp.toNat + 8) (noWrap : rsp.toNat + 8 < 2 ^ 64)
    (writable : state.mem.writable (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)
      (Frame.ofFn fn).stackBytes = true)
    (savedBytes : ∀ a, rsp.toNat + 8 - (Frame.ofFn fn).stackBytes + (Frame.ofFn fn).bodyBytes ≤ a →
      a < rsp.toNat + 8 → state.mem.bytes a = (pushedMem entry.mem rsp.toNat 0
        ((Reg.rbp :: (Frame.ofFn fn).savedRegs).map fun r => (entry.regs r).getD 0)).bytes a)
    (defined : ∀ a, state.undef a = false) :
    ∃ final, execStraight (epilogueHead (Frame.ofFn fn)) state = some final ∧
      Restored (Frame.ofFn fn) entry rsp state final ∧
      BeforeEach (epilogueHead (Frame.ofFn fn)) state
        (RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8)) := by
  have savedLen := savedRegs_length (Frame.ofFn fn)
  have bodyLe : (Frame.ofFn fn).bodyBytes + 8 * (Frame.ofFn fn).savedRegs.length + 16 =
      (Frame.ofFn fn).stackBytes := by
    unfold Frame.stackBytes Frame.rbpOffset; omega
  let words : List (BitVec 64) :=
    (Reg.rbp :: (Frame.ofFn fn).savedRegs).map fun r => (entry.regs r).getD 0
  let count := (Frame.ofFn fn).savedRegs.length + 1
  have wordsLen : words.length = count := by simp [words, count]
  let popped : List Reg := (Frame.ofFn fn).savedRegs.reverse ++ [Reg.rbp]
  have poppedLen : popped.length = count := by simp [popped, count]
  have inBounds : ∀ (st : MachState) (n : Nat), st.regs .rsp = some (BitVec.ofNat 64 n) →
      rsp.toNat + 8 - (Frame.ofFn fn).stackBytes ≤ n → n ≤ rsp.toNat + 8 →
      RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8) st := fun st n h lo hi =>
    ⟨_, h, by simp only [BitVec.toNat_ofNat]; omega, by simp only [BitVec.toNat_ofNat]; omega⟩
  -- release the body
  obtain ⟨released, runAdd, releasedRsp, releasedRegs, releasedMem, releasedUndef, releasedWorld,
      releasedExit, beforeAdd⟩ : ∃ released,
      execStraight (if (Frame.ofFn fn).bodyBytes = 0 then [] else
        [.aluRI .add .rsp (Frame.ofFn fn).bodyBytes]) state = some released ∧
      released.regs .rsp = some (BitVec.ofNat 64 (rsp.toNat - 8 * count)) ∧
      (∀ r, r ≠ .rsp → released.regs r = state.regs r) ∧ released.mem = state.mem ∧
      released.undef = state.undef ∧ released.world = state.world ∧
      released.exitStatus = state.exitStatus ∧
      BeforeEach (if (Frame.ofFn fn).bodyBytes = 0 then [] else
        [.aluRI .add .rsp (Frame.ofFn fn).bodyBytes]) state
        (RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8)) := by
    by_cases noBody : (Frame.ofFn fn).bodyBytes = 0
    · refine ⟨state, by simp [noBody, execStraight], by rw [held]; congr 2; omega,
        fun _ _ => rfl, rfl, rfl, rfl, rfl, fun k st hk => by simp [noBody] at hk⟩
    · have add : BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) + BitVec.ofInt 64 ((Frame.ofFn fn).bodyBytes : Int) =
          BitVec.ofNat 64 (rsp.toNat - 8 * count) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, count]
        omega
      let released : MachState :=
        { state.setReg .rsp (BitVec.ofNat 64 (rsp.toNat - 8 * count)) with
          flags := (AluOp.eval .add (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes))
            (BitVec.ofInt 64 ((Frame.ofFn fn).bodyBytes : Int))).flags,
          rip := state.rip }
      have run : execPlain state state.rip (.aluRI .add .rsp (Frame.ofFn fn).bodyBytes) =
          some released := by
        simp only [execPlain, held, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          released, Option.some.injEq]
        rw [show (AluOp.eval .add (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes))
          (BitVec.ofInt 64 ((Frame.ofFn fn).bodyBytes : Int))).value =
          some (BitVec.ofNat 64 (rsp.toNat - 8 * count)) by rw [← add]; rfl]
      refine ⟨released, by simp only [noBody, ite_false, execStraight, run, Option.bind_some], ?_, ?_,
        rfl, rfl, rfl, rfl, ?_⟩
      · simp [released, MachState.setReg]
      · intro r ne; simp [released, MachState.setReg, ne]
      · simp only [noBody, ite_false]
        exact .single _ (inBounds _ _ held (by omega) (by omega))
  -- pop the saved registers and `rbp`
  have notRsp : ∀ r ∈ popped, r ≠ .rsp := by
    intro r hr
    simp only [popped, List.mem_append, List.mem_reverse, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact (calleeSaved_ne (savedRegs_ok fn r hr)).1
    · decide
  have loads : ∀ (k j : Nat), j < k → k ≤ count →
      released.loadAt 8 (rsp.toNat - 8 * (count - j)) =
        some (some (words.getD (count - j - 1) 0)) := by
    intro k j hj hk
    rw [MachState.loadAt_eq (by
        rw [releasedMem]
        exact Memory.readable_of_writable (Memory.writable_sub writable (by omega) (by omega)))
      (fun i _ => by rw [releasedUndef, defined])]
    rw [releasedMem, Memory.readNat_congr (mem := pushedMem entry.mem rsp.toNat 0 words)
      (fun i lt => savedBytes _ (by omega) (by omega))]
    have := pushedMem_readNat entry.mem rsp.toNat 0 words (count - j - 1) (by omega) (by omega)
    rw [show rsp.toNat - 8 * (count - j) = rsp.toNat - 8 * (0 + (count - j - 1) + 1) by
      congr 1; omega, this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  have releasedHeld : released.regs .rsp = some (BitVec.ofNat 64 (rsp.toNat - 8 * count)) :=
    releasedRsp
  obtain ⟨final, runPops, done⟩ := pops_run rsp.toNat (by omega) (fun k => words.getD k 0) popped
    count released releasedHeld (by omega) (by omega) notRsp
    (fun j hj => loads popped.length j hj (by omega))
  have nodup : popped.Nodup := by
    refine List.nodup_append.mpr ⟨List.pairwise_reverse.mpr ((savedRegs_nodup fn).imp
      fun h e => h e.symm), by simp, fun r hr r' hr' e => ?_⟩
    simp only [List.mem_reverse] at hr
    simp only [List.mem_singleton] at hr'
    subst hr' e
    exact (calleeSaved_ne (savedRegs_ok fn _ hr)).2 rfl
  have get := done.popped nodup
  refine ⟨final, ?_, ⟨?_, ?_, fun r hr => ?_, fun r notSaved ne ne' => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [epilogueHead, execStraight_append, runAdd, Option.bind_some]; exact runPops
  · rw [done.rsp, poppedLen, Nat.sub_self, Nat.mul_zero, Nat.sub_zero]; simp
  · have at_ : popped[count - 1]'(by omega) = Reg.rbp := by
      simp only [popped]
      rw [List.getElem_append_right (by simp; omega)]
      simp [count]
    have := get (count - 1) (by omega)
    rw [at_, poppedLen, show count - count + count - (count - 1) - 1 = 0 by omega] at this
    rw [this]
    simp [words]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have at_ : popped[(Frame.ofFn fn).savedRegs.length - 1 - j]'(by omega) =
        (Frame.ofFn fn).savedRegs[j] := by
      simp only [popped]
      rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      congr 1; omega
    have := get ((Frame.ofFn fn).savedRegs.length - 1 - j) (by omega)
    rw [at_, poppedLen, show count - count + count -
      ((Frame.ofFn fn).savedRegs.length - 1 - j) - 1 = j + 1 by omega] at this
    rw [this]
    simp [words, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · rw [done.others r (by simp [popped, notSaved, ne]) ne', releasedRegs r ne']
  · rw [done.mem, releasedMem]
  · rw [done.undef, releasedUndef]
  · rw [done.world, releasedWorld]
  · rw [done.exitStatus, releasedExit]
  · -- `rsp` before each instruction
    simp only [epilogueHead]
    refine beforeAdd.append runAdd fun k st hk ran => ?_
    rw [← List.map_take] at ran
    have takeLen : (popped.take k).length = k := by simp at hk; simp; omega
    obtain ⟨st', ran', done'⟩ := pops_run rsp.toNat (by omega) (fun k => words.getD k 0)
      (popped.take k) count released releasedHeld (by simp; omega) (by omega)
      (fun r hr => notRsp r (List.mem_of_mem_take hr))
      (fun j hj => loads k j (by simp at hj; omega) (by simp at hk; omega))
    rw [ran', Option.some.injEq] at ran
    subst ran
    exact inBounds _ _ done'.rsp (by rw [takeLen]; omega) (by omega)

end Millipede.X64
