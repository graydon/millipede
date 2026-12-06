module

public import Millipede.Target.X64.SelCCall
public import Millipede.Target.X64.SelPattern
public import Millipede.Target.X64.SelStep

/-!
# The pattern of a call

`call_pattern` proves that the pattern of a Lin `call` simulates Lin's step on the machine. The
pattern stores the arguments after the sixth to the outgoing words, moves the first six to the
argument registers, calls the symbol, and moves the result words from `rax` and `rdx` to the
destinations. `call_args_run`, `call_runs` and `call_results_run` run these pieces, and
`agrees_after_call` gives agreement with Lin's state after the call.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

open Millipede.Lin (Loc)

/-! ## Lin's step at a call or a system call -/

/-- Lin's step at a call or a system call of a placed selected function, from a machine state at
the start of the instruction's pattern that agrees with Lin's state. This is proof-only
evidence. -/
structure CallStepAt (image : SelImage) (frameAt : FrameAt) (lin lin' : Lin.State (Loc Reg) 64)
    (mach : MachState) : Prop where
  /-- the function is selected, assembled and placed, and its callees realise their meanings -/
  placed : SelPlaced image
  /-- the code is placed -/
  codeIn : CodeIn image.env mach.mem image.placement.code
  /-- the machine agrees with Lin -/
  agrees : Agrees (SelCtx.ofFn image.fn) frameAt lin mach
  /-- the machine is at the start of the pattern of Lin's next instruction -/
  rip : mach.rip = patternAddr image.placement image.asm image.fn lin.pc
  /-- the call's stack holds the function's frame and its callees' stacks -/
  stack : stackNeed image.placement image.fn ≤ frameAt.top - frameAt.low
  /-- the call's stack starts at least a word above zero -/
  low : 8 ≤ frameAt.low
  /-- Lin steps from `lin` to `lin'`, with some junk words for the clobbered locations -/
  step : ∃ junk, Lin.step (frameSetting image.env image.calls image.fn frameAt junk) image.fn.code
    lin = some (.running lin')

/-- The machine answers Lin's step at a call or a system call: it runs `steps` steps from `mach`
to `mach'`, keeping `rsp` in the call's stack, and reaches the start of the next pattern in a
state that agrees with Lin's state after the step, or ends the process at an `exit` whose events
begin Lin's. This is a `Prop`. -/
def CallStepDone (image : SelImage) (frameAt : FrameAt) (lin' : Lin.State (Loc Reg) 64)
    (mach : MachState) (steps : Nat) (mach' : MachState) : Prop :=
  stepN image.env steps mach = some mach' ∧
    RspWithin image.env mach steps frameAt.low frameAt.top ∧
    ((mach'.rip = patternAddr image.placement image.asm image.fn lin'.pc ∧
      Agrees (SelCtx.ofFn image.fn) frameAt lin' mach') ∨
     ExitedEarly { results := [], mem := lin'.mem, world := lin'.world } mach')

/-- Agreement does not depend on `rip`. -/
theorem Agrees.withRip {ctx : SelCtx} {frameAt : FrameAt} {lin : Lin.State (Loc Reg) 64}
    {mach : MachState} (hagree : Agrees ctx frameAt lin mach) (rip : BitVec 64) :
    Agrees ctx frameAt lin { mach with rip } := by
  cases hagree
  constructor <;> assumption

/-- In an agreeing state `rsp` is the body's, which lies in the call's stack. -/
theorem Agrees.rspIn {ctx : SelCtx} {frameAt : FrameAt} {lin : Lin.State (Loc Reg) 64}
    {mach : MachState} (hagree : Agrees ctx frameAt lin mach) :
    RspIn frameAt.low frameAt.top mach :=
  ⟨frameAt.rsp, hagree.rsp, hagree.stackWritable.1, by have := hagree.frameTop; omega⟩

/-- An early exit stays one against an outcome whose events extend the outcome's. -/
theorem ExitedEarly.extend {outcome outcome' : CallOutcome 64} {final : MachState}
    (hexit : ExitedEarly outcome final) (hworld : outcome.world <+: outcome'.world) :
    ExitedEarly outcome' final :=
  ⟨hexit.ended, hexit.eventsPrefix.trans hworld, hexit.lastExits⟩

/-- A run that keeps `rsp` in bounds keeps it in wider bounds. -/
theorem RspWithin.widen {env : MachEnv} {state : MachState} {steps low high low' high' : Nat}
    (within : RspWithin env state steps low high) (lowLe : low' ≤ low) (highLe : high ≤ high') :
    RspWithin env state steps low' high' := fun k reached hk hreached =>
  let ⟨rsp, held, lo, hi⟩ := within k reached hk hreached
  ⟨rsp, held, by omega, by omega⟩

/-! ## Straight pieces of a pattern -/

/-- A pattern `pre ++ instr :: post` at `start` puts `pre` at `start`, `instr` after it and `post`
after that. -/
theorem pattern_split {instrs pat pre post : List Instr} {start : Nat} {instr : Instr}
    (hat : ∀ i (h : i < pat.length), instrs[start + i]? = some pat[i])
    (patEq : pat = pre ++ instr :: post) :
    (∀ i (h : i < pre.length), instrs[start + i]? = some pre[i]) ∧
      instrs[start + pre.length]? = some instr ∧
      ∀ i (h : i < post.length), instrs[start + pre.length + 1 + i]? = some post[i] := by
  subst patEq
  refine ⟨fun i h => ?_, ?_, fun i h => ?_⟩
  · rw [hat i (by simp; omega)]; simp [List.getElem_append_left h]
  · rw [hat _ (by simp)]; simp
  · rw [show start + pre.length + 1 + i = start + (pre.length + 1 + i) by omega,
      hat _ (by simp; omega)]
    simp [List.getElem_append_right, Nat.add_assoc, Nat.add_comm 1 i]

/-- A machine state at the start of a straight piece of a placed function's pattern code: at the
address of the instruction of index `index`, running, with the code placed and `rsp` in
`[low, high]`. This is proof-only evidence. -/
structure PieceStart (image : SelImage) (low high index : Nat) (state : MachState) : Prop where
  /-- the state is at the piece's first instruction -/
  rip : state.rip = codeAddr image.placement image.asm index
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the code is placed -/
  codeIn : CodeIn image.env state.mem image.placement.code
  /-- `rsp` is in bounds -/
  rspIn : RspIn low high state

/-- A straight piece of pattern code at index `index` that keeps `rsp`, run by `execStraight` from
`state` to `final`. This is proof-only evidence. -/
structure PieceRun (image : SelImage) (index : Nat) (piece : List Instr) (state final : MachState) :
    Prop where
  /-- every instruction is straight and keeps `rsp` -/
  keeps : ∀ i ∈ piece, i.isStraight = true ∧ i.keepsRsp = true
  /-- the piece is at `index` -/
  at_ : ∀ i (h : i < piece.length), image.instrs[index + i]? = some piece[i]
  /-- the piece runs -/
  ran : execStraight piece state = some final

/-- **A straight piece runs on the machine** from the address of its first instruction to the
address after it, in the state `execStraight` gives, keeping `rsp` where it was. -/
theorem piece_runs {image : SelImage} (placed : SelPlaced image) {low high index : Nat}
    {piece : List Instr} {state final : MachState} (start : PieceStart image low high index state)
    (run : PieceRun image index piece state final) :
    ∃ steps, stepN image.env steps state =
        some { final with rip := codeAddr image.placement image.asm (index + piece.length) } ∧
      RspWithin image.env state steps low high ∧ final.regs .rsp = state.regs .rsp := by
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
  have rspEq := execStraight_rsp (fun i hi => (run.keeps i hi).2) run.ran
  obtain ⟨r, held, lo, hi⟩ := start.rspIn
  obtain ⟨steps, hrun, within⟩ := (codeSteps_keepsRsp image.instrs (fun i hi => (run.keeps i hi).1)
    (fun i hi => (run.keeps i hi).2) run.at_ ⟨r, held, lo, hi⟩ run.ran).machine placed.assembled
    hpatch hpiece start.codeIn start.running ⟨r, rspEq.trans held, lo, hi⟩
  rw [show { state with rip := codeAddr image.placement image.asm index } = state by
    rw [← start.rip]] at hrun within
  exact ⟨steps, hrun, within, rspEq⟩

/-- The machine answers Lin's step when a run that keeps `rsp` in the call's stack reaches the
start of a straight piece that runs to the start of the next pattern, in a state that agrees with
Lin's state after the step. -/
theorem CallStepDone.of_piece {image : SelImage} (placed : SelPlaced image) {frameAt : FrameAt}
    {lin' : Lin.State (Loc Reg) 64} {mach mid after : MachState} {steps index : Nat}
    {piece : List Instr}
    (ran : stepN image.env steps mach = some mid ∧
      RspWithin image.env mach steps frameAt.low frameAt.top)
    (start : PieceStart image frameAt.low frameAt.top index mid)
    (run : PieceRun image index piece mid after)
    (next : index + piece.length = patternStart image.fn lin'.pc)
    (agrees : Agrees (SelCtx.ofFn image.fn) frameAt lin' after) :
    ∃ steps mach', CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨more, hmore, within, -⟩ := piece_runs placed start run
  exact ⟨steps + more, _, by rw [stepN_add, ran.1, Option.bind_some]; exact hmore,
    ran.2.append ran.1 within, .inl ⟨by simp only [codeAddr, patternAddr, next], agrees.withRip _⟩⟩

/-! ## Operands and register moves -/

/-- The spots of locations selection accepts, followed by registers other than `rsp` and the
scratch register and by words of the frame, are laid out apart. -/
theorem spotsApart_locs {fn : Lin.Fn (Loc Reg)} (fits : (Frame.ofFn fn).stackBytes < 2 ^ 31)
    {scratch : Reg} (scratchOk : scratch = .r10 ∨ scratch = .r11) (rsp : BitVec 64)
    {locs : List (Loc Reg)} (ok : ∀ l ∈ locs, locOk fn l = true) {others : List Spot}
    (regs : ∀ r, Spot.reg r ∈ others → r ≠ .rsp ∧ r ≠ scratch)
    (mems : ∀ m, Spot.mem m ∈ others → FrameWord m) :
    SpotsApart scratch rsp (locs.map (SelCtx.ofFn fn).spot ++ others) := by
  refine SpotsApart.frame _ _ (fun r hr => ?_) (fun m hm => ?_)
    (by rcases scratchOk with rfl | rfl <;> decide)
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨l, hl, e⟩ := List.mem_map.mp hr
      have := (spot_ok fn l (ok l hl) fits).1 r e
      rcases scratchOk with rfl | rfl <;> simp [this]
    · exact regs r hr
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨l, hl, e⟩ := List.mem_map.mp hm
      exact (spot_ok fn l (ok l hl) fits).2 m e
    · exact mems m hm

/-- The operands of a Lin instruction hold their words in a state that agrees with Lin there: an
operand's source, read from the spots, is the operand's word, and a source in a spot is the spot
of a location the instruction uses. -/
theorem operands_held {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} (selOk : SelectOk fn instrs)
    (agrees : Agrees (SelCtx.ofFn fn) frameAt lin mach) {instr : Lin.Instr (Loc Reg)}
    (hget : fn.code[lin.pc]? = some instr) {args : List (Lin.Operand (Loc Reg))}
    (uses : ∀ a ∈ args, ∀ l ∈ Backend.operandLocs a, l ∈ Backend.usesOf instr) :
    ∀ a ∈ args,
      ((SelCtx.ofFn fn).src a).eval (fun s => (mach.spotValue s).getD 0) = a.eval lin.vals ∧
      ∀ s, (SelCtx.ofFn fn).src a = .loc s → s ∈ (Backend.usesOf instr).map (SelCtx.ofFn fn).spot
  | .imm _, _ => ⟨rfl, fun _ e => by cases e⟩
  | .loc l, ha => by
    have hl := uses _ ha l (by simp [Backend.operandLocs])
    refine ⟨by simp [SelCtx.src, Src.eval, agrees.live l ((liveAt selOk hget).reads l hl),
      Lin.Operand.eval], fun s e => ?_⟩
    cases e
    exact List.mem_map_of_mem hl

/-- The moves of `srcs` to the registers `regs`, in order. -/
def regMoves (regs : List Reg) (srcs : List Src) : List Move :=
  (regs.zip srcs).map fun (r, src) => { dst := .reg r, src }

theorem regMoves_getElem (regs : List Reg) (srcs : List Src) (k : Nat)
    (h : k < (regMoves regs srcs).length) :
    (regMoves regs srcs)[k] = ⟨.reg (regs[k]'(by simp [regMoves] at h; omega)),
      srcs[k]'(by simp [regMoves] at h; omega)⟩ := by
  simp [regMoves]

/-- A move of `srcs` to `regs` moves a source to the register of the same index. -/
theorem mem_regMoves {regs : List Reg} {srcs : List Src} {m : Move} (hm : m ∈ regMoves regs srcs) :
    ∃ k, ∃ h : k < regs.length, k < srcs.length ∧ m.dst = .reg regs[k] ∧ m.src ∈ srcs := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
  have lt : k < regs.length ∧ k < srcs.length := by simp [regMoves] at hk; omega
  exact ⟨k, lt.1, lt.2, by rw [regMoves_getElem], by rw [regMoves_getElem]; exact List.getElem_mem _⟩

theorem regMoves_dsts (regs : List Reg) (srcs : List Src) :
    (regMoves regs srcs).map (·.dst) = (regs.take srcs.length).map Spot.reg := by
  apply List.ext_getElem (by simp [regMoves, Nat.min_comm])
  intro k h h'
  simp [regMoves]

/-! ## Facts about the call's frame -/

/-- The outgoing words of a call fit in the frame's outgoing area. -/
theorem outArgWords_le {fn : Lin.Fn (Loc Reg)} {pc : Nat} {sym : String}
    {args : List (Lin.Operand (Loc Reg))} {dsts : List (Loc Reg)}
    (hget : fn.code[pc]? = some (.call sym args dsts)) :
    args.length - argRegs.length ≤ (Frame.ofFn fn).outArgWords :=
  le_foldr_max (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩)

/-- The stack a call's callee may use lies within the call's stack below the frame. -/
theorem symbolStack_le {placement : Placement} {fn : Lin.Fn (Loc Reg)} {pc : Nat} {sym : String}
    {args : List (Lin.Operand (Loc Reg))} {dsts : List (Loc Reg)}
    (hget : fn.code[pc]? = some (.call sym args dsts)) :
    (Frame.ofFn fn).stackBytes + placement.symbolStack sym ≤ stackNeed placement fn :=
  Nat.add_le_add_left (le_foldr_max (x := placement.symbolStack sym)
    (l := fn.code.map fun | .call sym _ _ => placement.symbolStack sym | _ => 0)
    (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩)) _

/-- A selected function's frame is reachable by a 32-bit displacement from `rsp`. -/
theorem frame_fits {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} (selOk : SelectOk fn instrs) :
    (Frame.ofFn fn).stackBytes < 2 ^ 31 := by
  obtain ⟨pro, -, hpro, -, -⟩ := selOk.code
  obtain ⟨-, fitsParams, -⟩ := prologue_ok hpro
  have : (SelCtx.ofFn fn).frame = Frame.ofFn fn := rfl
  simp only [List.length_map, this] at fitsParams; omega

/-- A symbol a `call` of an assembled function names has an address in a placement that patches
the function's bytes. -/
theorem call_symbolAddr {instrs : List Instr} {asm : AsmOut} {placement : Placement}
    {bytes : List UInt8} {index : Nat} {sym : String} (assembled : assemble instrs = .ok asm)
    (patched : patchedBytes placement asm = some bytes)
    (hget : instrs[index]? = some (.call sym)) : ∃ addr, placement.symbolAddr sym = some addr := by
  rw [patchedBytes_eq] at patched
  obtain ⟨current, out, hpatch⟩ := foldlM_some_mem _ asm.relocs asm.bytes bytes patched _
    ((asm.layout_of_holds instrs (assemble_holds instrs asm assembled)).call_reloc hget)
  cases haddr : placement.symbolAddr sym <;> simp_all [patchStep]

/-! ## The pattern -/

/-- What `selectCall` gave: at most two distinct result spots, the code of the register
arguments and of the results, and the pattern made of them. This is proof-only evidence. -/
structure CallPattern (sym : String) (srcs : List Src) (dsts : List Spot) (argCode resultCode : List Instr)
    (pat : List Instr) : Prop where
  /-- at most two result words -/
  few : dsts.length ≤ resultRegs.length
  /-- the result spots are distinct -/
  distinct : allDistinct dsts = true
  /-- the register arguments move at once -/
  args : parallelMove .r10 .r11 (regArgMoves srcs) = .ok argCode
  /-- the results move at once -/
  results : parallelMove .r10 .r11
    ((dsts.zip resultRegs).map fun (dst, r) => { dst, src := .loc (.reg r) }) = .ok resultCode
  /-- the pattern -/
  shape : pat = stackArgCode srcs ++ argCode ++ [.call sym] ++ resultCode

theorem selectCall_ok {ctx : SelCtx} {sym : String} {srcs : List Src} {dsts : List Spot}
    {pat : List Instr} (h : selectCall ctx sym srcs dsts = .ok pat) :
    ∃ argCode resultCode, CallPattern sym srcs dsts argCode resultCode pat := by
  unfold selectCall at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  rename_i few distinct _ argCode hargs _ resultCode hresults
  exact ⟨argCode, resultCode, by simp at few; omega, by simpa using distinct, hargs, hresults, rfl⟩

/-! ## Moves that read none of their destinations -/

/-- Moves none of which reads a destination of another, with distinct destinations, leave each
destination holding its source's word and every other spot as it was. -/
theorem execMoves_apart (store : Spot → BitVec 64) :
    ∀ (seq : List Move), (∀ m ∈ seq, ∀ m' ∈ seq, m.src.reads m'.dst = false) →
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
theorem SpotsKnown.of_all :
    ∀ (seq : List Move) (known : List Spot), (∀ m ∈ seq, ∀ s, m.src = .loc s → s ∈ known) →
      SpotsKnown known seq
  | [], _, _ => trivial
  | m :: rest, known, all =>
    ⟨all m (by simp), SpotsKnown.of_all rest _ fun m' hm s hs =>
      List.mem_cons_of_mem _ (all m' (by simp [hm]) s hs)⟩

/-! ## The arguments -/

/-- The stores of the stack arguments as moves to the outgoing words. -/
def stackArgMoves (srcs : List Src) : List Move :=
  ((srcs.drop argRegs.length).zipIdx).map fun (src, i) => { dst := .mem (Frame.outgoingMem i), src }

theorem stackArgCode_eq (srcs : List Src) :
    stackArgCode srcs = movesCode .r11 (stackArgMoves srcs) := by
  simp [stackArgCode, movesCode, stackArgMoves, List.flatMap_map]

theorem stackArgMoves_length (srcs : List Src) :
    (stackArgMoves srcs).length = srcs.length - argRegs.length := by
  simp [stackArgMoves]

theorem stackArgMoves_getElem (srcs : List Src) (i : Nat)
    (h : i < (stackArgMoves srcs).length) :
    (stackArgMoves srcs)[i] = ⟨.mem (Frame.outgoingMem i),
      srcs[argRegs.length + i]'(by rw [stackArgMoves_length] at h; omega)⟩ := by
  simp [stackArgMoves, List.getElem_zipIdx]

theorem stackArgMoves_dsts (srcs : List Src) :
    (stackArgMoves srcs).map (·.dst) =
      (List.range (srcs.length - argRegs.length)).map (.mem ∘ Frame.outgoingMem) := by
  apply List.ext_getElem (by simp [stackArgMoves_length])
  intro i h h'
  simp [stackArgMoves_getElem]

/-- A move of the stack arguments stores an argument to an outgoing word of the call. -/
theorem mem_stackArgMoves {srcs : List Src} {m : Move} (hm : m ∈ stackArgMoves srcs) :
    ∃ i, i < srcs.length - argRegs.length ∧ m.dst = .mem (Frame.outgoingMem i) ∧ m.src ∈ srcs := by
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hm
  rw [stackArgMoves_getElem]
  exact ⟨i, by rw [stackArgMoves_length] at h; exact h, rfl, List.getElem_mem _⟩

/-- An outgoing word of a call is a word of the frame. -/
theorem outgoingMem_frameWord {fn : Lin.Fn (Loc Reg)} (fits : (Frame.ofFn fn).stackBytes < 2 ^ 31)
    {i : Nat} (lt : i < (Frame.ofFn fn).outArgWords) : FrameWord (Frame.outgoingMem i) := by
  have := (Frame.ofFn fn).dataOffset_le_stackBytes
  have : 8 * (Frame.ofFn fn).outArgWords ≤ (Frame.ofFn fn).dataOffset := by
    simp only [Frame.dataOffset, roundUp16]; omega
  exact ⟨rfl, 8 * i, show 8 * (i : Int) = ((8 * i : Nat) : Int) by omega, by omega, by omega⟩

/-- The spot of a location is not an outgoing word. -/
theorem spot_ne_outgoing {fn : Lin.Fn (Loc Reg)} {loc : Loc Reg} (ok : locOk fn loc = true)
    {i : Nat} (lt : i < (Frame.ofFn fn).outArgWords) :
    (SelCtx.ofFn fn).spot loc ≠ .mem (Frame.outgoingMem i) := by
  cases loc with
  | reg r => simp [SelCtx.spot]
  | stack n =>
    simp only [SelCtx.spot, Frame.spillMem, Frame.outgoingMem]
    intro h
    have : ((SelCtx.ofFn fn).frame.spillOffset n : Int) = 8 * (i : Int) := by
      injection h with h; injection h
    simp only [Frame.spillOffset] at this
    have : (SelCtx.ofFn fn).frame.outArgWords = (Frame.ofFn fn).outArgWords := rfl
    omega

/-- Outgoing word `i` is eight times `i` bytes above `rsp`. -/
theorem outgoingMem_eq (i : Nat) :
    Frame.outgoingMem i = { base := .rsp, disp := ((8 * i : Nat) : Int) } := by
  simp only [Frame.outgoingMem, Mem.mk.injEq, true_and]; omega

/-- The word of an outgoing argument is at `rsp` plus eight times its index. -/
theorem spotValue_outgoing {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    {i : Nat} (fits : rsp.toNat + 8 * i < 2 ^ 64) {value : BitVec 64}
    (holds : state.spotValue (.mem (Frame.outgoingMem i)) = some value) :
    state.loadAt 8 (rsp.toNat + 8 * i) = some (some value) := by
  simp only [MachState.spotValue, MachState.load, outgoingMem_eq,
    MachState.addr_rsp held (8 * i) fits, Option.bind_eq_bind, Option.bind_some] at holds
  cases h : state.loadAt 8 (rsp.toNat + 8 * i) <;> simp_all

/-- The address of an outgoing word. -/
theorem wordAddr_outgoing (rsp : BitVec 64) (i : Nat) (fits : rsp.toNat + 8 * i < 2 ^ 64) :
    wordAddr rsp (Frame.outgoingMem i) = rsp.toNat + 8 * i := by
  rw [outgoingMem_eq, wordAddr_nat, Nat.mod_eq_of_lt fits]

/-- The code before a call has placed the argument words where the C convention puts them,
writing only scratch and argument registers and outgoing words. This is proof-only evidence. -/
structure ArgsPlaced (fn : Lin.Fn (Loc Reg)) (frameAt : FrameAt) (words : List (BitVec 64))
    (mach mid : MachState) : Prop where
  /-- the first six words are in the argument registers -/
  regArgs : ∀ i (h : i < argRegs.length) (h' : i < words.length), mid.regs argRegs[i] = some words[i]
  /-- the other words are in the outgoing words -/
  stackArgs : ∀ i (h : i < words.length), argRegs.length ≤ i →
    mid.loadAt 8 (frameAt.rsp.toNat + 8 * (i - argRegs.length)) = some (some words[i])
  /-- only the scratch and argument registers and the outgoing words are written -/
  writes : Writes (.r11 :: .r10 :: argRegs)
    ((List.range (words.length - argRegs.length)).map fun i => frameAt.rsp.toNat + 8 * i) mach mid

/-- **The arguments of a call are placed.** From a state that agrees with Lin at a call, the
stores of the stack arguments and the parallel move of the register arguments leave every
argument word where the C convention puts it. -/
theorem call_args_run {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {frameAt : FrameAt}
    {lin : Lin.State (Loc Reg) 64} {mach : MachState} (selOk : SelectOk fn instrs)
    (agrees : Agrees (SelCtx.ofFn fn) frameAt lin mach) {sym : String}
    {args : List (Lin.Operand (Loc Reg))} {dsts : List (Loc Reg)}
    (hget : fn.code[lin.pc]? = some (.call sym args dsts)) {argCode : List Instr}
    (hcode : parallelMove .r10 .r11 (regArgMoves (args.map (SelCtx.ofFn fn).src)) = .ok argCode) :
    ∃ mid, execStraight (stackArgCode (args.map (SelCtx.ofFn fn).src) ++ argCode) mach = some mid ∧
      ArgsPlaced fn frameAt (Lin.Operand.evalList lin.vals args) mach mid := by
  let ctx := SelCtx.ofFn fn
  let srcs : List Src := args.map ctx.src
  let uses : List (Loc Reg) := Backend.usesOf (Lin.Instr.call sym args dsts)
  have reads := (liveAt selOk hget).reads
  have usesOk : ∀ l ∈ uses, locOk fn l = true := fun l hl => live_locOk selOk (reads l hl)
  have fits := frame_fits selOk
  have outLe := outArgWords_le hget
  have inFrame := agrees.inFrame
  have noWrap : frameAt.rsp.toNat + (Frame.ofFn fn).stackBytes < 2 ^ 64 := inFrame.noWrap
  have outBelow : 8 * (Frame.ofFn fn).outArgWords ≤ (Frame.ofFn fn).stackBytes := by
    have := (Frame.ofFn fn).dataOffset_le_stackBytes
    simp only [Frame.dataOffset, roundUp16] at this ⊢; omega
  have srcsLen : srcs.length = args.length := by simp [srcs]
  have six : argRegs.length = 6 := rfl
  -- the spots the moves name: Lin's arguments, the outgoing words and the argument registers
  let known : List Spot := uses.map ctx.spot
  let outs : List Spot := (List.range (args.length - argRegs.length)).map (.mem ∘ Frame.outgoingMem)
  have outsEq : (stackArgMoves srcs).map (·.dst) = outs := by rw [stackArgMoves_dsts, srcsLen]
  let spots : List Spot := known ++ (outs ++ argRegs.map Spot.reg ++ [.reg .r10])
  have apart : SpotsApart .r11 frameAt.rsp spots :=
    spotsApart_locs (others := outs ++ argRegs.map Spot.reg ++ [.reg .r10]) fits (.inr rfl) _ usesOk
      (fun r hr => by
        simp [outs] at hr
        rcases hr with hr | rfl
        · exact (by decide : ∀ r ∈ argRegs, r ≠ .rsp ∧ r ≠ .r11) _ hr
        · decide)
      fun m hm => by
        obtain ⟨i, hi, rfl⟩ : ∃ i, i < args.length - argRegs.length ∧ Frame.outgoingMem i = m := by
          simpa [outs] using hm
        exact outgoingMem_frameWord fits (by omega)
  -- the words Lin's arguments hold
  let store : Spot → BitVec 64 := fun s => (mach.spotValue s).getD 0
  have useHolds : ∀ l ∈ uses, mach.spotValue (ctx.spot l) = some (lin.vals l) :=
    fun l hl => agrees.live l (reads l hl)
  have argsHeld := operands_held selOk agrees hget (args := args) fun a ha l hl =>
    List.mem_flatMap.mpr ⟨a, ha, hl⟩
  have srcEval : ∀ a ∈ args, (ctx.src a).eval store = a.eval lin.vals := fun a ha =>
    (argsHeld a ha).1
  have srcKnown : ∀ src ∈ srcs, ∀ s, src = .loc s → s ∈ known := fun src hsrc s e => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsrc
    exact (argsHeld a ha).2 s e
  have knownNotOut : ∀ s ∈ known, s ∉ outs := by
    intro s hs hout
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    simp only [outs, List.mem_map, List.mem_range, Function.comp] at hout
    obtain ⟨i, lt, e⟩ := hout
    exact spot_ne_outgoing (usesOk l hl) (show i < (Frame.ofFn fn).outArgWords by omega) e.symm
  -- the stack arguments
  let place : MoveSpots := { temp := .r10, scratch := .r11, rsp := frameAt.rsp, spots, known }
  obtain ⟨mid1, run1, holds1, writes1⟩ := movesCode_runs place (stackArgMoves srcs) mach store
    { apart := apart
      knownIn := fun s hs => by simp [place, spots, hs]
      dstsIn := fun m hm => by simp [place, spots, ← outsEq, List.mem_map_of_mem hm]
      writable := fun m hm word e => by
        obtain ⟨i, lt, e', -⟩ := mem_stackArgMoves hm
        rw [e', Spot.mem.injEq] at e; subst e
        rw [srcsLen] at lt
        show mach.mem.writable (wordAddr frameAt.rsp (Frame.outgoingMem i)) 8 = true
        rw [wordAddr_outgoing _ _ (by omega)]
        exact (inFrame.word (offset := 8 * i)
          (show 8 * i + 8 ≤ (Frame.ofFn fn).stackBytes by omega)).2
      holds := fun s hs => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
        simp [store, useHolds l hl]
      held := agrees.rsp
      defined := agrees.defined }
    (SpotsKnown.of_all _ _ fun m hm s e => by
      obtain ⟨-, -, -, hsrc⟩ := mem_stackArgMoves hm
      exact srcKnown _ hsrc s e)
  have noReads : ∀ m ∈ stackArgMoves srcs, ∀ m' ∈ stackArgMoves srcs,
      m.src.reads m'.dst = false := by
    intro m hm m' hm'
    obtain ⟨-, -, -, hsrc⟩ := mem_stackArgMoves hm
    cases h : m.src.reads m'.dst
    · rfl
    · exact absurd (outsEq ▸ List.mem_map_of_mem hm')
        (knownNotOut _ (srcKnown _ hsrc _ ((Src.reads_iff _ _).mp h)))
  obtain ⟨stackDone, stackOthers⟩ := execMoves_apart store _ noReads (by
    rw [outsEq, List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj same
    simp [outs, outgoingMem_eq] at same; omega)
  rw [outsEq] at holds1 writes1 stackOthers
  let store' : Spot → BitVec 64 := execMoves store (stackArgMoves srcs)
  -- a source of an argument holds Lin's word after the stack arguments too
  have srcEval' : ∀ a ∈ args, (ctx.src a).eval store' = a.eval lin.vals := by
    intro a ha
    rw [← srcEval a ha]
    cases hsrc : ctx.src a with
    | imm _ => rfl
    | loc s => exact stackOthers s (knownNotOut s (srcKnown _ (List.mem_map_of_mem ha) s hsrc))
  -- the register arguments
  have held1 : mid1.regs .rsp = some frameAt.rsp :=
    (writes1.regs .rsp (by simp [outs, Spot.regs])).trans agrees.rsp
  have regMove : ∀ m ∈ regArgMoves srcs, ∃ k, ∃ h : k < argRegs.length, k < srcs.length ∧
      m.dst = .reg argRegs[k] ∧ m.src ∈ srcs := fun m hm => mem_regMoves hm
  have regDsts : (regArgMoves srcs).map (·.dst) = (argRegs.take srcs.length).map Spot.reg :=
    regMoves_dsts argRegs srcs
  obtain ⟨mid, run2, ⟨dsts2, keep2, writes2⟩⟩ :=
    parallelMove_runs { place with known := known ++ outs } (regArgMoves srcs)
    { tempIn := by simp [place, spots]
      distinct := by rw [regDsts]; exact ((List.take_sublist _ _).map _).nodup (by decide)
      noTemp := fun m hm e => by
        obtain ⟨k, hk, -, e', -⟩ := regMove m hm
        rw [e', Spot.reg.injEq] at e
        have := List.getElem_mem hk
        rw [e] at this; simp [argRegs] at this
      srcsKnown := fun m hm s e => by
        obtain ⟨k, hk, -, -, hsrc⟩ := regMove m hm
        exact List.mem_append_left _ (srcKnown _ hsrc s e) }
    (state := mid1) (store := store')
    { apart := apart
      knownIn := fun s hs => by
        simp only [place, spots, List.mem_append] at hs ⊢; rcases hs with hs | hs <;> simp [hs]
      dstsIn := fun m hm => by
        obtain ⟨k, hk, -, e', -⟩ := regMove m hm
        rw [e']; simp [place, spots, List.getElem_mem]
      writable := fun m hm word e => by
        obtain ⟨k, hk, -, e', -⟩ := regMove m hm; rw [e'] at e; cases e
      holds := holds1
      held := held1
      defined := writes1.defined agrees.defined }
    hcode
  rw [regDsts] at keep2 writes2
  have held : mid.regs .rsp = some frameAt.rsp := (writes2.regs .rsp (by
    simp only [List.mem_cons, List.flatMap_map, List.mem_flatMap]
    rintro (e | e | ⟨r, hr, hrr⟩)
    · cases e
    · cases e
    · simp only [Spot.regs, List.mem_singleton] at hrr; subst hrr
      have := List.mem_of_mem_take hr; simp [argRegs] at this)).trans held1
  refine ⟨mid, by rw [execStraight_append, stackArgCode_eq, run1, Option.bind_some, run2], ?_, ?_, ?_⟩
  · -- the first six words are in the argument registers
    intro i h h'
    simp only [Lin.Operand.evalList, List.length_map] at h'
    have := dsts2 _ (List.getElem_mem (l := regArgMoves srcs) (n := i)
      (by simp [regArgMoves, srcs]; omega))
    simp only [regArgMoves, List.getElem_map, List.getElem_zip, MachState.spotValue] at this
    simp only [Lin.Operand.evalList, List.getElem_map]
    rw [this, show srcs[i] = ctx.src args[i] by simp [srcs], srcEval' _ (List.getElem_mem _)]
  · -- the other words are in the outgoing words
    intro i h above
    simp only [Lin.Operand.evalList, List.length_map] at h
    have done := stackDone _ (List.getElem_mem (l := stackArgMoves srcs) (n := i - argRegs.length)
      (by rw [stackArgMoves_length, srcsLen]; omega))
    rw [stackArgMoves_getElem] at done
    have kept := keep2 (.mem (Frame.outgoingMem (i - argRegs.length)))
      (List.mem_append_right _ (List.mem_map_of_mem (f := Spot.mem ∘ Frame.outgoingMem)
        (List.mem_range.mpr (by omega)))) (fun h => by obtain ⟨_, -, e⟩ := List.mem_map.mp h; cases e) (by simp)
    rw [show store' (.mem (Frame.outgoingMem (i - argRegs.length))) = _ from done] at kept
    simp only [show argRegs.length + (i - argRegs.length) = i by omega] at kept
    rw [show srcs[i] = ctx.src args[i] by simp [srcs], srcEval _ (List.getElem_mem _)] at kept
    simp only [Lin.Operand.evalList, List.getElem_map]
    exact spotValue_outgoing held (by omega) kept
  · -- only the scratch and argument registers and the outgoing words are written
    refine (writes1.trans writes2).mono (fun r hr => ?_) (fun w hw => ?_)
    · simp [outs, place] at hr ⊢
      rcases hr with (⟨_, ⟨_, _, rfl⟩, h⟩ | h) | h <;> simp_all [Spot.regs] <;>
        grind [List.mem_of_mem_take]
    · simp only [outs, List.flatMap_map, Function.comp, Spot.words, List.mem_append,
        List.mem_flatMap, List.mem_singleton, List.mem_range] at hw
      simp only [List.mem_map, List.mem_range, Lin.Operand.evalList, List.length_map]
      obtain ⟨i, lt, rfl⟩ | ⟨_, -, ⟨⟩⟩ := hw
      exact ⟨i, lt, (wordAddr_outgoing _ _ (by omega)).symm⟩

/-! ## The results -/

/-- The moves of a call's result words from `rax` and `rdx` to the destinations' spots. -/
def resultMoves (dsts : List Spot) : List Move :=
  (dsts.zip resultRegs).map fun (dst, r) => { dst, src := .loc (.reg r) }

theorem resultMoves_getElem (dsts : List Spot) (j : Nat) (h : j < (resultMoves dsts).length) :
    (resultMoves dsts)[j] = ⟨dsts[j]'(by simp [resultMoves] at h; omega),
      .loc (.reg (resultRegs[j]'(by simp [resultMoves] at h; omega)))⟩ := by
  simp [resultMoves]

theorem resultMoves_dsts {dsts : List Spot} (few : dsts.length ≤ resultRegs.length) :
    (resultMoves dsts).map (·.dst) = dsts := by
  apply List.ext_getElem (by simp [resultMoves]; omega)
  intro j h h'
  simp only [List.getElem_map, resultMoves_getElem]

/-- A spill slot of a location selection accepts is at `rsp` plus its offset, and may be written. -/
theorem spill_addr {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {state : MachState}
    (inFrame : InFrame (SelCtx.ofFn fn) frameAt state) {n : Nat} (ok : locOk fn (.stack n) = true) :
    wordAddr frameAt.rsp ((Frame.ofFn fn).spillMem n) =
        frameAt.rsp.toNat + (Frame.ofFn fn).spillOffset n ∧
      state.mem.writable (frameAt.rsp.toNat + (Frame.ofFn fn).spillOffset n) 8 = true := by
  simp only [locOk, decide_eq_true_eq] at ok
  have : (Frame.ofFn fn).spillOffset n + 8 ≤ (Frame.ofFn fn).dataOffset ∧
      (Frame.ofFn fn).dataOffset ≤ (Frame.ofFn fn).stackBytes := spill_fits fn ok
  have : frameAt.rsp.toNat + (Frame.ofFn fn).stackBytes < 2 ^ 64 := inFrame.noWrap
  refine ⟨?_, (inFrame.word (offset := (Frame.ofFn fn).spillOffset n)
    (show (Frame.ofFn fn).spillOffset n + 8 ≤ (Frame.ofFn fn).stackBytes by omega)).2⟩
  rw [show (Frame.ofFn fn).spillMem n =
    { base := .rsp, disp := (((Frame.ofFn fn).spillOffset n : Nat) : Int) } from rfl, wordAddr_nat,
    Nat.mod_eq_of_lt (by omega)]

/-- The state after a callee returns is ready for the result moves: it is in the frame, the
destinations are distinct locations selection accepts, and the result words are in `rax` and
`rdx`. This is proof-only evidence. -/
structure ResultsReady (fn : Lin.Fn (Loc Reg)) (frameAt : FrameAt) (final : MachState)
    (dsts : List (Loc Reg)) (results : List (BitVec 64)) : Prop where
  /-- the state is in the frame -/
  inFrame : InFrame (SelCtx.ofFn fn) frameAt final
  /-- the frame is reachable from `rsp` -/
  fits : (Frame.ofFn fn).stackBytes < 2 ^ 31
  /-- every destination is a location selection accepts -/
  ok : ∀ loc ∈ dsts, locOk fn loc = true
  /-- the destinations' spots are distinct -/
  distinct : allDistinct (dsts.map (SelCtx.ofFn fn).spot) = true
  /-- there are as many destinations as result words, at most two -/
  count : dsts.length = results.length ∧ dsts.length ≤ resultRegs.length
  /-- the result words are in `rax` and `rdx` -/
  held : ∀ i (h : i < results.length) (h' : i < resultRegs.length),
    final.regs resultRegs[i] = some results[i]

/-- **The result moves place the result words.** After a callee returns, the parallel move of
the result words leaves each in its destination's spot, writing only the scratch registers and
the destinations. -/
theorem call_results_run {fn : Lin.Fn (Loc Reg)} {frameAt : FrameAt} {final : MachState}
    {dsts : List (Loc Reg)} {outcome : CallOutcome 64}
    (ready : ResultsReady fn frameAt final dsts outcome.results) {code : List Instr}
    (hcode : parallelMove .r10 .r11 (resultMoves (dsts.map (SelCtx.ofFn fn).spot)) = .ok code) :
    ∃ after, execStraight code final = some after ∧
      ResultsMoved fn frameAt dsts outcome final after := by
  let ctx := SelCtx.ofFn fn
  let spots : List Spot := dsts.map ctx.spot ++ [.reg .rax, .reg .rdx, .reg .r10]
  have few := ready.count.2
  have count := ready.count.1
  have dstsEq := resultMoves_dsts (dsts := dsts.map ctx.spot) (by simpa using few)
  have apart : SpotsApart .r11 frameAt.rsp spots :=
    spotsApart_locs ready.fits (.inr rfl) _ ready.ok
      (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> decide) (by simp)
  have moveAt : ∀ m ∈ resultMoves (dsts.map ctx.spot), ∃ j, ∃ h : j < dsts.length,
      m = ⟨ctx.spot dsts[j], .loc (.reg (resultRegs[j]'(by omega)))⟩ := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    have hj' : j < dsts.length := by simp [resultMoves] at hj; omega
    exact ⟨j, hj', by rw [resultMoves_getElem]; simp⟩
  have knownAt : ∀ s ∈ (resultRegs.take dsts.length).map Spot.reg, ∃ j, ∃ h : j < dsts.length,
      s = .reg (resultRegs[j]'(by omega)) := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨j, by simp at hj; omega, by simp⟩
  let place : MoveSpots :=
    { temp := .r10, scratch := .r11, rsp := frameAt.rsp, spots,
      known := (resultRegs.take dsts.length).map Spot.reg }
  obtain ⟨after, run, ⟨dstsHold, -, writes⟩⟩ := parallelMove_runs place
    (resultMoves (dsts.map ctx.spot))
    { tempIn := by simp [place, spots]
      distinct := by rw [dstsEq]; exact allDistinct_nodup ready.distinct
      noTemp := fun m hm e => by
        obtain ⟨j, hj, rfl⟩ := moveAt m hm
        exact ((spot_ok fn _ (ready.ok _ (List.getElem_mem hj)) ready.fits).1 .r10 e).2.2 rfl
      srcsKnown := fun m hm s e => by
        obtain ⟨j, hj, rfl⟩ := moveAt m hm
        simp only [Lin.Operand.loc.injEq] at e; subst e
        exact List.mem_map_of_mem (List.mem_iff_getElem.mpr ⟨j, by simp; omega,
          by simp [List.getElem_take]⟩) }
    (state := final) (store := fun s => (final.spotValue s).getD 0)
    { apart := apart
      knownIn := fun s hs => by
        obtain ⟨j, hj, rfl⟩ := knownAt s hs
        exact List.mem_append_right _ ((by decide : ∀ j (h : j < resultRegs.length),
          Spot.reg resultRegs[j] ∈ [Spot.reg .rax, .reg .rdx, .reg .r10]) j (by omega))
      dstsIn := fun m hm => by
        obtain ⟨j, hj, rfl⟩ := moveAt m hm
        exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hj))
      writable := fun m hm word e => by
        obtain ⟨j, hj, rfl⟩ := moveAt m hm
        have okj := ready.ok _ (List.getElem_mem hj)
        cases hloc : dsts[j] with
        | reg r => rw [hloc] at e; cases e
        | stack n =>
          rw [hloc] at e okj
          simp only [SelCtx.spot, Spot.mem.injEq] at e; subst e
          obtain ⟨addr, writable⟩ := spill_addr ready.inFrame okj
          show final.mem.writable (wordAddr frameAt.rsp ((Frame.ofFn fn).spillMem n)) 8 = true
          rw [addr]; exact writable
      holds := fun s hs => by
        obtain ⟨j, hj, rfl⟩ := knownAt s hs
        simp [MachState.spotValue, ready.held j (by omega) (by omega)]
      held := ready.inFrame.rsp
      defined := ready.inFrame.defined }
    hcode
  refine ⟨after, run, ⟨_, _, writes, fun r hr => ?_, fun w hw => ?_⟩, fun j h h' => ?_⟩
  · rw [dstsEq] at hr
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hr
    rcases hr with rfl | rfl | ⟨_, ⟨l, hl, rfl⟩, hr⟩
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · cases l <;> simp_all [SelCtx.spot, Spot.regs]
  · rw [dstsEq] at hw
    simp only [List.mem_flatMap, List.mem_map] at hw
    obtain ⟨_, ⟨l, hl, rfl⟩, hw⟩ := hw
    cases l with
    | reg r => simp [SelCtx.spot, Spot.words] at hw
    | stack n =>
      simp only [SelCtx.spot, Spot.words, List.mem_singleton] at hw
      exact ⟨n, hl, hw.trans (spill_addr ready.inFrame (ready.ok _ hl)).1⟩
  · have := dstsHold _ (List.mem_iff_getElem.mpr ⟨j, by simp [resultMoves]; omega,
      by rw [resultMoves_getElem]⟩)
    simp only [List.getElem_map] at this
    rw [this]
    simp [Src.eval, MachState.spotValue, ready.held j h' (by omega)]

/-- The code of a parallel move through `r10` and `r11` runs straight and keeps `rsp` when no move
writes `rsp`. -/
theorem parallelMove_plain {moves : List Move} {code : List Instr}
    (ran : parallelMove .r10 .r11 moves = .ok code)
    (noRsp : ∀ m ∈ moves, ∀ r, m.dst = .reg r → r ≠ .rsp) :
    ∀ i ∈ code, i.isStraight = true ∧ i.keepsRsp = true := fun i hi =>
  ⟨by obtain ⟨seq, -, hseq⟩ := parallelMove_seq ran; rw [hseq] at hi; exact movesCode_straight _ _ i hi,
    parallelMove_keepsRsp ran (by decide) (by decide) noRsp i hi⟩

/-! ## The call -/

/-- **The pattern of a call simulates Lin's step.** From a state that agrees with Lin at a
`call`, at the start of its pattern, the machine places the arguments, runs the call and the
callee, and moves the results, reaching the start of the next pattern in a state that agrees
with Lin's state after the call; or the callee ends the process at an `exit`. While the callee
runs, `rsp` stays in its stack, which lies in the call's stack below the frame. -/
theorem call_pattern (image : SelImage) (frameAt : FrameAt) (lin lin' : Lin.State (Loc Reg) 64)
    (mach : MachState) (at_ : CallStepAt image frameAt lin lin' mach) {sym : String}
    {args : List (Lin.Operand (Loc Reg))} {dsts : List (Loc Reg)}
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts)) :
    ∃ steps mach', CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨junk, hstep⟩ := at_.step
  have placed := at_.placed
  have selOk := select_ok placed.selected
  have agrees := at_.agrees
  have fits := frame_fits selOk
  have frameTop : frameAt.rsp.toNat + (Frame.ofFn image.fn).stackBytes = frameAt.top :=
    agrees.frameTop
  have lowLe : frameAt.low ≤ frameAt.rsp.toNat := agrees.stackWritable.1
  have := at_.stack; have := at_.low; have := agrees.aligned
  have := (Frame.ofFn image.fn).stackBytes_aligned
  have outLe := outArgWords_le hget
  have outBelow : 8 * (Frame.ofFn image.fn).outArgWords ≤ (Frame.ofFn image.fn).dataOffset := by
    simp only [Frame.dataOffset, roundUp16]; omega
  have := (Frame.ofFn image.fn).dataOffset_le_stackBytes
  have := symbolStack_le (placement := image.placement) hget
  -- the pattern and Lin's step
  obtain ⟨pat, hpat, -, hat, hnextStart⟩ := pattern_at placed.selected hget
  simp only [selectInstr] at hpat
  obtain ⟨argCode, resultCode, shape⟩ := selectCall_ok hpat
  obtain ⟨outcome, vals, hcall, hvals, rfl⟩ := lin_step_call hget hstep
  let start : Nat := patternStart image.fn lin.pc
  let pre : List Instr := stackArgCode (args.map (SelCtx.ofFn image.fn).src) ++ argCode
  let index : Nat := start + pre.length
  have patEq : pat = pre ++ Instr.call sym :: resultCode := by rw [shape.shape]; simp [pre]
  obtain ⟨preAt, hgetCall, postAt⟩ := pattern_split hat patEq
  -- the arguments, in `stepCode` and so on the machine
  obtain ⟨mid, runArgs, argsPlaced⟩ := call_args_run selOk agrees hget shape.args
  have preKeeps : ∀ i ∈ pre, i.isStraight = true ∧ i.keepsRsp = true := by
    intro i hi
    simp only [pre, List.mem_append, stackArgCode_eq] at hi
    rcases hi with hi | hi
    · exact ⟨movesCode_straight _ _ i hi, movesCode_keepsRsp _ (by decide) _ (fun m hm r e => by
        obtain ⟨_, -, e', -⟩ := mem_stackArgMoves hm; rw [e'] at e; cases e) i hi⟩
    · refine parallelMove_plain shape.args (fun m hm r e => ?_) i hi
      obtain ⟨k, hk, -, e', -⟩ := mem_regMoves hm
      rw [e'] at e; cases e
      exact fun e => by have := List.getElem_mem hk; rw [e] at this; simp [argRegs] at this
  obtain ⟨first, hfirst, withinFirst, -⟩ := piece_runs placed
    ⟨at_.rip, agrees.running, at_.codeIn, agrees.rspIn⟩ ⟨preKeeps, preAt, runArgs⟩
  -- the `call` instruction and its symbol
  obtain ⟨addr, haddr⟩ := call_symbolAddr placed.assembled (placed.placed.choose_spec.1) hgetCall
  have called : sym ∈ callSyms image.fn.code := mem_callSyms hget
  have room8 := placed.callees.stackRoom sym called addr _ _ _ _ haddr hcall
  have needLow : frameAt.low + image.placement.symbolStack sym ≤ frameAt.rsp.toNat := by omega
  -- the state at the `call` agrees with Lin on everything but the locations
  let callState : MachState := { mid with rip := codeAddr image.placement image.asm index }
  let preWords : List Nat := (List.range ((Lin.Operand.evalList lin.vals args).length -
    argRegs.length)).map fun i => frameAt.rsp.toNat + 8 * i
  have preWrites : Writes (.r11 :: .r10 :: argRegs) preWords mach callState :=
    (argsPlaced.writes.trans (Writes.rip mid _)).mono (by simp) (by simp [preWords])
  have preOut : ∀ w ∈ preWords, frameAt.rsp.toNat ≤ w ∧
      w + 8 ≤ frameAt.rsp.toNat + 8 * (Frame.ofFn image.fn).outArgWords := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    simp only [List.mem_range, Lin.Operand.evalList, List.length_map] at hi
    omega
  have agreesMid : Agrees (SelCtx.ofFn image.fn) frameAt { lin with pc := pastCode image.fn }
      callState :=
    agrees.of_writes preWrites (by decide)
      (fun r hr callee => absurd callee
        ((by decide : ∀ r ∈ Reg.r11 :: Reg.r10 :: argRegs, r ∉ calleeSaved) r hr))
      (fun w hw => by
        have := preOut w hw
        exact ⟨this.1, show w + 8 ≤ frameAt.rsp.toNat + (Frame.ofFn image.fn).dataOffset by omega⟩)
      rfl rfl (fun loc h => by simp [liveBefore_pastCode] at h)
  -- the call and the callee
  let call : CallFrom :=
    { state := callState, rsp := frameAt.rsp, next := codeAddr image.placement image.asm (index + 1),
      sym, addr, need := image.placement.symbolStack sym,
      args := Lin.Operand.evalList lin.vals args, linMem := lin.mem,
      hidden := frameAt.hidden (Frame.ofFn image.fn) }
  have ready : CallReady call :=
    { running := agreesMid.running
      held := agreesMid.rsp
      aligned := show frameAt.rsp.toNat % 16 = 0 by omega
      room := room8
      below := show image.placement.symbolStack sym + 8 ≤ frameAt.rsp.toNat by omega
      writable := Memory.writable_sub agreesMid.stackWritable.2
        (show frameAt.low ≤ frameAt.rsp.toNat - image.placement.symbolStack sym by omega)
        (show frameAt.rsp.toNat - image.placement.symbolStack sym +
          image.placement.symbolStack sym ≤ frameAt.low + (frameAt.top - frameAt.low) by omega)
      defined := agreesMid.defined
      regArgs := argsPlaced.regArgs
      stackArgs := argsPlaced.stackArgs
      noWrap := by
        have := agreesMid.noWrap
        show frameAt.rsp.toNat + 8 * ((Lin.Operand.evalList lin.vals args).length -
          argRegs.length) < 2 ^ 64
        simp only [Lin.Operand.evalList, List.length_map]; omega
      savedDefined := agreesMid.savedDefined
      view := agreesMid.mem
      hiddenStack := fun a h => by
        simp only [call, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
        exact hidden_of_calleeStack needLow frameTop (by omega) }
  obtain ⟨steps, final, hrun, withinCall, hcase⟩ := call_runs image placed call ready
    ⟨⟨index, hgetCall, rfl, rfl⟩, called, haddr, rfl,
      CodeIn.of_kept at_.codeIn (MemKept.of_stepN first hfirst)⟩
    (by rw [show call.state.world = lin.world from agreesMid.world]; exact hcall)
  have hcallRun : stepN image.env (first + (1 + steps)) mach = some final := by
    rw [stepN_add, hfirst, Option.bind_some]; exact hrun
  have withinTwo : RspWithin image.env mach (first + (1 + steps)) frameAt.low frameAt.top :=
    withinFirst.append hfirst (withinCall.widen
      (show frameAt.low ≤ frameAt.rsp.toNat - image.placement.symbolStack sym by omega)
      (show frameAt.rsp.toNat ≤ frameAt.top by omega))
  rcases hcase with exit | early
  rotate_left
  · exact ⟨_, final, hcallRun, withinTwo, .inr (early.extend (List.prefix_refl _))⟩
  -- the callee returned: the frame is as before the call, and the results move
  have made : CallMade image.fn frameAt lin call mach final outcome :=
    ⟨agrees, ⟨_, _, preWrites, by decide, preOut⟩, rfl, rfl, exit, ⟨room8, needLow⟩,
      placed.callees.keepsRegions sym called _ _ _ _ hcall⟩
  have agreesBack := agrees_after_callee made
  have dstsOk : ∀ loc ∈ dsts, locOk image.fn loc = true := fun loc h => dst_locOk selOk hget h
  have nodup : dsts.Nodup :=
    List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) (allDistinct_nodup shape.distinct)
  obtain ⟨after, runResults, moved⟩ := call_results_run (outcome := outcome)
    ⟨agreesBack.inFrame, fits, dstsOk, by simpa using shape.distinct,
      ⟨(setVals_getElem hvals nodup).1, by simpa using shape.few⟩, exit.results⟩ shape.results
  have resultKeeps := parallelMove_plain shape.results fun m hm r e => by
    obtain ⟨⟨d, r'⟩, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).1
    exact spot_not_rsp (dstsOk l hl) r e
  exact CallStepDone.of_piece placed ⟨hcallRun, withinTwo⟩
    ⟨exit.rip, agreesBack.running, CodeIn.of_kept at_.codeIn (MemKept.of_stepN _ hcallRun),
      agreesBack.rspIn⟩ ⟨resultKeeps, postAt, runResults⟩
    (by rw [hnextStart, patEq]; simp only [index, start, List.length_append, List.length_cons]; omega)
    (agrees_after_call selOk made hget nodup hvals moved)

end Millipede.X64
