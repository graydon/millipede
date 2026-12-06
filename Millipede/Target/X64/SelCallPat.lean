module

public import Millipede.Target.X64.SelCCall
public import Millipede.Target.X64.SelPattern
public import Millipede.Target.X64.SelStep

/-!
# The pattern of a call

`call_pattern` proves that the pattern of a Lin `call` simulates Lin's step on the machine. The
pattern stores the arguments after the sixth to the outgoing words, moves the first six to the
argument registers at once, calls the symbol, and moves the result words from `rax` and `rdx` to
the destinations at once.

`call_args_run` runs the code before the `call`: `movesCode_runs` the stores of the stack
arguments, and `parallelMove_runs` the register moves, which leave every argument word where the
C convention puts it. `call_runs` runs the `call` and the callee, which is reached only through
what `CalleesRealise` says of it. `call_results_run` runs the result moves, and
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

/-- An early exit depends only on the outcome's events. -/
theorem ExitedEarly.ofWorld {outcome outcome' : CallOutcome 64} {final : MachState}
    (exit : ExitedEarly outcome final) (world : outcome.world = outcome'.world) :
    ExitedEarly outcome' final :=
  exit.extend (world ▸ List.prefix_refl _)

/-- A run that keeps `rsp` in bounds keeps it in wider bounds. -/
theorem RspWithin.widen {env : MachEnv} {state : MachState} {steps low high low' high' : Nat}
    (within : RspWithin env state steps low high) (lowLe : low' ≤ low) (highLe : high ≤ high') :
    RspWithin env state steps low' high' := by
  intro k reached hk hreached
  obtain ⟨rsp, held, lo, hi⟩ := within k reached hk hreached
  exact ⟨rsp, held, by omega, by omega⟩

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
    (Frame.ofFn fn).stackBytes + placement.symbolStack sym ≤ stackNeed placement fn := by
  have := le_foldr_max (x := placement.symbolStack sym)
    (l := fn.code.map fun | .call sym _ _ => placement.symbolStack sym | _ => 0)
    (List.mem_map.mpr ⟨_, List.mem_of_getElem? hget, rfl⟩)
  exact Nat.add_le_add_left this _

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
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm assembled)
  let r : AsmReloc :=
    { offset := asm.offsets.getD index 0 + 1, symbol := sym, kind := .pc32, addend := -4 }
  have hrmem : r ∈ asm.relocs := by
    rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap]
    exact ⟨(.call sym, index), List.mem_zipIdx_iff_getElem?.mpr hget, by simp [relocAt, r]⟩
  rw [patchedBytes_eq] at patched
  obtain ⟨current, out, hpatch⟩ := foldlM_some_mem _ asm.relocs asm.bytes bytes patched r hrmem
  simp only [patchStep] at hpatch
  cases haddr : placement.symbolAddr sym with
  | none => simp [r, haddr] at hpatch
  | some addr => exact ⟨addr, rfl⟩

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
  cases h : state.loadAt 8 (rsp.toNat + 8 * i) with
  | none => simp [h] at holds
  | some v => simp only [h, Option.bind_some] at holds; rw [holds]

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
  have ctxFrame : ctx.frame = Frame.ofFn fn := rfl
  have srcsLen : srcs.length = args.length := by simp [srcs]
  -- the spots the moves name
  let known : List Spot := uses.map ctx.spot
  let outs : List Spot := (stackArgMoves srcs).map (·.dst)
  let spots : List Spot := known ++ outs ++ argRegs.map Spot.reg ++ [.reg .r10]
  have memOuts : ∀ s ∈ outs, ∃ i, i < args.length - argRegs.length ∧
      s = .mem (Frame.outgoingMem i) := fun s hs => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hs
    obtain ⟨i, lt, e, -⟩ := mem_stackArgMoves hm
    exact ⟨i, by rw [srcsLen] at lt; exact lt, e⟩
  have apart : SpotsApart .r11 frameAt.rsp spots := by
    refine SpotsApart.frame _ _ ?_ ?_
    · intro r hr
      simp only [spots, known, List.mem_append, List.mem_map, List.mem_singleton] at hr
      rcases hr with ((⟨l, hl, e⟩ | hout) | ⟨r', hr', e⟩) | e
      · have := (spot_ok fn l (usesOk l hl) fits).1 r e; exact ⟨this.1, this.2.1⟩
      · obtain ⟨i, -, e⟩ := memOuts _ hout; cases e
      · cases e; simp [argRegs] at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · cases e; decide
    · intro m hm
      simp only [spots, known, List.mem_append, List.mem_map, List.mem_singleton] at hm
      rcases hm with ((⟨l, hl, e⟩ | hout) | ⟨r', -, e⟩) | e
      · exact (spot_ok fn l (usesOk l hl) fits).2 m e
      · obtain ⟨i, lt, e⟩ := memOuts _ hout; cases e
        exact outgoingMem_frameWord fits (by omega)
      · cases e
      · cases e
  -- the words Lin's arguments hold
  let store : Spot → BitVec 64 := fun s => (mach.spotValue s).getD 0
  have useHolds : ∀ l ∈ uses, mach.spotValue (ctx.spot l) = some (lin.vals l) :=
    fun l hl => agrees.live l (reads l hl)
  have argUse : ∀ a ∈ args, ∀ l, a = .loc l → l ∈ uses := fun a ha l e =>
    List.mem_flatMap.mpr ⟨a, ha, by simp [e, Backend.operandLocs]⟩
  have srcEval : ∀ a ∈ args, (ctx.src a).eval store = a.eval lin.vals := by
    intro a ha
    cases a with
    | loc l => simp [SelCtx.src, Src.eval, store, useHolds l (argUse _ ha l rfl), Lin.Operand.eval]
    | imm value => rfl
  have srcKnown : ∀ src ∈ srcs, ∀ s, src = .loc s → s ∈ known := by
    intro src hsrc s e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsrc
    cases a with
    | loc l =>
      simp only [SelCtx.src, Lin.Operand.loc.injEq] at e; subst e
      exact List.mem_map_of_mem (argUse _ ha l rfl)
    | imm _ => cases e
  have knownNotOut : ∀ s ∈ known, s ∉ outs := by
    intro s hs hout
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    obtain ⟨i, lt, e⟩ := memOuts _ hout
    exact spot_ne_outgoing (usesOk l hl) (show i < (Frame.ofFn fn).outArgWords by omega) e
  -- the stack arguments
  have stackDsts : ∀ m ∈ stackArgMoves srcs, m.dst ∈ spots := fun m hm => by
    simp [spots, outs, List.mem_map_of_mem hm]
  let place : MoveSpots := { temp := .r10, scratch := .r11, rsp := frameAt.rsp, spots, known }
  obtain ⟨mid1, run1, holds1, writes1⟩ := movesCode_runs place (stackArgMoves srcs) mach store
    { apart := apart
      knownIn := fun s hs => by simp [place, spots, hs]
      dstsIn := stackDsts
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
    · have := srcKnown _ hsrc _ ((Src.reads_iff _ _).mp h)
      exact absurd (List.mem_map_of_mem hm') (knownNotOut _ this)
  have outsNodup : outs.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj same
    simp only [outs, List.getElem_map, stackArgMoves_getElem, outgoingMem_eq, Spot.mem.injEq,
      Mem.mk.injEq, true_and] at same
    omega
  obtain ⟨stackDone, stackOthers⟩ := execMoves_apart store _ noReads outsNodup
  let store' : Spot → BitVec 64 := execMoves store (stackArgMoves srcs)
  -- a source of an argument holds Lin's word after the stack arguments too
  have srcEval' : ∀ a ∈ args, (ctx.src a).eval store' = a.eval lin.vals := by
    intro a ha
    rw [← srcEval a ha]
    cases hsrc : ctx.src a with
    | imm _ => rfl
    | loc s =>
      have known' := srcKnown _ (List.mem_map_of_mem ha) s hsrc
      exact stackOthers s (knownNotOut s known')
  -- the register arguments
  have notRsp1 := apart.rsp_not_written (dsts := outs) fun d hd => by simp [spots, hd]
  have held1 : mid1.regs .rsp = some frameAt.rsp := (writes1.regs .rsp notRsp1).trans agrees.rsp
  have regMove : ∀ m ∈ regArgMoves srcs, ∃ k, ∃ h : k < argRegs.length, k < srcs.length ∧
      m.dst = .reg argRegs[k] ∧ m.src ∈ srcs := by
    intro m hm
    obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hp
    simp only [List.getElem_zip, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [List.length_zip] at hk
    exact ⟨k, by omega, by omega, rfl, List.getElem_mem _⟩
  have regDsts : (regArgMoves srcs).map (·.dst) = (argRegs.take srcs.length).map Spot.reg := by
    apply List.ext_getElem (by simp [regArgMoves, Nat.min_comm])
    intro k h h'
    simp [regArgMoves]
  let place2 : MoveSpots := { place with known := known ++ outs }
  obtain ⟨mid, run2, ⟨dsts2, keep2, writes2⟩⟩ := parallelMove_runs place2 (regArgMoves srcs)
    { tempIn := by simp [place2, place, spots]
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
        simp only [place2, place, spots, List.mem_append] at hs ⊢; exact .inl (.inl hs)
      dstsIn := fun m hm => by
        obtain ⟨k, hk, -, e', -⟩ := regMove m hm
        rw [e']; simp [place2, place, spots, List.getElem_mem]
      writable := fun m hm word e => by
        obtain ⟨k, hk, -, e', -⟩ := regMove m hm; rw [e'] at e; cases e
      holds := holds1
      held := held1
      defined := writes1.defined agrees.defined }
    hcode
  have notRsp2 : Reg.rsp ∉ Reg.r11 :: Reg.r10 :: ((regArgMoves srcs).map (·.dst)).flatMap Spot.regs := by
    rw [regDsts]
    simp only [List.mem_cons, List.flatMap_map, List.mem_flatMap]
    rintro (e | e | ⟨r, hr, hrr⟩)
    · cases e
    · cases e
    · simp only [Spot.regs, List.mem_singleton] at hrr; subst hrr
      have := List.mem_of_mem_take hr; simp [argRegs] at this
  have held : mid.regs .rsp = some frameAt.rsp := (writes2.regs .rsp notRsp2).trans held1
  refine ⟨mid, by rw [execStraight_append, stackArgCode_eq, run1, Option.bind_some, run2], ?_, ?_, ?_⟩
  · -- the first six words are in the argument registers
    intro i h h'
    simp only [Lin.Operand.evalList, List.length_map] at h'
    have hm : (regArgMoves srcs)[i]'(by simp [regArgMoves, srcs]; omega) ∈ regArgMoves srcs :=
      List.getElem_mem _
    have := dsts2 _ hm
    simp only [regArgMoves, List.getElem_map, List.getElem_zip, MachState.spotValue] at this
    simp only [Lin.Operand.evalList, List.getElem_map]
    rw [this, show srcs[i] = ctx.src args[i] by simp [srcs], srcEval' _ (List.getElem_mem _)]
  · -- the other words are in the outgoing words
    intro i h six
    simp only [Lin.Operand.evalList, List.length_map] at h
    have lt : i - argRegs.length < (stackArgMoves srcs).length := by
      rw [stackArgMoves_length, srcsLen]; simp only [argRegs, List.length_cons, List.length_nil] at six ⊢; omega
    have hm := List.getElem_mem lt
    have done := stackDone _ hm
    rw [stackArgMoves_getElem] at done
    simp only at done
    have kept := keep2 (.mem (Frame.outgoingMem (i - argRegs.length)))
      (List.mem_append_right _ (by
        simp only [outs, List.mem_map]
        exact ⟨_, hm, by rw [stackArgMoves_getElem]⟩))
      (by
        rw [regDsts]; simp only [List.mem_map, not_exists, not_and]
        intro r _ e; cases e) (by simp)
    rw [show store' (.mem (Frame.outgoingMem (i - argRegs.length))) = _ from done] at kept
    have six' : argRegs.length + (i - argRegs.length) = i := by omega
    simp only [six'] at kept
    rw [show srcs[i] = ctx.src args[i] by simp [srcs], srcEval _ (List.getElem_mem _)] at kept
    simp only [Lin.Operand.evalList, List.getElem_map]
    have six6 : argRegs.length = 6 := rfl
    exact spotValue_outgoing held (by omega) kept
  · -- only the scratch and argument registers and the outgoing words are written
    refine (writes1.trans writes2).mono (fun r hr => ?_) (fun w hw => ?_)
    · simp only [List.mem_append, List.mem_cons, List.mem_flatMap] at hr
      rw [regDsts] at hr
      simp only [List.mem_map] at hr
      rcases hr with (rfl | ⟨s, hs, hr⟩) | rfl | rfl | ⟨_, ⟨r', hr', rfl⟩, hr⟩
      · simp [place]
      · obtain ⟨i, -, rfl⟩ := memOuts s (List.mem_map.mpr hs); simp [Spot.regs] at hr
      · simp [place2, place]
      · simp [place2, place]
      · simp only [Spot.regs, List.mem_singleton] at hr; subst hr
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_take hr'))
    · simp only [List.mem_append, List.mem_flatMap] at hw
      rw [regDsts] at hw
      rcases hw with ⟨s, hs, hw⟩ | ⟨s, hs, hw⟩
      · obtain ⟨i, lt, rfl⟩ := memOuts s hs
        simp only [Spot.words, List.mem_singleton, place] at hw
        rw [wordAddr_outgoing _ _ (by omega)] at hw
        simp only [List.mem_map, List.mem_range, Lin.Operand.evalList, List.length_map]
        exact ⟨i, lt, hw.symm⟩
      · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs
        simp [Spot.words] at hw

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
    {dsts : List (Loc Reg)} {results : List (BitVec 64)} (ready : ResultsReady fn frameAt final dsts results)
    {code : List Instr}
    (hcode : parallelMove .r10 .r11 (resultMoves (dsts.map (SelCtx.ofFn fn).spot)) = .ok code) :
    ∃ after, execStraight code final = some after ∧
      (∀ j (h : j < dsts.length) (h' : j < results.length),
        after.spotValue ((SelCtx.ofFn fn).spot dsts[j]) = some results[j]) ∧
      Writes (.r11 :: .r10 :: dsts.flatMap locRegs)
        (dsts.flatMap ((SelCtx.ofFn fn).locWords frameAt.rsp)) final after := by
  let ctx := SelCtx.ofFn fn
  let spots : List Spot := dsts.map ctx.spot ++ [.reg .rax, .reg .rdx, .reg .r10]
  let known : List Spot := (resultRegs.take dsts.length).map Spot.reg
  have few := ready.count.2
  have noWrap : frameAt.rsp.toNat + (Frame.ofFn fn).stackBytes < 2 ^ 64 := ready.inFrame.noWrap
  have apart : SpotsApart .r11 frameAt.rsp spots := by
    refine SpotsApart.frame _ _ ?_ ?_
    · intro r hr
      simp only [spots, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with ⟨l, hl, e⟩ | e | e | e
      · have := (spot_ok fn l (ready.ok l hl) ready.fits).1 r e; exact ⟨this.1, this.2.1⟩
      all_goals cases e; decide
    · intro m hm
      simp only [spots, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      rcases hm with ⟨l, hl, e⟩ | e | e | e
      · exact (spot_ok fn l (ready.ok l hl) ready.fits).2 m e
      all_goals cases e
  let store : Spot → BitVec 64 := fun s => (final.spotValue s).getD 0
  have moveAt : ∀ m ∈ resultMoves (dsts.map ctx.spot), ∃ j, ∃ h : j < dsts.length,
      m = ⟨ctx.spot dsts[j], .loc (.reg (resultRegs[j]'(by omega)))⟩ := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    have hj' : j < dsts.length := by simp [resultMoves] at hj; omega
    exact ⟨j, hj', by rw [resultMoves_getElem]; simp⟩
  have resultIn : ∀ j (h : j < resultRegs.length), Spot.reg resultRegs[j] ∈ spots := by
    intro j h
    simp only [spots, List.mem_append, List.mem_cons]
    match j, h with
    | 0, _ => simp [resultRegs]
    | 1, _ => simp [resultRegs]
  let place : MoveSpots := { temp := .r10, scratch := .r11, rsp := frameAt.rsp, spots, known }
  obtain ⟨after, run, ⟨dstsHold, -, writes⟩⟩ := parallelMove_runs place
    (resultMoves (dsts.map ctx.spot))
    { tempIn := by simp [place, spots]
      distinct := by
        rw [resultMoves_dsts (by simpa using few)]; exact allDistinct_nodup ready.distinct
      noTemp := fun m hm e => by
        obtain ⟨j, hj, rfl⟩ := moveAt m hm
        have := (spot_ok fn _ (ready.ok _ (List.getElem_mem hj)) ready.fits).1 .r10 e
        exact this.2.2 rfl
      srcsKnown := fun m hm s e => by
        obtain ⟨j, hj, rfl⟩ := moveAt m hm
        simp only [Lin.Operand.loc.injEq] at e; subst e
        exact List.mem_map_of_mem (List.mem_iff_getElem.mpr ⟨j, by simp; omega,
          by simp [List.getElem_take]⟩) }
    (state := final) (store := store)
    { apart := apart
      knownIn := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hr
        simp only [List.getElem_take] at e; subst e
        exact resultIn j (by simp at hj; omega)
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
          simp only [locOk, decide_eq_true_eq] at okj
          have : (Frame.ofFn fn).spillOffset n + 8 ≤ (Frame.ofFn fn).dataOffset ∧
              (Frame.ofFn fn).dataOffset ≤ (Frame.ofFn fn).stackBytes := spill_fits fn okj
          have spill : (Frame.ofFn fn).spillMem n =
              { base := .rsp, disp := (((Frame.ofFn fn).spillOffset n : Nat) : Int) } := rfl
          show final.mem.writable (wordAddr frameAt.rsp ((Frame.ofFn fn).spillMem n)) 8 = true
          rw [spill, wordAddr_nat, Nat.mod_eq_of_lt (by omega)]
          exact (ready.inFrame.word (offset := (Frame.ofFn fn).spillOffset n)
            (show (Frame.ofFn fn).spillOffset n + 8 ≤ (Frame.ofFn fn).stackBytes by omega)).2
      holds := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hr
        simp only [List.getElem_take] at e; subst e
        simp only [List.length_take] at hj
        have count := ready.count.1
        have held := ready.held j (by omega) (by omega)
        simp [store, MachState.spotValue, held]
      held := ready.inFrame.rsp
      defined := ready.inFrame.defined }
    hcode
  refine ⟨after, run, fun j h h' => ?_, writes.mono (fun r hr => ?_) (fun w hw => ?_)⟩
  · have := few
    have := dstsHold _ (List.mem_iff_getElem.mpr ⟨j, by simp [resultMoves]; omega,
      by rw [resultMoves_getElem]⟩)
    simp only [List.getElem_map] at this
    rw [this]
    simp [Src.eval, store, MachState.spotValue, ready.held j h' (by omega)]
  · rw [resultMoves_dsts (by simpa using few)] at hr
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hr ⊢
    rcases hr with rfl | rfl | ⟨_, ⟨l, hl, rfl⟩, hr⟩
    · simp [place]
    · simp [place]
    · right; right; exact ⟨l, hl, by cases l <;> simp_all [SelCtx.spot, Spot.regs, locRegs]⟩
  · rw [resultMoves_dsts (by simpa using few)] at hw
    simp only [List.mem_flatMap, List.mem_map] at hw ⊢
    obtain ⟨_, ⟨l, hl, rfl⟩, hw⟩ := hw
    refine ⟨l, hl, ?_⟩
    cases l with
    | reg r => simp [SelCtx.spot, Spot.words] at hw
    | stack n =>
      have okn := ready.ok _ hl
      simp only [locOk, decide_eq_true_eq] at okn
      have : (Frame.ofFn fn).spillOffset n + 8 ≤ (Frame.ofFn fn).dataOffset ∧
          (Frame.ofFn fn).dataOffset ≤ (Frame.ofFn fn).stackBytes := spill_fits fn okn
      have spill : (Frame.ofFn fn).spillMem n =
          { base := .rsp, disp := (((Frame.ofFn fn).spillOffset n : Nat) : Int) } := rfl
      simp only [SelCtx.spot, Spot.words, List.mem_singleton] at hw
      simp only [SelCtx.locWords, List.mem_singleton, hw]
      show wordAddr frameAt.rsp ((Frame.ofFn fn).spillMem n) = _
      rw [spill, wordAddr_nat, Nat.mod_eq_of_lt (by omega)]
      rfl

/-! ## The call -/

/-- **The pattern of a call simulates Lin's step.** From a state that agrees with Lin at a
`call`, at the start of its pattern, the machine places the arguments, runs the call and the
callee, and moves the results, reaching the start of the next pattern in a state that agrees
with Lin's state after the call; or the callee ends the process at an `exit`.

The arguments run in `stepCode` by `call_args_run`, the call by `call_runs`, which reaches the
callee only through `CalleesRealise`, and the result moves by `call_results_run`. While the
callee runs, `rsp` stays in its stack, which lies in the call's stack below the frame. -/
theorem call_pattern (image : SelImage) (frameAt : FrameAt) (lin lin' : Lin.State (Loc Reg) 64)
    (mach : MachState) (at_ : CallStepAt image frameAt lin lin' mach) {sym : String}
    {args : List (Lin.Operand (Loc Reg))} {dsts : List (Loc Reg)}
    (hget : image.fn.code[lin.pc]? = some (.call sym args dsts)) :
    ∃ steps mach', CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨junk, hstep⟩ := at_.step
  have placed := at_.placed
  have selOk := select_ok placed.selected
  have agrees := at_.agrees
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
  have fits := frame_fits selOk
  have frameTop : frameAt.rsp.toNat + (Frame.ofFn image.fn).stackBytes = frameAt.top :=
    agrees.frameTop
  have lowLe : frameAt.low ≤ frameAt.rsp.toNat := agrees.stackWritable.1
  have stack := at_.stack
  have low8 := at_.low
  have aligned := (Frame.ofFn image.fn).stackBytes_aligned
  have topAligned := agrees.aligned
  have outLe := outArgWords_le hget
  have outBelow : 8 * (Frame.ofFn image.fn).outArgWords ≤ (Frame.ofFn image.fn).dataOffset := by
    simp only [Frame.dataOffset, roundUp16]; omega
  have dataLe := (Frame.ofFn image.fn).dataOffset_le_stackBytes
  have needLe := symbolStack_le (placement := image.placement) hget
  -- the pattern and Lin's step
  obtain ⟨pat, hpat, -, hat, hnextStart⟩ := pattern_at placed.selected hget
  simp only [selectInstr] at hpat
  obtain ⟨argCode, resultCode, shape⟩ := selectCall_ok hpat
  obtain ⟨outcome, vals, hcall, hvals, rfl⟩ := lin_step_call hget hstep
  let srcs : List Src := args.map (SelCtx.ofFn image.fn).src
  let start : Nat := patternStart image.fn lin.pc
  let pre : List Instr := stackArgCode srcs ++ argCode
  let index : Nat := start + pre.length
  have patEq : pat = pre ++ Instr.call sym :: resultCode := by rw [shape.shape]; simp [pre, srcs]
  have patAt : ∀ i (h : i < pat.length), image.instrs[start + i]? = some pat[i] := hat
  -- the arguments, in `stepCode` and so on the machine
  obtain ⟨mid, runArgs, argsPlaced⟩ := call_args_run selOk agrees hget shape.args
  have preKeeps : ∀ i ∈ pre, i.isStraight = true ∧ i.keepsRsp = true := by
    intro i hi
    simp only [pre, List.mem_append, stackArgCode_eq] at hi
    rcases hi with hi | hi
    · exact ⟨movesCode_straight _ _ i hi, movesCode_keepsRsp _ (by decide) _ (fun m hm r e => by
        obtain ⟨_, -, e', -⟩ := mem_stackArgMoves hm; rw [e'] at e; cases e) i hi⟩
    · refine ⟨?_, parallelMove_keepsRsp shape.args (by decide) (by decide) (fun m hm r e => ?_) i hi⟩
      · obtain ⟨seq, -, hseq⟩ := parallelMove_seq shape.args
        rw [hseq] at hi; exact movesCode_straight _ _ i hi
      · obtain ⟨⟨r', src⟩, hp, rfl⟩ := List.mem_map.mp hm
        cases e
        have := (List.of_mem_zip hp).1
        intro e; subst e; simp [argRegs] at this
  have midRsp : mid.regs .rsp = some frameAt.rsp :=
    (argsPlaced.writes.regs .rsp (by decide)).trans agrees.rsp
  have firstSteps : CodeStepsIn image.instrs frameAt.low frameAt.top start mach
      (start + pre.length) mid :=
    codeSteps_keepsRsp image.instrs (fun i hi => (preKeeps i hi).1) (fun i hi => (preKeeps i hi).2)
      (fun i h => by
        rw [patAt i (by rw [patEq]; simp; omega), List.getElem_of_eq patEq,
          List.getElem_append_left h])
      agrees.rspIn runArgs
  obtain ⟨first, hfirst, withinFirst⟩ := firstSteps.machine placed.assembled hpatch hpiece
    at_.codeIn agrees.running ⟨frameAt.rsp, midRsp, lowLe, by omega⟩
  have machAt : { mach with rip := codeAddr image.placement image.asm start } = mach := by
    rw [show codeAddr image.placement image.asm start = mach.rip from at_.rip.symm]
  rw [machAt] at hfirst withinFirst
  -- the `call` instruction and its symbol
  have hgetCall : image.instrs[index]? = some (.call sym) := by
    rw [patAt pre.length (by rw [patEq]; simp), List.getElem_of_eq patEq]; simp
  obtain ⟨addr, haddr⟩ := call_symbolAddr placed.assembled hpatch hgetCall
  have called : sym ∈ callSyms image.fn.code := mem_callSyms hget
  have room8 := placed.callees.stackRoom sym called addr _ _ _ _ haddr hcall
  have keepsRegions := placed.callees.keepsRegions sym called _ _ _ _ hcall
  have needLow : frameAt.low + image.placement.symbolStack sym ≤ frameAt.rsp.toNat := by omega
  -- the state at the `call` agrees with Lin on everything but the locations
  let callState : MachState := { mid with rip := codeAddr image.placement image.asm index }
  let preWords : List Nat := (List.range ((Lin.Operand.evalList lin.vals args).length -
    argRegs.length)).map fun i => frameAt.rsp.toNat + 8 * i
  have preWrites : Writes (.r11 :: .r10 :: argRegs) preWords mach callState :=
    (argsPlaced.writes.trans (Writes.rip mid _)).mono (by simp) (by simp [preWords])
  have preSaved : ∀ r ∈ Reg.r11 :: Reg.r10 :: argRegs, r ∈ X64.regConv.callerSaved := by
    decide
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
      rfl rfl
      (fun loc h => by simp [liveBefore_pastCode] at h)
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
        have h' : inRange (frameAt.rsp.toNat - image.placement.symbolStack sym)
          (image.placement.symbolStack sym) a = true := h
        simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h'
        exact hidden_of_calleeStack needLow frameTop (by omega) }
  have site : CallSite image call :=
    { instr := ⟨index, hgetCall, rfl, rfl⟩
      called := called
      addr := haddr
      need := rfl
      codeIn := CodeIn.of_kept at_.codeIn (MemKept.of_stepN first hfirst) }
  have meaning : image.calls call.sym call.state.world call.args call.linMem = some outcome := by
    rw [show call.state.world = lin.world from agreesMid.world]; exact hcall
  obtain ⟨steps, final, hrun, withinCall, hcase⟩ := call_runs image placed call ready site meaning
  have hcallRun : stepN image.env (first + (1 + steps)) mach = some final := by
    rw [stepN_add, hfirst, Option.bind_some]; exact hrun
  have withinTwo : RspWithin image.env mach (first + (1 + steps)) frameAt.low frameAt.top :=
    withinFirst.append hfirst (withinCall.widen
      (show frameAt.low ≤ frameAt.rsp.toNat - image.placement.symbolStack sym by omega)
      (show frameAt.rsp.toNat ≤ frameAt.top by omega))
  rcases hcase with exit | early
  rotate_left
  · exact ⟨_, final, hcallRun, withinTwo, .inr (early.ofWorld rfl)⟩
  -- the callee returned: the frame is as before the call
  have made : CallMade image.fn frameAt lin call mach final outcome :=
    ⟨agrees, ⟨_, _, preWrites, preSaved, preOut⟩, rfl, rfl, exit, ⟨room8, needLow⟩, keepsRegions⟩
  have agreesBack := agrees_after_callee made
  have dstsOk : ∀ loc ∈ dsts, locOk image.fn loc = true := fun loc h => dst_locOk selOk hget h
  obtain ⟨len, -, -⟩ := setVals_spec hvals
  have resultsReady : ResultsReady image.fn frameAt final dsts outcome.results :=
    { inFrame := agreesBack.inFrame
      fits := fits
      ok := dstsOk
      distinct := by simpa using shape.distinct
      count := ⟨len, by simpa using shape.few⟩
      held := fun i h h' => exit.results i h h' }
  obtain ⟨after, runResults, dstHold, post⟩ := call_results_run resultsReady shape.results
  -- the result moves in `stepCode`, then on the machine
  have resultKeeps : ∀ i ∈ resultCode, i.isStraight = true ∧ i.keepsRsp = true := by
    intro i hi
    refine ⟨?_, parallelMove_keepsRsp shape.results (by decide) (by decide)
      (fun m hm r e => ?_) i hi⟩
    · obtain ⟨seq, -, hseq⟩ := parallelMove_seq shape.results
      rw [hseq] at hi; exact movesCode_straight _ _ i hi
    · obtain ⟨⟨d, r'⟩, hp, rfl⟩ := List.mem_map.mp hm
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      exact spot_not_rsp (dstsOk l hl) r e
  have finalRsp : final.regs .rsp = some frameAt.rsp := agreesBack.rsp
  have afterRsp : after.regs .rsp = some frameAt.rsp := by
    rw [execStraight_rsp (fun i hi => (resultKeeps i hi).2) runResults, finalRsp]
  have thirdSteps : CodeStepsIn image.instrs frameAt.low frameAt.top (index + 1) final
      (index + 1 + resultCode.length) after :=
    codeSteps_keepsRsp image.instrs (fun i hi => (resultKeeps i hi).1)
      (fun i hi => (resultKeeps i hi).2)
      (fun i h => by
        have := patAt (pre.length + 1 + i) (by rw [patEq]; simp; omega)
        rw [show start + (pre.length + 1 + i) = index + 1 + i by simp only [index]; omega,
          List.getElem_of_eq patEq] at this
        rw [this]
        simp [List.getElem_append_right, Nat.add_assoc, Nat.add_comm 1 i])
      agreesBack.rspIn runResults
  obtain ⟨third, hthird, withinThird⟩ := thirdSteps.machine placed.assembled hpatch hpiece
    (CodeIn.of_kept at_.codeIn (MemKept.of_stepN _ hcallRun)) agreesBack.running
    ⟨frameAt.rsp, afterRsp, lowLe, by omega⟩
  have finalAt : { final with rip := codeAddr image.placement image.asm (index + 1) } = final := by
    rw [show codeAddr image.placement image.asm (index + 1) = final.rip from exit.rip.symm]
  rw [finalAt] at hthird withinThird
  -- the state after the result moves agrees with Lin's after the call
  have agreesAfter := agrees_after_call selOk made hget
    (List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) (allDistinct_nodup shape.distinct))
    hvals ⟨⟨_, _, post, fun r hr => by
      simp only [List.mem_cons, List.mem_flatMap] at hr
      rcases hr with rfl | rfl | ⟨l, hl, hr⟩
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · cases l with
        | reg r' => simp only [locRegs, List.mem_singleton] at hr; subst hr; exact .inr (.inr hl)
        | stack _ => simp [locRegs] at hr,
      fun w hw => by
        obtain ⟨l, hl, hw⟩ := List.mem_flatMap.mp hw
        cases l with
        | reg _ => simp [SelCtx.locWords] at hw
        | stack n =>
          simp only [SelCtx.locWords, List.mem_singleton] at hw
          exact ⟨n, hl, hw⟩⟩, dstHold⟩
  refine ⟨first + (1 + steps) + third,
    { after with rip := codeAddr image.placement image.asm (index + 1 + resultCode.length) },
    by rw [stepN_add, hcallRun, Option.bind_some]; exact hthird,
    withinTwo.append hcallRun withinThird, .inl ⟨?_, agreesAfter.withRip _⟩⟩
  -- the next pattern starts right after the result moves
  show codeAddr image.placement image.asm (index + 1 + resultCode.length) =
    codeAddr image.placement image.asm (patternStart image.fn (lin.pc + 1))
  rw [hnextStart, patEq]
  simp only [index, start, List.length_append, List.length_cons]
  congr 1
  omega

end Millipede.X64
