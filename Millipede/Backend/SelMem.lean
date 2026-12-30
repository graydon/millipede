module

public import Millipede.Backend.SelSim

/-!
# Memory and what selected code writes

Lemmas about memory and `Writes` that the proof of selection shares. `Agrees.of_writes` keeps
agreement across code that writes registers and private words of the frame, `Agrees.of_linStore`
across a store Lin makes, and `MemView.loadWord_eq` says a load Lin makes reads the same word on
the machine.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Memory -/

/-- The byte a write of a number leaves at an address: byte `a - addr` of the number inside the
written range, and the old byte outside it. -/
public theorem writeNat_bytes (mem : Memory) (addr count value a : Nat) :
    (mem.writeNat addr count value).bytes a =
      if addr ≤ a ∧ a < addr + count then UInt8.ofNat (value / 256 ^ (a - addr)) else mem.bytes a :=
  Memory.writeNat_bytes mem addr count value a

/-- A write of a number leaves every byte outside its range as it was. -/
public theorem writeNat_bytes_apart (mem : Memory) {addr count : Nat} (value : Nat) {a : Nat}
    (apart : a < addr ∨ addr + count ≤ a) : (mem.writeNat addr count value).bytes a = mem.bytes a :=
  Memory.writeNat_bytes_apart mem value apart

/-- A read depends only on the bytes it reads. -/
public theorem readNat_congr {mem mem' : Memory} {addr count : Nat}
    (same : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    mem'.readNat addr count = mem.readNat addr count :=
  Memory.readNat_congr same

/-- Whether bytes may be read or written depends only on the regions. -/
public theorem access_of_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    (addr count : Nat) :
    mem'.readable addr count = mem.readable addr count ∧
      mem'.writable addr count = mem.writable addr count :=
  Memory.access_of_regions regions addr count

/-- A run of bytes is writable exactly when each byte is. -/
public theorem writable_iff {mem : Memory} {addr count : Nat} :
    mem.writable addr count = true ↔ ∀ i, i < count → mem.writable (addr + i) 1 = true := by
  simp [Memory.writable]

/-- A run of bytes is readable exactly when each byte is. -/
public theorem readable_iff {mem : Memory} {addr count : Nat} :
    mem.readable addr count = true ↔ ∀ i, i < count → mem.readable (addr + i) 1 = true := by
  simp [Memory.readable]

/-- A part of a writable run is writable. -/
public theorem writable_sub {mem : Memory} {addr count at_ size : Nat}
    (writable : mem.writable addr count = true) (low : addr ≤ at_)
    (high : at_ + size ≤ addr + count) : mem.writable at_ size = true :=
  writable_iff.mpr fun i lt => by
    have := writable_iff.mp writable (at_ + i - addr) (by omega)
    rwa [show addr + (at_ + i - addr) = at_ + i by omega] at this

/-- A store succeeds exactly at writable bytes, and writes the word's bytes. -/
public theorem storeWord_some {wordBits : Nat} {mem mem' : Memory} {count addr : Nat}
    {value : BitVec wordBits} :
    storeWord mem count addr value = some mem' ↔
      mem.writable addr count = true ∧ mem' = mem.writeNat addr count value.toNat := by
  unfold storeWord
  split
  · exact ⟨fun e => ⟨‹_›, (Option.some.inj e).symm⟩, fun h => by simp [h.2]⟩
  · exact ⟨fun e => (by cases e), fun h => absurd h.1 ‹_›⟩

/-! ## Reading the machine's words -/

/-- A word load depends only on the regions and on the bytes it reads and their marks. -/
public theorem load8_congr {t : SelTarget} {state state' : t.State} {addr : Nat}
    (regions : (t.mem state').regions = (t.mem state).regions)
    (bytes :
      ∀ i, i < t.wordBytes → (t.mem state').bytes (addr + i) = (t.mem state).bytes (addr + i))
    (marks : ∀ i, i < t.wordBytes → t.undef state' (addr + i) = t.undef state (addr + i)) :
    t.load8 state' addr = t.load8 state addr := by
  have undef : t.anyUndef state' addr t.wordBytes = t.anyUndef state addr t.wordBytes :=
    Bool.eq_iff_iff.mpr
      (by
        simp only [anyUndef, List.any_eq_true, List.mem_range]
        exact exists_congr fun i => and_congr_right fun lt => by rw [marks i lt])
  simp [load8, loadWord, (access_of_regions regions _ _).1, readNat_congr bytes, undef]

/-- The address of a frame word, when it does not wrap. -/
public theorem wordAt_addr {wordBits : Nat} (base : BitVec wordBits) {offset : Nat}
    (fits : base.toNat + offset < 2 ^ wordBits) :
    (base + BitVec.ofNat wordBits offset).toNat = base.toNat + offset := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ wordBits),
    Nat.mod_eq_of_lt fits]

/-- A natural number below `2^wordBits` converts back unchanged from a `wordBits`-bit word. -/
public theorem ofNat_toNat_of_lt {wordBits n : Nat} (lt : n < 2 ^ wordBits) :
    (BitVec.ofNat wordBits n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

/-- Subtracting a small constant from a word and adding it back recovers the value. -/
public theorem sub_ofNat_toNat_add {wordBits : Nat} (sp : BitVec wordBits) {k : Nat}
    (le : k ≤ sp.toNat) : (sp - BitVec.ofNat wordBits k).toNat + k = sp.toNat := by
  have := sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ wordBits),
    Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A machine load reads the word Lin's load reads, when Lin's memory is a view of the machine's. -/
public theorem MemView.loadWord_eq {wordBits count addr : Nat} {linMem machMem : Memory}
    {hidden : Nat → Bool} (view : MemView linMem machMem hidden) {value : BitVec wordBits}
    (load : loadWord wordBits linMem count addr = some value) :
    loadWord wordBits machMem count addr = some value := by
  simp only [loadWord] at load ⊢
  split at load
  · have each := fun i (lt : i < count) => view.readable _ (readable_iff.mp ‹_› i lt)
    have machReadable : machMem.readable addr count = true :=
      readable_iff.mpr fun i lt => (each i lt).1
    rw [← load, readNat_congr (mem := linMem) (fun i lt => view.agree _ (each i lt).2)]
    simp [machReadable]
  · cases load

/-- Evidence that byte address `addr` lies in the half-open range `[start, start + count)`. This
is proof-only evidence. -/
public structure InByteRange (start count addr : Nat) : Prop where
  /-- `addr` is at or above `start` -/
  low : start ≤ addr
  /-- `addr` is below `start + count` -/
  high : addr < start + count

/-- Machine memory and hidden-byte predicate for projecting a `MemView`. This is data. -/
public structure MemViewTarget where
  /-- machine memory of which Lin's memory is a view -/
  machMem : Memory
  /-- predicate marking bytes hidden from Lin -/
  hidden : Nat → Bool

/-- Input parameters for a `SyscallSpec.perform` call. This is data. -/
public structure PerformCtx (width : Nat) where
  /-- target syscall specification -/
  spec : SyscallSpec
  /-- external syscall oracle -/
  oracle : Oracle
  /-- world before the syscall -/
  world : World
  /-- memory before the syscall -/
  mem : Memory
  /-- argument words passed to the syscall -/
  args : List (Word width)

/-- Every byte of a run Lin may write is visible to Lin. -/
public theorem MemView.visibleOfWritable {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {start count addr : Nat}
    (writable : linMem.writable start count = true) (inRange : InByteRange start count addr) :
    hidden addr = false := by
  have hlow := inRange.low
  have hhigh := inRange.high
  have hbyte := writable_iff.mp writable (addr - start) (by omega)
  rw [show start + (addr - start) = addr by omega] at hbyte
  exact (view.readable addr (by simpa using Memory.readable_of_writable hbyte)).2

/-! ## What code writes -/

namespace Writes

variable {t : SelTarget}

/-- Code that runs no instruction writes nothing. -/
public theorem refl (state : t.State) : t.Writes [] [] state state :=
  ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ _ => rfl, rfl, fun h => h⟩

/-- Two runs one after the other write what each writes. -/
public theorem trans {regs regs' : List t.Reg} {words words' : List Nat}
    {first second third : t.State} (one : t.Writes regs words first second)
    (two : t.Writes regs' words' second third) :
    t.Writes (regs ++ regs') (words ++ words') first third :=
  ⟨⟨fun r h => by
      simp only [List.mem_append, not_or] at h
      rw [two.regs r h.2, one.regs r h.1], fun r h => two.defRegs r (one.defRegs r h),
      two.world.trans one.world, two.exitStatus.trans one.exitStatus⟩,
    fun a h => by
    rw [two.bytes a (fun w hw => h w (by simp [hw])), one.bytes a (fun w hw => h w (by simp [hw]))],
    two.regions.trans one.regions, fun h => two.defined (one.defined h)⟩

/-- What code writes may be widened. -/
public theorem mono {regs regs' : List t.Reg} {words words' : List Nat} {state next : t.State}
    (writes : t.Writes regs words state next) (subRegs : ∀ r ∈ regs, r ∈ regs')
    (subWords : ∀ w ∈ words, w ∈ words') : t.Writes regs' words' state next :=
  { writes with
    regs := fun r h => writes.regs r (fun m => h (subRegs r m))
    bytes := fun a h => writes.bytes a (fun w hw => h w (subWords w hw)) }

/-- Code that writes no word leaves memory as it was. -/
public theorem mem_eq {regs : List t.Reg} {state next : t.State}
    (writes : t.Writes regs [] state next) : t.mem next = t.mem state := by
  have bytes : (t.mem next).bytes = (t.mem state).bytes := funext fun a => writes.bytes a (by simp)
  have regions := writes.regions
  cases h1 : t.mem next
  cases h2 : t.mem state
  rw [h1, h2] at bytes regions
  simp only at bytes regions
  congr

/-- A stack slot `offset` addressed from stack pointer `base` whose bytes are defined before a
write and disjoint from every word in `words`. This is a mix: `base` is data, and the remaining
fields are proof-only evidence. -/
public structure SlotApart (words : List Nat) (state next : t.State) (offset : Nat) where
  /-- stack pointer value shared by `state` and `next` -/
  base : BitVec t.wordBits
  /-- stack pointer after the write still holds `base` -/
  spNext : t.regs next t.sp = some base
  /-- stack pointer before the write holds `base` -/
  sp : t.regs state t.sp = some base
  /-- every byte before the write is defined -/
  defined : ∀ a, t.undef state a = false
  /-- every written word is disjoint from the slot's bytes -/
  apart :
    ∀ w ∈ words,
      (base + BitVec.ofNat t.wordBits offset).toNat + t.wordBytes ≤ w ∨
        w + t.wordBytes ≤ (base + BitVec.ofNat t.wordBits offset).toNat

/-- A frame word whose address is apart from every word written reads as it did, when the stack
pointer is kept and every byte is defined. -/
public theorem slot_apart {regs : List t.Reg} {words : List Nat} {state next : t.State}
    (writes : t.Writes regs words state next) {offset : Nat}
    (slot : SlotApart words state next offset) :
    t.spotValue next (.slot offset) = t.spotValue state (.slot offset) := by
  simp only [spotValue, slot.spNext, slot.sp, Option.bind_some, wordAt]
  exact
    load8_congr writes.regions
      (fun i lt =>
        writes.bytes _ fun w hw => by
          have := slot.apart w hw
          omega)
      (fun i _ => by rw [writes.defined slot.defined, slot.defined])

end Writes

/-! ## Words of the frame that Lin does not see -/

/-- The data block lies below the saved area, which lies in the frame. -/
public theorem dataOffset_le {R : Type} (frame : Frame R) :
    frame.dataOffset ≤ frame.bodyBytes ∧ frame.bodyBytes ≤ frame.stackBytes := by
  have := frame.data_below_saved
  simp only [Frame.stackBytes, Frame.rbpOffset]
  omega

namespace FrameAt

variable {t : SelTarget}

/-- A byte in the call's stack outside the data block is in the stack and hidden from Lin. -/
public theorem inStack_hidden {frameAt : t.FrameAt} {frame : Frame t.Reg} {a : Nat}
    (low : frameAt.low ≤ a) (high : a < frameAt.top)
    (outside :
      a < frameAt.sp.toNat + frame.dataOffset ∨
        frameAt.sp.toNat + frame.dataOffset + frame.dataBytes ≤ a) :
    frameAt.inStack a = true ∧ frameAt.hidden frame a = true := by
  have range : frameAt.inStack a = true := by
    simp only [inStack, inRange, Bool.and_eq_true, decide_eq_true_eq]
    omega
  refine ⟨range, ?_⟩
  simp only [hidden, range, ite_true, inData, inRange, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

/-- Evidence that byte `a` lies inside the private frame word at `w` within `frameAt`. This is
proof-only evidence. -/
public structure PrivateByteAt (frameAt : t.FrameAt) (frame : Frame t.Reg) (w a : Nat) : Prop where
  /-- `w` is a private word of `frame` -/
  priv : frameAt.Private frame w
  /-- `a` is at or above `w` -/
  lo : w ≤ a
  /-- `a` is below the end of the word at `w` -/
  hi : a < w + t.wordBytes
  /-- the frame sits immediately below `frameAt.top` -/
  frameTop : frameAt.sp.toNat + frame.stackBytes = frameAt.top
  /-- the frame bottom stays above `frameAt.low` -/
  below : frameAt.low ≤ frameAt.sp.toNat

/-- A byte of a private word is in the call's stack, hidden from Lin and outside the saved area. -/
public theorem private_byte {frameAt : t.FrameAt} {frame : Frame t.Reg} {w a : Nat}
    (h : PrivateByteAt frameAt frame w a) :
    frameAt.inStack a = true ∧
      frameAt.hidden frame a = true ∧ frameAt.savedArea frame a = false := by
  have := dataOffset_le frame
  have priv := h.priv
  have hlo := h.lo
  have hhi := h.hi
  have htop := h.frameTop
  have hbelow := h.below
  unfold Private at priv
  have hs :=
    inStack_hidden (frameAt := frameAt) (frame := frame) (a := a) (by omega) (by omega)
      (.inl (by omega))
  refine ⟨hs.1, hs.2, ?_⟩
  simp only [savedArea, inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- A byte of the saved area is in the call's stack and hidden from Lin. -/
public theorem savedArea_hidden {frameAt : t.FrameAt} {frame : Frame t.Reg} {a : Nat}
    (inSaved : frameAt.savedArea frame a = true)
    (frameTop : frameAt.sp.toNat + frame.stackBytes = frameAt.top)
    (below : frameAt.low ≤ frameAt.sp.toNat) : frameAt.hidden frame a = true := by
  have := dataOffset_le frame
  have := frame.data_below_saved
  simp only [savedArea, inRange, Bool.and_eq_true, decide_eq_true_eq] at inSaved
  exact
    (inStack_hidden (frameAt := frameAt) (frame := frame) (a := a) (by omega) (by omega)
        (.inr (by omega))).2

/-- A byte outside the call's stack that the caller hides is hidden from Lin. -/
public theorem callerHidden_hidden {frameAt : t.FrameAt} {frame : Frame t.Reg} {a : Nat}
    (caller : frameAt.callerHidden a = true) (outside : frameAt.inStack a = false) :
    frameAt.hidden frame a = true := by simp [hidden, outside, caller]

end FrameAt

/-! ## Agreement across writes -/

/-- Registers and private frame words written across a single step, with the proof evidence
needed by `Agrees.of_writes`. This is proof-only evidence. -/
public structure PrivateWritesAt (t : SelTarget) (ctx : SelCtx t.Reg) (frameAt : t.FrameAt)
    (mach next : t.State) (regs : List t.Reg) (words : List Nat) : Prop where
  /-- only `regs` and `words` are written -/
  writes : t.Writes regs words mach next
  /-- any written callee-saved register is saved in the frame or keeps its value -/
  saved :
    ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → r ∈ ctx.frame.savedRegs ∨ t.regs next r = t.regs mach r
  /-- every written word lies in the private area of the frame -/
  priv : ∀ w ∈ words, frameAt.Private ctx.frame w

/-- What code writes that agreement survives: registers whose callee-saved ones are saved or kept,
private words of the frame, and not the stack pointer. This is proof-only evidence. -/
public structure PrivateWrites (t : SelTarget) (ctx : SelCtx t.Reg) (frameAt : t.FrameAt)
    (mach next : t.State) : Prop where
  /-- the registers and words written satisfy `PrivateWritesAt` -/
  writes : ∃ regs words, t.PrivateWritesAt ctx frameAt mach next regs words
  /-- the stack pointer is kept -/
  sp : t.regs next t.sp = t.regs mach t.sp

/-- Context for a single private-write step from `(lin, mach)` to `(lin', next)`. This is data. -/
public structure PrivateStepCtx (t : SelTarget) where
  /-- selection context for the function -/
  ctx : SelCtx t.Reg
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the step -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the step -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the step -/
  mach : t.State
  /-- machine state after the step -/
  next : t.State

/-- Evidence that stepping from `ps.lin` and `ps.mach` to `ps.lin'` and `ps.next` writes only
registers and private frame words while keeping Lin's memory and world and holding every live
location. This is proof-only evidence. -/
public structure PrivateStep (t : SelTarget) (ps : t.PrivateStepCtx) : Prop where
  /-- the machine writes only allowed registers and private frame words -/
  writes : t.PrivateWrites ps.ctx ps.frameAt ps.mach ps.next
  /-- Lin's memory is unchanged -/
  memEq : ps.lin'.mem = ps.lin.mem
  /-- Lin's event log is unchanged -/
  worldEq : ps.lin'.world = ps.lin.world
  /-- every location live before `ps.lin'.pc` holds its new Lin word -/
  live :
    ∀ loc,
      (ps.ctx.live.liveBefore ps.lin'.pc).contains (t.kit.locIndex loc) = true →
        t.spotValue ps.next (ps.ctx.spot loc) = some (ps.lin'.vals loc)

/-- A memory view survives changes that keep regions and all visible bytes. -/
private theorem memView_of_kept {linMem machMem nextMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) (regions : nextMem.regions = machMem.regions)
    (bytesEq : ∀ a, hidden a = false → nextMem.bytes a = machMem.bytes a) :
    MemView linMem nextMem hidden := by
  have access := access_of_regions regions
  exact
    { agree := fun a notHidden => (bytesEq a notHidden).trans (view.agree a notHidden)
      readable := fun a h => by
        rw [(access _ _).1]
        exact view.readable a h
      writable := fun a h => by
        rw [(access _ _).2]
        exact view.writable a h }

/-- **Agreement survives code that writes registers and private words of the frame**, when Lin's
memory and events are kept and every location live after holds its word. -/
public theorem Agrees.of_writes {t : SelTarget} {ps : t.PrivateStepCtx}
    (agrees : t.Agrees ps.ctx ps.frameAt ps.lin ps.mach) (step : t.PrivateStep ps) :
    t.Agrees ps.ctx ps.frameAt ps.lin' ps.next := by
  obtain ⟨regs, words, pw⟩ := step.writes.writes
  have writes := pw.writes
  have sp := step.writes.sp
  -- a byte outside the stack, or in the data block, or in the saved area, is in no word written
  have privByte := fun w hw (a : Nat) (hlo : w ≤ a) (hhi : a < w + t.wordBytes) =>
    FrameAt.private_byte ⟨pw.priv w hw, hlo, hhi, agrees.frameTop, agrees.stackWritable.1⟩
  have kept :
    ∀ a,
      (∀ w ∈ words, ¬(w ≤ a ∧ a < w + t.wordBytes)) →
        (t.mem ps.next).bytes a = (t.mem ps.mach).bytes a := by
    intro a h
    refine writes.bytes a fun w hw => ?_
    have := h w hw
    omega
  have access := access_of_regions writes.regions
  refine
    { agrees with
      live := step.live
      sp := sp.trans agrees.sp
      callerKept := fun a caller outside => by
        rw [kept a fun w hw inWord => by
            rw [(privByte w hw a inWord.1 inWord.2).1] at outside
            cases outside]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [kept a fun w hw inWord => by
            rw [(privByte w hw a inWord.1 inWord.2).2.2] at inSaved
            cases inSaved]
        exact agrees.savedKept a inSaved
      world := writes.world.trans (agrees.world.trans step.worldEq.symm)
      running := writes.exitStatus.trans agrees.running
      stackWritable :=
        ⟨agrees.stackWritable.1, by
          rw [(access _ _).2]
          exact agrees.stackWritable.2⟩
      defined := writes.defined agrees.defined
      regions := writes.regions.trans agrees.regions
      keptDefined := fun r hr => writes.defRegs r (agrees.keptDefined r hr)
      unsavedKept := fun r callee notSaved => by
        rw [← agrees.unsavedKept r callee notSaved]
        exact
          if written : r ∈ regs then (pw.saved r written callee).resolve_left notSaved
          else writes.regs r written
      leaveView := fun a h =>
        agrees.leaveView a
          (by
            rw [← step.memEq]
            exact h)
      mem := by
        rw [step.memEq]
        exact
          memView_of_kept agrees.mem writes.regions fun a notHidden =>
            kept a fun w hw inWord => by
              rw [(privByte w hw a inWord.1 inWord.2).2.1] at notHidden
              cases notHidden }

/-- Evidence that a post-store machine state `next` matches the machine store result `machMem`
without clobbering `sp` or callee-saved registers and holds every live Lin word. This is
proof-only evidence. -/
public structure LinStoreAfter (t : SelTarget) (ctx : SelCtx t.Reg)
    (lin lin' : Lin.State (Loc t.Reg) t.wordBits) (mach next : t.State) (machMem : Memory) :
    Prop where
  /-- the machine memory equals `machMem` -/
  memEq : t.mem next = machMem
  /-- the registers written by the store sequence are not callee-saved -/
  regWrites : ∃ regs, t.RegWrites regs mach next ∧ ∀ r ∈ regs, r ∉ t.kit.conv.calleeSaved
  /-- the stack pointer is unchanged -/
  sp : t.regs next t.sp = t.regs mach t.sp
  /-- no byte is undefined -/
  defined : ∀ a, t.undef next a = false
  /-- Lin's event log is unchanged -/
  worldEq : lin'.world = lin.world
  /-- every location live before `lin'.pc` holds its Lin word -/
  live :
    ∀ loc,
      (ctx.live.liveBefore lin'.pc).contains (t.kit.locIndex loc) = true →
        t.spotValue next (ctx.spot loc) = some (lin'.vals loc)

/-- Outcome of mirroring a Lin store on the machine, where the machine store succeeds with memory
`machMem`, leaves hidden bytes untouched, and preserves `Agrees` for any post-store state
meeting `LinStoreAfter`. This is proof-only evidence. -/
public structure LinStoreResult (t : SelTarget) (ctx : SelCtx t.Reg) (frameAt : t.FrameAt)
    (lin lin' : Lin.State (Loc t.Reg) t.wordBits) (mach : t.State) (count addr : Nat)
    (value : BitVec t.wordBits) (machMem : Memory) : Prop where
  /-- the machine store succeeds with memory `machMem` -/
  machStore : storeWord (t.mem mach) count addr value = some machMem
  /-- every byte hidden from Lin is unchanged -/
  hiddenKept : ∀ a, frameAt.hidden ctx.frame a = true → machMem.bytes a = (t.mem mach).bytes a
  /-- any post-store machine state meeting `LinStoreAfter` agrees with `lin'` -/
  agrees : ∀ next, t.LinStoreAfter ctx lin lin' mach next machMem → t.Agrees ctx frameAt lin' next

/-- A store writable in Lin's view is writable on the machine and leaves hidden bytes unchanged. -/
private theorem store_keeps_hidden {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {count addr value : Nat}
    (linWritable : linMem.writable addr count = true) :
    machMem.writable addr count = true ∧
      ∀ a, hidden a = true → (machMem.writeNat addr count value).bytes a = machMem.bytes a := by
  refine
    ⟨writable_iff.mpr fun i lt => view.writable _ (writable_iff.mp linWritable i lt), fun a h => ?_⟩
  refine writeNat_bytes_apart _ _ ?_
  by_cases lo : a < addr
  · exact .inl lo
  by_cases hi : addr + count ≤ a
  · exact .inr hi
  have vis := MemView.visibleOfWritable view linWritable ⟨Nat.not_lt.mp lo, Nat.lt_of_not_ge hi⟩
  rw [vis] at h
  cases h

/-- Parameters of a Lin memory store from `lin.mem` to `lin'.mem` alongside its selection context
and machine state. This is data. -/
public structure LinStoreInput (t : SelTarget) where
  /-- selection context for the function -/
  ctx : SelCtx t.Reg
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- pre-store Lin state -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- post-store Lin state -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- pre-store machine state -/
  mach : t.State
  /-- byte width of the store -/
  count : Nat
  /-- target byte address -/
  addr : Nat
  /-- word written to memory -/
  value : BitVec t.wordBits

/-- **Agreement survives a store that Lin makes.** The machine may make the same store, and a
state with its memory, the stack pointer and the callee-saved registers kept and no byte
undefined agrees with Lin's state after the store when every live location holds its word. -/
public theorem Agrees.of_linStore {t : SelTarget} {s : t.LinStoreInput}
    (agrees : t.Agrees s.ctx s.frameAt s.lin s.mach)
    (store : storeWord s.lin.mem s.count s.addr s.value = some s.lin'.mem) :
    ∃ machMem,
      t.LinStoreResult s.ctx s.frameAt s.lin s.lin' s.mach s.count s.addr s.value machMem := by
  obtain ⟨linWritable, linMem⟩ := storeWord_some.mp store
  obtain ⟨machWritable, machKept⟩ :=
    store_keeps_hidden agrees.mem (value := s.value.toNat) linWritable
  refine ⟨_, storeWord_some.mpr ⟨machWritable, rfl⟩, machKept, fun next after => ?_⟩
  obtain ⟨regs, writes, notCallee⟩ := after.regWrites
  have hiddenKept :
    ∀ a, s.frameAt.hidden s.ctx.frame a = true → (t.mem next).bytes a = (t.mem s.mach).bytes a := by
    intro a h
    rw [after.memEq]
    exact machKept a h
  have below := agrees.stackWritable.1
  have access :=
    access_of_regions (mem := t.mem s.mach) (mem' := t.mem next)
      (by
        rw [after.memEq]
        rfl)
  exact
    { agrees with
      live := after.live
      sp := after.sp.trans agrees.sp
      defined := after.defined
      regions := by
        rw [after.memEq]
        exact agrees.regions
      mem :=
        { agree := fun a notHidden => by
            rw [linMem, after.memEq, writeNat_bytes, writeNat_bytes]
            split
            · rfl
            · exact agrees.mem.agree a notHidden
          readable := fun a h => by
            rw [linMem] at h
            rw [(access _ _).1]
            exact agrees.mem.readable a h
          writable := fun a h => by
            rw [linMem] at h
            rw [(access _ _).2]
            exact agrees.mem.writable a h }
      callerKept := fun a caller outside => by
        rw [hiddenKept a (FrameAt.callerHidden_hidden caller outside)]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [hiddenKept a (FrameAt.savedArea_hidden inSaved agrees.frameTop below)]
        exact agrees.savedKept a inSaved
      world := writes.world.trans (agrees.world.trans after.worldEq.symm)
      running := writes.exitStatus.trans agrees.running
      stackWritable :=
        ⟨below, by
          rw [(access _ _).2]
          exact agrees.stackWritable.2⟩
      keptDefined := fun r hr => writes.defRegs r (agrees.keptDefined r hr)
      unsavedKept := fun r callee notSaved => by
        rw [writes.regs r fun h => notCallee r h callee]
        exact agrees.unsavedKept r callee notSaved
      leaveView := fun a h =>
        agrees.leaveView a
          (by
            rw [linMem] at h
            exact h) }

end SelTarget

end Millipede.Backend
