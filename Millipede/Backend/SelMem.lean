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
      if addr ≤ a ∧ a < addr + count then UInt8.ofNat (value / 256 ^ (a - addr))
      else mem.bytes a := by
  simp only [Memory.writeNat, Memory.writeBytes,
    show (Memory.natBytes value count).length = count by simp [Memory.natBytes]]
  split
  · simp [Memory.natBytes, List.getD_eq_getElem?_getD, show a - addr < count by omega]
  · rfl

/-- A write of a number leaves every byte outside its range as it was. -/
public theorem writeNat_bytes_apart (mem : Memory) {addr count : Nat} (value : Nat) {a : Nat}
    (apart : a < addr ∨ addr + count ≤ a) : (mem.writeNat addr count value).bytes a = mem.bytes a :=
  (writeNat_bytes mem addr count value a).trans (ite_eq_right_iff.mpr (by omega))

/-- Reading `count + 1` bytes reads the byte at `addr` as the low byte and the rest after it. -/
public theorem readNat_succ (mem : Memory) (addr count : Nat) :
    mem.readNat addr (count + 1) = mem.readNat (addr + 1) count * 256 + (mem.bytes addr).toNat := by
  simp only [Memory.readNat, List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero]
  congr 2
  simp only [Nat.succ_eq_add_one, Nat.add_comm _ 1, Nat.add_assoc, Nat.add_left_comm addr 1]

/-- A read depends only on the bytes it reads. -/
public theorem readNat_congr {mem mem' : Memory} {addr count : Nat}
    (same : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    mem'.readNat addr count = mem.readNat addr count := by
  induction count generalizing addr with
  | zero => rfl
  | succ _ ih =>
    rw [readNat_succ, readNat_succ,
      ih
        (fun i lt => by
          have := same (i + 1) (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 i]),
      show mem'.bytes addr = mem.bytes addr from same 0 (by omega)]

/-- Whether bytes may be read or written depends only on the regions. -/
public theorem access_of_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    (addr count : Nat) :
    mem'.readable addr count = mem.readable addr count ∧
      mem'.writable addr count = mem.writable addr count := by
  simp [Memory.readable, Memory.writable, regions]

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
public theorem sub_ofNat_toNat_add {wordBits : Nat} (sp : BitVec wordBits) {k : Nat} (le : k ≤ sp.toNat) :
    (sp - BitVec.ofNat wordBits k).toNat + k = sp.toNat := by
  have := sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ wordBits),
    Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A machine load reads the word Lin's load reads, when Lin's memory is a view of the machine's. -/
public theorem MemView.loadWord_eq {wordBits : Nat} {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {count addr : Nat} {value : BitVec wordBits}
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

/-- Every byte of a run Lin may write is visible to Lin. -/
public theorem MemView.visibleOfWritable {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {addr count : Nat}
    (writable : linMem.writable addr count = true) {a : Nat} (low : addr ≤ a)
    (high : a < addr + count) : hidden a = false := by
  have := writable_iff.mp writable (a - addr) (by omega)
  rw [show addr + (a - addr) = a by omega] at this
  exact (view.readable a (by simpa using Memory.readable_of_writable this)).2

/-! ## What code writes -/

namespace Writes

variable {t : SelTarget}

/-- Code that runs no instruction writes nothing. -/
public theorem refl (state : t.State) : t.Writes [] [] state state :=
  ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ _ => rfl, rfl, fun h => h⟩

/-- Two runs one after the other write what each writes. -/
public theorem trans {regs regs' : List t.Reg} {words words' : List Nat} {first second third : t.State}
    (one : t.Writes regs words first second) (two : t.Writes regs' words' second third) :
    t.Writes (regs ++ regs') (words ++ words') first third :=
  ⟨⟨fun r h => by
      simp only [List.mem_append, not_or] at h; rw [two.regs r h.2, one.regs r h.1], fun r h =>
      two.defRegs r (one.defRegs r h), two.world.trans one.world,
      two.exitStatus.trans one.exitStatus⟩,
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
public theorem mem_eq {regs : List t.Reg} {state next : t.State} (writes : t.Writes regs [] state next) :
    t.mem next = t.mem state := by
  have bytes : (t.mem next).bytes = (t.mem state).bytes := funext fun a => writes.bytes a (by simp)
  have regions := writes.regions
  cases h1 : t.mem next; cases h2 : t.mem state
  rw [h1, h2] at bytes regions
  simp only at bytes regions
  congr

/-- A frame word whose address is apart from every word written reads as it did, when the stack
pointer is kept and every byte is defined. -/
public theorem slot_apart {regs : List t.Reg} {words : List Nat} {state next : t.State}
    (writes : t.Writes regs words state next) {base : BitVec t.wordBits}
    (spNext : t.regs next t.sp = some base) (sp : t.regs state t.sp = some base)
    (defined : ∀ a, t.undef state a = false) {offset : Nat}
    (apart :
      ∀ w ∈ words,
        (base + BitVec.ofNat t.wordBits offset).toNat + t.wordBytes ≤ w ∨
          w + t.wordBytes ≤ (base + BitVec.ofNat t.wordBits offset).toNat) :
    t.spotValue next (.slot offset) = t.spotValue state (.slot offset) := by
  simp only [spotValue, spNext, sp, Option.bind_some, wordAt]
  exact
    load8_congr writes.regions
      (fun i lt =>
        writes.bytes _ fun w hw => by
          have := apart w hw; omega)
      (fun i _ => by rw [writes.defined defined, defined])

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
public theorem inStack_hidden {frameAt : t.FrameAt} {frame : Frame t.Reg} {a : Nat} (low : frameAt.low ≤ a)
    (high : a < frameAt.top)
    (outside :
      a < frameAt.sp.toNat + frame.dataOffset ∨
        frameAt.sp.toNat + frame.dataOffset + frame.dataBytes ≤ a) :
    frameAt.inStack a = true ∧ frameAt.hidden frame a = true := by
  have range : frameAt.inStack a = true := by
    simp only [inStack, inRange, Bool.and_eq_true, decide_eq_true_eq]; omega
  refine ⟨range, ?_⟩
  simp only [hidden, range, ite_true, inData, inRange, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

/-- A byte of a private word is in the call's stack, hidden from Lin and outside the saved area. -/
public theorem private_byte {frameAt : t.FrameAt} {frame : Frame t.Reg} {w a : Nat}
    (priv : frameAt.Private frame w) (low : w ≤ a) (high : a < w + t.wordBytes)
    (frameTop : frameAt.sp.toNat + frame.stackBytes = frameAt.top)
    (below : frameAt.low ≤ frameAt.sp.toNat) :
    frameAt.inStack a = true ∧
      frameAt.hidden frame a = true ∧ frameAt.savedArea frame a = false := by
  have := dataOffset_le frame
  unfold Private at priv
  have h :=
    inStack_hidden (frameAt := frameAt) (frame := frame) (a := a) (by omega) (by omega)
      (.inl (by omega))
  exact
    ⟨h.1, h.2, by
      simp [savedArea, inRange]; omega⟩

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

/-- What code writes that agreement survives: registers whose callee-saved ones are saved or kept,
private words of the frame, and not the stack pointer. This is proof-only evidence. -/
public structure PrivateWrites (t : SelTarget) (ctx : SelCtx t.Reg) (frameAt : t.FrameAt)
    (mach next : t.State) : Prop where
  /-- the registers and words written -/
  writes :
    ∃ regs words,
      t.Writes regs words mach next ∧
        (∀ r ∈ regs,
          r ∈ t.kit.conv.calleeSaved → r ∈ ctx.frame.savedRegs ∨ t.regs next r = t.regs mach r) ∧
        ∀ w ∈ words, frameAt.Private ctx.frame w
  /-- the stack pointer is kept -/
  sp : t.regs next t.sp = t.regs mach t.sp

/-- **Agreement survives code that writes registers and private words of the frame**, when Lin's
memory and events are kept and every location live after holds its word. -/
public theorem Agrees.of_writes {t : SelTarget} {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin lin' : Lin.State (Loc t.Reg) t.wordBits} {mach next : t.State}
    (agrees : t.Agrees ctx frameAt lin mach) (pw : t.PrivateWrites ctx frameAt mach next)
    (same : lin'.mem = lin.mem ∧ lin'.world = lin.world)
    (live :
      ∀ loc,
        (ctx.live.liveBefore lin'.pc).contains (t.kit.locIndex loc) = true →
          t.spotValue next (ctx.spot loc) = some (lin'.vals loc)) :
    t.Agrees ctx frameAt lin' next := by
  obtain ⟨⟨regs, words, writes, saved, priv⟩, sp⟩ := pw
  -- a byte outside the stack, or in the data block, or in the saved area, is in no word written
  have privByte := fun w hw a (low : w ≤ a) (high : a < w + t.wordBytes) =>
    FrameAt.private_byte (priv w hw) low high agrees.frameTop agrees.stackWritable.1
  have kept :
    ∀ a,
      (∀ w ∈ words, ¬(w ≤ a ∧ a < w + t.wordBytes)) → (t.mem next).bytes a = (t.mem mach).bytes a :=
    fun a h =>
    writes.bytes a fun w hw => by
      have := h w hw; omega
  have access := access_of_regions writes.regions
  refine
    { agrees with
      live := live, sp := sp.trans agrees.sp
      callerKept := fun a caller outside => by
        rw [kept a fun w hw ⟨lo, hi⟩ => by
            rw [(privByte w hw a lo hi).1] at outside; cases outside]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [kept a fun w hw ⟨lo, hi⟩ => by
            rw [(privByte w hw a lo hi).2.2] at inSaved; cases inSaved]
        exact agrees.savedKept a inSaved
      world := writes.world.trans (agrees.world.trans same.2.symm)
      running := writes.exitStatus.trans agrees.running
      stackWritable :=
        ⟨agrees.stackWritable.1, by
          rw [(access _ _).2]; exact agrees.stackWritable.2⟩
      defined := writes.defined agrees.defined, regions := writes.regions.trans agrees.regions
      keptDefined := fun r hr => writes.defRegs r (agrees.keptDefined r hr)
      unsavedKept := fun r callee notSaved => by
        rw [← agrees.unsavedKept r callee notSaved]
        exact
          if written : r ∈ regs then (saved r written callee).resolve_left notSaved
          else writes.regs r written
      leaveView := fun a h =>
        agrees.leaveView a
          (by
            rw [← same.1]; exact h)
      mem :=
        same.1 ▸
          { agree := fun a notHidden => by
              rw [kept a fun w hw ⟨lo, hi⟩ => by
                  rw [(privByte w hw a lo hi).2.1] at notHidden; cases notHidden]
              exact agrees.mem.agree a notHidden
            readable := fun a h => by
              rw [(access _ _).1]; exact agrees.mem.readable a h
            writable := fun a h => by
              rw [(access _ _).2]; exact agrees.mem.writable a h } }

/-- **Agreement survives a store that Lin makes.** The machine may make the same store, and a
state with its memory, the stack pointer and the callee-saved registers kept and no byte
undefined agrees with Lin's state after the store when every live location holds its word. -/
public theorem Agrees.of_linStore {t : SelTarget} {ctx : SelCtx t.Reg} {frameAt : t.FrameAt}
    {lin lin' : Lin.State (Loc t.Reg) t.wordBits} {mach : t.State} {count addr : Nat}
    {value : BitVec t.wordBits} (agrees : t.Agrees ctx frameAt lin mach)
    (store : storeWord lin.mem count addr value = some lin'.mem) :
    ∃ machMem,
      storeWord (t.mem mach) count addr value = some machMem ∧
        (∀ a, frameAt.hidden ctx.frame a = true → machMem.bytes a = (t.mem mach).bytes a) ∧
        ∀ next regs,
          t.mem next = machMem →
            t.RegWrites regs mach next →
            t.regs next t.sp = t.regs mach t.sp →
            (∀ r ∈ regs, r ∉ t.kit.conv.calleeSaved) →
            (∀ a, t.undef next a = false) →
            lin'.world = lin.world →
            (∀ loc,
              (ctx.live.liveBefore lin'.pc).contains (t.kit.locIndex loc) = true →
                t.spotValue next (ctx.spot loc) = some (lin'.vals loc)) →
            t.Agrees ctx frameAt lin' next := by
  -- Lin writes only bytes it sees, so the machine may write them and no hidden byte changes
  obtain ⟨linWritable, linMem⟩ := storeWord_some.mp store
  have visible := fun a => MemView.visibleOfWritable agrees.mem linWritable (a := a)
  have machWritable : (t.mem mach).writable addr count = true :=
    writable_iff.mpr fun i lt => agrees.mem.writable _ (writable_iff.mp linWritable i lt)
  have machKept :
    ∀ a,
      frameAt.hidden ctx.frame a = true →
        ((t.mem mach).writeNat addr count value.toNat).bytes a = (t.mem mach).bytes a :=
    fun a h =>
    writeNat_bytes_apart _ _
      (by
        by_cases lo : a < addr; · exact .inl lo
        by_cases hi : addr + count ≤ a; · exact .inr hi
        have := visible a (Nat.not_lt.mp lo) (Nat.lt_of_not_ge hi)
        rw [this] at h; cases h)
  refine
    ⟨_, storeWord_some.mpr ⟨machWritable, rfl⟩, machKept,
      fun next regs mem writes sp notCallee defined world live => ?_⟩
  have hiddenKept :
    ∀ a, frameAt.hidden ctx.frame a = true → (t.mem next).bytes a = (t.mem mach).bytes a :=
    fun a h => by
    rw [mem]; exact machKept a h
  have below := agrees.stackWritable.1
  have access :=
    access_of_regions (mem := t.mem mach) (mem' := t.mem next)
      (by
        rw [mem]; rfl)
  exact
    { agrees with
      live := live, sp := sp.trans agrees.sp, defined := defined,
      regions := by
        rw [mem]; exact agrees.regions
      mem :=
        { agree := fun a notHidden => by
            rw [linMem, mem, writeNat_bytes, writeNat_bytes]; split; rfl;
            exact agrees.mem.agree a notHidden
          readable := fun a h => by
            rw [linMem] at h; rw [(access _ _).1]; exact agrees.mem.readable a h
          writable := fun a h => by
            rw [linMem] at h; rw [(access _ _).2]; exact agrees.mem.writable a h }
      callerKept := fun a caller outside => by
        rw [hiddenKept a (FrameAt.callerHidden_hidden caller outside)];
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [hiddenKept a (FrameAt.savedArea_hidden inSaved agrees.frameTop below)];
        exact agrees.savedKept a inSaved
      world := writes.world.trans (agrees.world.trans world.symm)
      running := writes.exitStatus.trans agrees.running
      stackWritable :=
        ⟨below, by
          rw [(access _ _).2]; exact agrees.stackWritable.2⟩
      keptDefined := fun r hr => writes.defRegs r (agrees.keptDefined r hr)
      unsavedKept := fun r callee notSaved => by
        rw [writes.regs r fun h => notCallee r h callee]; exact agrees.unsavedKept r callee notSaved
      leaveView := fun a h =>
        agrees.leaveView a
          (by
            rw [linMem] at h; exact h) }

end SelTarget

end Millipede.Backend
