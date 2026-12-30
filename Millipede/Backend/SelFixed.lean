module

public import Millipede.Backend.SelCall
public import Millipede.Backend.LinuxSyscall

/-!
# What the fixed-width targets share in their proofs of selection

AArch64 and RISC-V prove their `SelTarget.Patterns` alike, and this file holds what they share.
`SelTarget.Runs` is straight code with what it writes. `loadWord_writeNat` reads a stored word
back, `SelTarget.loadWord_kept` reads a word that code does not write, and `SelTarget.RunsIn.det`
says a run without jumps is determined by its start.

`SelTarget.SetupFacts.runs` proves the setup of a system call, a parallel move of the arguments to
their registers and then the number to its own, from the facts of `SetupFacts`.
`SelTarget.FrameCode.Facts.enter_runs` and `leave_runs` prove the head of the prologue and the
epilogue but its return from what a target's `FrameCode` does, the frame record saved by `saves`
and restored by `restores` as the registers are.
-/

namespace Millipede.Backend

/-- Bytes that hold the little-endian bytes of a number read back as the number truncated to
them. -/
public theorem readNat_of_bytes (mem : Memory) (addr count value : Nat)
    (holds : ∀ i, i < count → mem.bytes (addr + i) = UInt8.ofNat (value / 256 ^ i)) :
    mem.readNat addr count = value % 256 ^ count :=
  Memory.readNat_of_bytes mem addr count value holds

/-- A word written to memory that may be written reads back. -/
public theorem loadWord_writeNat {mem : Memory} {addr : Nat} (writable : mem.writable addr 8 = true)
    (value : BitVec 64) : loadWord 64 (mem.writeNat addr 8 value.toNat) 8 addr = some value := by
  rw [Memory.loadWord_writeNat writable]
  simp [Nat.mod_eq_of_lt value.isLt]

/-- A word read depends only on the regions and its bytes. -/
private theorem loadWord_congr_w {wordBits count : Nat} {mem mem' : Memory} {addr : Nat}
    (regions : mem'.regions = mem.regions)
    (bytes : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    loadWord wordBits mem' count addr = loadWord wordBits mem count addr := by
  simp [loadWord, (SelTarget.access_of_regions regions _ _).1, SelTarget.readNat_congr bytes]

/-- A `mapM` that succeeds gives each element's image. -/
private theorem mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β},
      xs.mapM f = some ys →
        xs.length = ys.length ∧ ∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = some ys[i]
  | [], _, h => by
    cases h
    exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, hx, h'⟩ := h
    obtain ⟨ys', hxs, rfl⟩ := h'
    have ih := mapM_getElem hxs
    refine ⟨by simp [ih.1], fun i hi hi' => ?_⟩
    cases i with
    | zero => simpa using hx
    | succ i => simpa using ih.2 i (by simpa using hi) (by simpa using hi')

namespace SelTarget

open Millipede.Lin (Loc)

/-- Straight code from `state` to `next` that writes the registers `regs` and the words at
`words`. This is proof-only evidence. -/
public structure Runs (t : SelTarget) (code : List t.Instr) (regs : List t.Reg) (words : List Nat)
    (state next : t.State) : Prop where
  /-- the code runs straight -/
  straight : t.Straight code state next
  /-- the code writes only those registers and words -/
  writes : t.Writes regs words state next

/-- No code writes nothing. -/
public theorem Runs.nil {t : SelTarget} {regs : List t.Reg} {words : List Nat} (state : t.State) :
    t.Runs [] regs words state state :=
  ⟨.nil _, (Writes.refl state).mono (by simp) (by simp)⟩

/-- Two runs one after the other write what each writes. -/
-- readability-allow: binders (migrated in Wave 1b)
public theorem Runs.append {t : SelTarget} {first : List t.Instr} {regs : List t.Reg}
    {words : List Nat} {state middle : t.State} (one : t.Runs first regs words state middle)
    {second : List t.Instr} {regs' : List t.Reg} {words' : List Nat} {next : t.State}
    (two : t.Runs second regs' words' middle next) :
    t.Runs (first ++ second) (regs ++ regs') (words ++ words') state next :=
  ⟨one.straight.append two.straight, one.writes.trans two.writes⟩

/-- A run may be said to write more. -/
-- readability-allow: binders (migrated in Wave 1b)
public theorem Runs.mono {t : SelTarget} {code : List t.Instr} {regs : List t.Reg}
    {words : List Nat} {state next : t.State} (run : t.Runs code regs words state next)
    {regs' : List t.Reg} {words' : List Nat} (subRegs : ∀ r ∈ regs, r ∈ regs')
    (subWords : ∀ w ∈ words, w ∈ words') : t.Runs code regs' words' state next :=
  ⟨run.straight, run.writes.mono subRegs subWords⟩

/-- A word apart from every word code writes reads as before. -/
private theorem loadWord_kept {t : SelTarget} {c : t.WritesCtx}
    (writes : t.Writes c.regs c.words c.state c.next) {addr : Nat}
    (apart : ∀ w ∈ c.words, addr + t.wordBytes ≤ w ∨ w + t.wordBytes ≤ addr) :
    loadWord t.wordBits (t.mem c.next) t.wordBytes addr =
      loadWord t.wordBits (t.mem c.state) t.wordBytes addr :=
  loadWord_congr_w writes.regions fun _ _ =>
    writes.bytes _ fun w hw => by
      have := apart w hw
      omega

/-- A run without jumps is determined by its start. -/
public theorem RunsIn.det {t : SelTarget} {low high low' high' : Nat} {code : List t.Instr}
    {state one two : t.State} (first : t.RunsIn low high code state one)
    (second : t.RunsIn low' high' code state two) : one = two := by
  induction first generalizing two with
  | nil =>
    cases second
    rfl
  | cons instr rest s mid next sp1 sp2 exec _ ih =>
    cases second with
    | cons instr' rest' s' mid' next' sp1' sp2' exec'
      tail' =>
      rw [exec] at exec'
      cases exec'
      exact ih tail'

/-! ## The setup of a system call -/

/-- What the setup of a system call needs of a target: it is the parallel move of the arguments to
`argRegs`, allocatable registers a system call saves, and then `numCode`, which puts the number
in `numReg`. This is proof-only evidence. -/
public structure SetupFacts (t : SelTarget) (argRegs : List t.Reg) (numReg : t.Reg)
    (numCode : Nat → List t.Instr) : Prop where
  /-- the moves run -/
  moveLaws : t.MoveLaws
  /-- what the setup accepts: a number the model supports and as many arguments as it takes -/
  accepts :
    ∀ ctx args code,
      t.kit.syscallSetup ctx args = .ok code →
        ∃ number rest native argCode,
          args = .imm number :: rest ∧
            genericNumber number = some native ∧
            linuxSyscallArity number = some rest.length ∧
            t.kit.parallelMove t.kit.temp (regMoves argRegs rest) = .ok argCode ∧
            code = argCode ++ numCode native
  /-- the number goes to its register -/
  number :
    ∀ native state,
      ∃ next,
        t.Runs (numCode native) [numReg] [] state next ∧
          t.regs next numReg = some (BitVec.ofNat t.wordBits native)
  /-- the argument registers are allocatable, saved, and not the number's -/
  regsOk : ∀ r ∈ argRegs, r ∈ t.kit.conv.allocatable ∧ r ∈ t.kit.saveOrder ∧ r ≠ numReg
  /-- they are distinct -/
  nodup : argRegs.Nodup
  /-- the number's register is saved -/
  numSaved : numReg ∈ t.kit.saveOrder
  /-- no allocatable register is a scratch register -/
  alloc : ∀ r ∈ t.kit.conv.allocatable, r ∉ t.kit.conv.scratch

/-- Trap-ready predicate shared by the fixed-width Linux targets. Here `numReg` holds the native
syscall number corresponding to the head of `vals`, and `argRegs` hold the remaining argument
words. -/
@[expose]
public def FixedTrapReady (t : SelTarget) (argRegs : List t.Reg) (numReg : t.Reg) (state : t.State)
    (vals : List (BitVec t.wordBits)) : Prop :=
  ∃ number rest native,
    vals = number :: rest ∧
      genericCanonical native = some number.toNat ∧
      t.regs state numReg = some (BitVec.ofNat t.wordBits native) ∧
      linuxSyscallArity number.toNat = some rest.length ∧
      ∀ i (h : i < rest.length) (h' : i < argRegs.length), t.regs state argRegs[i] = some rest[i]

/-- The setup of a system call puts its number and arguments in their registers, changing only
registers of the save order and scratch registers, via `SpotTransfer.run` between the argument
registers and the operands' spots followed by the number. -/
public theorem SetupFacts.runs {t : SelTarget} {argRegs : List t.Reg} {numReg : t.Reg}
    {numCode : Nat → List t.Instr} (facts : t.SetupFacts argRegs numReg numCode) :
    t.SetupRunsFor (t.FixedTrapReady argRegs numReg) := by
  intro ctx base state args code vals hwb selected body argsOk held
  match facts.accepts ctx _ code selected with
  |
  ⟨number, _, native, argCode, hargs, hnative, arity, moved,
      codeEq⟩ =>
    obtain ⟨canonical, small⟩ := genericNumber_canonical hnative
    match List.map_eq_cons_iff.mp hargs with
    |
    ⟨first, rest, argsEq, firstSrc, restEq⟩ =>
      subst restEq
      rw [codeEq]
      rw [argsEq] at argsOk held
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, firstSrc,
        srcValue, Option.bind_some] at held
      obtain ⟨restVals, hrestVals, rfl⟩ :
        ∃ restVals,
          (rest.map ctx.src).mapM (t.srcValue state) = some restVals ∧
            BitVec.ofNat t.wordBits number :: restVals = vals :=
        by simpa [Option.bind_eq_some_iff] using held
      obtain ⟨lengths, each⟩ := mapM_getElem hrestVals
      simp only [List.length_map] at lengths
      let tr : t.SpotTransfer :=
        ⟨base, ctx.frame.stackBytes, state, argRegs.map Spot.reg, rest.map ctx.src, fun i =>
          restVals.getD i 0, argCode⟩
      obtain ⟨moved', regOut⟩ :=
        SpotTransfer.run facts.moveLaws (tr := tr)
          { body
            nodup := nodup_regSpots facts.nodup
            dstOk := DstSpotOk.of_allocs facts.alloc fun r hr => (facts.regsOk r hr).1
            srcOk := fun i _ hs =>
              SrcSpotOk.of_operands hwb facts.alloc
                (fun a ha => argsOk a (List.mem_cons_of_mem _ ha)) i hs
            held := fun i _ hs => by
              simp only [tr, List.length_map, List.getElem_map] at hs ⊢
              have hitem := each i (by simpa using hs) (by omega)
              simpa only [List.getElem_map, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show i < restVals.length by omega),
                Option.getD_some] using hitem
            hcode := by
              rw [← regMoves_eq_zipMoves]
              exact moved }
      obtain ⟨regs, writes, which⟩ := regOut.writes.of_regs
      obtain ⟨next, runNum, numHeld⟩ := facts.number native moved'
      have hltNum : number < 2 ^ t.wordBits := by
        rcases facts.moveLaws.wordBits_eq with h | h <;> rw [h] <;> omega
      refine
        ⟨next, regOut.straight.append runNum.straight,
          ⟨_, restVals, native, rfl, by simpa [Nat.mod_eq_of_lt hltNum] using canonical, numHeld, by
            simpa [Nat.mod_eq_of_lt hltNum, ← lengths, List.length_map] using arity, fun i h h' =>
            ?_⟩,
          regs ++ [numReg], (writes.trans runNum.writes).mono (fun _ h => h) (by simp), fun r hr =>
          (List.mem_append.mp hr).elim
            (fun h => (which r h).imp_left fun h' => (facts.regsOk r h').2.1) fun h =>
            .inl (by simpa [List.mem_singleton.mp h] using facts.numSaved)⟩
      rw [runNum.writes.regs _ (by simpa using (facts.regsOk _ (List.getElem_mem h')).2.2)]
      have hheld := regOut.held i (by simpa [tr] using h') (by simpa [tr, lengths] using h)
      simpa [tr, List.getElem_map, spotValue, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h] using hheld

/-! ## The prologue and the epilogue -/

/-- Evidence that stack slot `offset` from stack pointer `base` in `state` is well-defined and
does not wrap the address space. This is proof-only evidence. -/
public structure SlotAt (t : SelTarget) (state : t.State) (base : BitVec t.wordBits)
    (offset : Nat) : Prop where
  /-- stack pointer holds `base` -/
  sp : t.regs state t.sp = some base
  /-- every byte in memory is defined -/
  defined : ∀ a, t.undef state a = false
  /-- adding `offset` to `base` stays below `2 ^ t.wordBits` -/
  fits : base.toNat + offset < 2 ^ t.wordBits

/-- A frame word through a stack pointer at `base` reads the eight bytes at `base` plus its offset,
when they lie below the end of the address space and every byte is defined. -/
public theorem spotValue_slot_at {t : SelTarget} {state : t.State} {base : BitVec t.wordBits}
    {offset : Nat} (slot : t.SlotAt state base offset) :
    t.spotValue state (.slot offset) =
      loadWord t.wordBits (t.mem state) t.wordBytes (base.toNat + offset) := by
  simp only [spotValue, slot.sp, Option.bind_some, wordAt, wordAt_addr base slot.fits]
  simp [load8, anyUndef, slot.defined]

/-- The code of a target's frame record, of its moves of the stack pointer and of its saves and
restores of registers, and the registers it uses. This is data. -/
public structure FrameCode (t : SelTarget) where
  /-- the register of the return address -/
  ra : t.Reg
  /-- the scratch registers the code may write -/
  scratch : List t.Reg
  /-- set the frame pointer from `sp` -/
  setFp : List t.Instr
  /-- move the stack pointer down or up by some bytes -/
  moveSp : Bool → Nat → List t.Instr
  /-- store a register to a frame word -/
  store : t.Reg → Nat → List t.Instr
  /-- load a register back from a frame word -/
  load : t.Reg → Nat → List t.Instr

/-- An entry the head of the prologue runs from: the stack pointer at `top`, a multiple of 16 with
the frame below it writable, every byte defined, and the frame pointer, the return address and
the registers to save, which are callee-saved, holding values. This is a mix: `frame`, `top`, and
`entry` are data, and the remaining fields are proof-only evidence. -/
private structure EnterFrom {t : SelTarget} (code : t.FrameCode) where
  /-- frame layout being entered or left -/
  frame : Frame t.Reg
  /-- caller stack top before entering the frame -/
  top : Nat
  /-- entry machine state at the start of the prologue -/
  entry : t.State
  /-- frame word size matches target word size -/
  hwb : frame.wordBytes = t.wordBytes
  /-- the stack pointer starts at `top` -/
  sp : t.regs entry t.sp = some (BitVec.ofNat t.wordBits top)
  /-- the frame fits below `top` and `top` does not wrap -/
  fits : frame.stackBytes ≤ top ∧ top < 2 ^ t.wordBits
  /-- `top` is 16-byte aligned -/
  aligned : top % 16 = 0
  /-- the entire frame below `top` is writable -/
  writable : (t.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true
  /-- no byte in memory is undefined -/
  defined : ∀ a, t.undef entry a = false
  /-- `fp`, `ra`, and each saved register belong to the frame register set and hold values -/
  held :
    ∀ r ∈ t.fp :: code.ra :: frame.savedRegs,
      r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs entry r).isSome
  /-- every saved register is callee-saved -/
  saved : ∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved

/-- `frame.stackBytes` equals the body, saved registers, and 16-byte record. -/
private theorem EnterFrom.stackSize {t : SelTarget} {code : t.FrameCode} (s : EnterFrom code) :
    s.frame.stackBytes = s.frame.bodyBytes + t.wordBytes * s.frame.savedRegs.length + 16 := by
  simp [Frame.stackBytes, Frame.rbpOffset, s.hwb]

/-- Preconditions for establishing `InBody` at `start.top - size`. This is proof-only evidence. -/
private structure SliceOk {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    (s : t.State) (size : Nat) : Prop where
  /-- active slice is either the 16-byte record or the full frame -/
  hsize : size = 16 ∨ size = start.frame.stackBytes
  /-- stack pointer sits at `start.top - size` -/
  sp : t.regs s t.sp = some (BitVec.ofNat t.wordBits (start.top - size))
  /-- memory regions match `start.entry` -/
  regions : (t.mem s).regions = (t.mem start.entry).regions
  /-- every byte is defined -/
  defined : ∀ a, t.undef s a = false

/-- A state at `start.top - size` (`size = 16` or `start.frame.stackBytes`) with entry regions and
all bytes defined satisfies `InBody`. -/
private theorem EnterFrom.inBodyAt {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    {s : t.State} {size : Nat} (sl : SliceOk start s size) :
    t.InBody (BitVec.ofNat t.wordBits (start.top - size)) size s := by
  have sizeEq := start.stackSize
  have := start.frame.stackBytes_aligned
  have := start.aligned
  obtain ⟨fits, noWrap⟩ := start.fits
  have hle : size ≤ start.frame.stackBytes := by rcases sl.hsize with rfl | rfl <;> omega
  have hmod : size % 16 = 0 := by rcases sl.hsize with rfl | rfl <;> omega
  have hnat := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := start.top - size) (by omega)
  exact
    ⟨sl.sp, by omega, by
      rw [hnat, (access_of_regions sl.regions _ _).2]
      exact writable_sub start.writable (by omega) (by omega), by omega, sl.defined⟩

/-- Straight run starting at `start.top - k` (`k = 16` or `start.frame.stackBytes`). This is a mix:
`k` is data, and the remaining fields are proof-only evidence. -/
private structure StraightSlice {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    (instrs : List t.Instr) (s next : t.State) where
  /-- active slice byte size -/
  k : Nat
  /-- active slice is either the 16-byte record or the full frame -/
  hk : k = 16 ∨ k = start.frame.stackBytes
  /-- `instrs` runs straight from `s` to `next` -/
  run : t.Straight instrs s next
  /-- stack pointer at `s` sits at `start.top - k` -/
  sp : t.regs s t.sp = some (BitVec.ofNat t.wordBits (start.top - k))

/-- A straight run starting at `start.top - k` (`k = 16` or `start.frame.stackBytes`) stays within
the frame. -/
private theorem EnterFrom.straightIn {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    {instrs : List t.Instr} {s next : t.State} (req : StraightSlice start instrs s next) :
    t.RunsIn (start.top - start.frame.stackBytes) start.top instrs s next := by
  have sizeEq := start.stackSize
  obtain ⟨fits, noWrap⟩ := start.fits
  have hle : req.k ≤ start.frame.stackBytes := by rcases req.hk with h | h <;> omega
  have hnat := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := start.top - req.k) (by omega)
  exact req.run.runsIn ⟨_, req.sp, by omega, by omega⟩

/-- What a target's frame code does, as the proofs of `enter_runs` and `leave_runs` need it. This
is proof-only evidence. -/
public structure FrameCode.Facts {t : SelTarget} (code : t.FrameCode) : Prop where
  /-- the head of the prologue moves `sp` down to the record, saves the frame pointer and `ra`
  there, sets the frame pointer, moves `sp` down to the body and saves the registers -/
  enter :
    ∀ frame : Frame t.Reg,
      frame.wordBytes = t.wordBytes →
        t.kit.enter frame =
          code.moveSp true 16 ++
            ([t.fp, code.ra].zipIdx.flatMap fun (r, i) => code.store r (0 + t.wordBytes * i)) ++
            code.setFp ++
            code.moveSp true (frame.bodyBytes + t.wordBytes * frame.savedRegs.length) ++
            (frame.savedRegs.zipIdx).flatMap fun (r, i) =>
              code.store r (frame.bodyBytes + t.wordBytes * i)
  /-- the epilogue but its return undoes it, but for setting the frame pointer -/
  leave :
    ∀ frame : Frame t.Reg,
      frame.wordBytes = t.wordBytes →
        t.kit.leave frame =
          (frame.savedRegs.zipIdx).flatMap
              (fun (r, i) => code.load r (frame.bodyBytes + t.wordBytes * i)) ++
            code.moveSp false (frame.bodyBytes + t.wordBytes * frame.savedRegs.length) ++
            (([t.fp, code.ra].zipIdx.flatMap fun (r, i) => code.load r (0 + t.wordBytes * i)) ++
              code.moveSp false 16)
  /-- a call consumes zero stack bytes for the return address -/
  retBytes : t.retBytes = 0
  /-- `retAt` implies the return address sits in `ra` -/
  retAt : ∀ state a, t.retAt state a → t.regs state code.ra = some a
  /-- keeping the return address in `ra` preserves `retAt` -/
  retAt_of : ∀ state next a, t.retAt state a → t.regs next code.ra = some a → t.retAt next a
  /-- the frame code's scratch registers are target scratch registers -/
  scratch : ∀ r ∈ code.scratch, r ∈ t.kit.conv.scratch
  /-- `ra` is a reserved register -/
  raReserved : code.ra ∈ t.kit.conv.reserved
  /-- `fp`, `ra`, and callee-saved registers are neither `sp` nor frame-code scratch -/
  kept : ∀ r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved, r ≠ t.sp ∧ r ∉ code.scratch
  /-- every callee-saved register is distinct from `fp` and `ra` -/
  callee : ∀ r ∈ t.kit.conv.calleeSaved, r ≠ t.fp ∧ r ≠ code.ra
  /-- `setFp` gives the frame pointer a value -/
  setFp :
    ∀ state v,
      t.regs state t.sp = some v →
        ∃ next, t.Runs code.setFp [t.fp] [] state next ∧ (t.regs next t.fp).isSome
  /-- the word size is at most 8 bytes -/
  wordBytes_le : t.wordBytes ≤ 8
  /-- `moveSp` moves `sp` between `low` and `low + bytes` -/
  moveSp :
    ∀ down low bytes state,
      low + bytes < 2 ^ t.wordBits →
        t.regs state t.sp = some (BitVec.ofNat t.wordBits (if down then low + bytes else low)) →
        ∃ next,
          t.RunsIn low (low + bytes) (code.moveSp down bytes) state next ∧
            t.Writes (t.sp :: code.scratch) [] state next ∧
            t.regs next t.sp = some (BitVec.ofNat t.wordBits (if down then low else low + bytes))
  /-- storing a frame register writes only frame scratch and its target word slot -/
  store :
    ∀ base size state r offset value,
      t.InBody base size state →
        offset + t.wordBytes ≤ size →
        t.regs state r = some value →
        r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved →
        ∃ next,
          t.Runs (code.store r offset) code.scratch [base.toNat + offset] state next ∧
            t.spotValue next (.slot offset) = some value
  /-- loading a frame register writes only frame scratch and that register -/
  load :
    ∀ base size state r offset value,
      t.InBody base size state →
        t.spotValue state (.slot offset) = some value →
        r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved →
        ∃ next,
          t.Runs (code.load r offset) (code.scratch ++ [r]) [] state next ∧
            t.regs next r = some value

namespace FrameCode.Facts

/-- Outcome of storing a sequence of registers to consecutive frame slots starting at index `k`.
This is proof-only evidence. -/
public structure SavesOut {t : SelTarget} (code : t.FrameCode) (base : BitVec t.wordBits)
    (offset : Nat) (entry : t.State) (regs : List t.Reg) (k : Nat) (state next : t.State) :
    Prop where
  /-- the store sequence runs straight from `state` to `next` -/
  straight :
    t.Straight ((regs.zipIdx k).flatMap fun (r, i) => code.store r (offset + t.wordBytes * i)) state
      next
  /-- only frame scratch registers and words inside the target slot range were written -/
  writes :
    ∃ words,
      t.Writes code.scratch words state next ∧
        ∀ w ∈ words,
          base.toNat + offset + t.wordBytes * k ≤ w ∧
            w + t.wordBytes ≤ base.toNat + offset + t.wordBytes * (k + regs.length)
  /-- each target word holds its register's entry value -/
  values :
    ∀ j (h : j < regs.length),
      loadWord t.wordBits (t.mem next) t.wordBytes (base.toNat + (offset + t.wordBytes * (k + j))) =
        t.regs entry regs[j]

/-- **The saves store each register at its word**, from the word of index `k`, the values the
registers hold at `entry`. -/
public theorem saves {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    {base : BitVec t.wordBits} {size offset : Nat} (entry : t.State) :
    ∀ (regs : List t.Reg) (k : Nat) (state : t.State),
      t.InBody base size state →
        offset + t.wordBytes * (k + regs.length) ≤ size →
        (∀ r ∈ regs, r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs entry r).isSome) →
        (∀ r ∈ regs, t.regs state r = t.regs entry r) →
        ∃ next, SavesOut code base offset entry regs k state next
  | [], k, state, _, _, _, _ =>
    ⟨state, .nil _, ⟨[], (Writes.refl state).mono (by simp) (by simp), by simp⟩, by simp⟩
  | r :: rest, k, state, body, fits, ok, same => by
    simp only [List.length_cons] at fits
    obtain ⟨value, holds⟩ := Option.isSome_iff_exists.mp (ok r (List.mem_cons_self ..)).2
    have := body.noWrap
    have hmul : t.wordBytes * k + t.wordBytes ≤ t.wordBytes * (k + (rest.length + 1)) := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left t.wordBytes (by omega)
    obtain ⟨stored, store, at_⟩ :=
      facts.store base size state r (offset + t.wordBytes * k) value body (by omega)
        ((same r (List.mem_cons_self ..)).trans holds) (ok r (List.mem_cons_self ..)).1
    have bodyStored := body.of_writes ⟨_, _, store.writes, store.straight.sp⟩
    have hkl : t.wordBytes * (k + 1 + rest.length) = t.wordBytes * (k + (rest.length + 1)) := by
      rw [show k + 1 + rest.length = k + (rest.length + 1) by omega]
    obtain ⟨next, restOut⟩ :=
      saves facts (offset := offset) entry rest (k + 1) stored bodyStored
        (by
          rw [hkl]
          omega)
        (fun r' h => ok r' (List.mem_cons_of_mem _ h)) fun r' h =>
        (store.writes.regs r' (facts.kept r' (ok r' (List.mem_cons_of_mem _ h)).1).2).trans
          (same r' (List.mem_cons_of_mem _ h))
    obtain ⟨words, writes, within⟩ := restOut.writes
    refine
      ⟨next, store.straight.append restOut.straight,
        ⟨_, (store.writes.trans writes).mono (by simp) (fun _ h => h), fun w hw => by
          simp only [List.length_cons] at *
          rcases List.mem_append.mp hw with hw | hw
          · simp at hw
            omega
          · have := within w hw
            have hstep := Nat.mul_add_one t.wordBytes k
            omega⟩,
        fun j h => ?_⟩
    cases j with
    | zero =>
      rw [loadWord_kept (c := ⟨code.scratch, words, stored, next⟩) writes fun w hw => by
          have := within w hw
          have hstep := Nat.mul_add_one t.wordBytes k
          simp only [Nat.add_zero] at *
          omega]
      rw [spotValue_slot_at ⟨bodyStored.sp, bodyStored.defined, by omega⟩] at at_
      simpa [holds] using at_
    | succ j =>
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact restOut.values j (by simpa using h)

/-- **The restores give each register the value its word holds**, from the word of index `k`. -/
public theorem restores {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    {base : BitVec t.wordBits} {size offset : Nat} (entry : t.State) :
    ∀ (regs : List t.Reg) (k : Nat) (state : t.State),
      t.InBody base size state →
        (∀ r ∈ regs, r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs entry r).isSome) →
        (∀ j (h : j < regs.length),
          t.spotValue state (.slot (offset + t.wordBytes * (k + j))) = t.regs entry regs[j]) →
        ∃ next,
          t.Runs ((regs.zipIdx k).flatMap fun (r, i) => code.load r (offset + t.wordBytes * i))
              (regs ++ code.scratch) [] state next ∧
            ∀ r ∈ regs, t.regs next r = t.regs entry r
  | [], k, state, _, _, _ => ⟨state, .nil state, by simp⟩
  | r :: rest, k, state, body, ok, holds => by
    obtain ⟨callee, defined⟩ := ok r (List.mem_cons_self ..)
    obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp defined
    obtain ⟨loaded, load, holdsR⟩ :=
      facts.load _ _ _ r (offset + t.wordBytes * k) value body ((holds 0 (by simp)).trans hvalue)
        callee
    obtain ⟨next, run, values⟩ :=
      restores facts entry rest (k + 1) loaded
        (body.of_writes ⟨_, _, load.writes, load.straight.sp⟩)
        (fun r' h => ok r' (List.mem_cons_of_mem _ h)) fun j h => by
        rw [load.writes.slot_apart
            ⟨_, load.straight.sp.trans body.sp, body.sp, body.defined, by simp⟩,
          show k + 1 + j = k + (j + 1) by omega]
        exact
          holds (j + 1)
            (by
              simp
              omega)
    refine
      ⟨next,
        (load.append run).mono
          (fun x hx => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
            rcases hx with (hx | hx) | (hx | hx) <;> simp [hx])
          (by simp),
        fun r' hr' => ?_⟩
    by_cases inRest : r' ∈ rest
    · exact values r' inRest
    · obtain rfl : r' = r := by simpa [inRest] using hr'
      rw [run.writes.regs _ (by simp [inRest, (facts.kept _ callee).2]), holdsR, hvalue]

/-- What the head of the prologue leaves from `start`: it writes `sp`, the frame pointer, scratch
registers and words of the saved area, and the words of the record and of the saved area hold
their registers' values at entry, at the addresses `saves` gives them. This is proof-only
evidence. -/
private structure Headed {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    (headed : t.State) : Prop where
  /-- only `sp`, `fp`, frame scratch, and words in the saved area were written -/
  writes :
    ∃ words,
      t.Writes (t.sp :: t.fp :: code.scratch) words start.entry headed ∧
        ∀ w ∈ words,
          start.top - start.frame.stackBytes + start.frame.bodyBytes ≤ w ∧
            w + t.wordBytes ≤ start.top
  /-- the stack pointer now sits at the bottom of the frame -/
  sp : t.regs headed t.sp = some (BitVec.ofNat t.wordBits (start.top - start.frame.stackBytes))
  /-- the frame pointer holds a defined value -/
  fp : (t.regs headed t.fp).isSome
  /-- the frame record holds `fp` and `ra` from `start.entry` -/
  record :
    ∀ j (h : j < [t.fp, code.ra].length),
      loadWord t.wordBits (t.mem headed) t.wordBytes
          ((BitVec.ofNat t.wordBits (start.top - 16)).toNat + (0 + t.wordBytes * (0 + j))) =
        t.regs start.entry [t.fp, code.ra][j]
  /-- the saved-register area holds each saved register from `start.entry` -/
  saved :
    ∀ j (h : j < start.frame.savedRegs.length),
      loadWord t.wordBits (t.mem headed) t.wordBytes
          ((BitVec.ofNat t.wordBits (start.top - start.frame.stackBytes)).toNat +
            (start.frame.bodyBytes + t.wordBytes * (0 + j))) =
        t.regs start.entry start.frame.savedRegs[j]

/-- Parameters of one prologue or epilogue register save/restore stage. This is data. -/
private structure FrameStage (t : SelTarget) where
  /-- machine state at the start of this stage -/
  state : t.State
  /-- registers saved or restored in this stage -/
  regs : List t.Reg
  /-- slot offset relative to the stage base stack pointer -/
  offset : Nat
  /-- active frame slice byte size (`16` or `frame.stackBytes`) -/
  size : Nat
  /-- stack pointer adjustment in bytes -/
  bytes : Nat

/-- Stage parameters for the 16-byte frame record `[fp, ra]`. -/
private abbrev FrameStage.record {t : SelTarget} (code : t.FrameCode) (state : t.State) :
    FrameStage t :=
  ⟨state, [t.fp, code.ra], 0, 16, 16⟩

/-- Stage parameters for the callee-saved registers above `frame.bodyBytes`. -/
private abbrev FrameStage.body {t : SelTarget} (frame : Frame t.Reg) (state : t.State) :
    FrameStage t :=
  ⟨state, frame.savedRegs, frame.bodyBytes, frame.stackBytes,
    frame.bodyBytes + t.wordBytes * frame.savedRegs.length⟩

/-- Preconditions for one prologue push-and-save stage (`[fp, ra]` or `savedRegs`). This is
proof-only evidence. -/
private structure EnterStepReq {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    (st : FrameStage t) : Prop where
  /-- stage ends at `start.top - 16` or `start.top - start.frame.stackBytes` -/
  hsize : st.size = 16 ∨ st.size = start.frame.stackBytes
  /-- starting `sp` lies at or below `start.top` -/
  hbytes : start.top - st.size + st.bytes ≤ start.top
  /-- saved slots fit within the pushed slice -/
  hfit : st.offset + t.wordBytes * st.regs.length ≤ st.size
  /-- `st.state` starts with `sp = start.top - st.size + st.bytes` -/
  sp : t.regs st.state t.sp = some (BitVec.ofNat t.wordBits (start.top - st.size + st.bytes))
  /-- `st.state` preserves entry regions -/
  regions : (t.mem st.state).regions = (t.mem start.entry).regions
  /-- `st.state` has all bytes defined -/
  defined : ∀ a, t.undef st.state a = false
  /-- every register to save belongs to `fp :: ra :: savedRegs` and holds its entry value -/
  regsIn :
    ∀ r ∈ st.regs,
      r ∈ t.fp :: code.ra :: start.frame.savedRegs ∧ t.regs st.state r = t.regs start.entry r

/-- Outcome of one prologue push-and-save stage. This is proof-only evidence. -/
private structure EnterStepOut {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    (st : FrameStage t) (next : t.State) : Prop where
  /-- pushing `st.bytes` and saving `st.regs` runs within `[start.top - stackBytes, start.top]` -/
  runs :
    t.RunsIn (start.top - start.frame.stackBytes) start.top
      (code.moveSp true st.bytes ++
        (st.regs.zipIdx.flatMap fun (r, i) => code.store r (st.offset + t.wordBytes * i)))
      st.state next
  /-- the stack pointer now sits at `start.top - st.size` -/
  sp : t.regs next t.sp = some (BitVec.ofNat t.wordBits (start.top - st.size))
  /-- only `sp`, frame scratch, and words in the saved slice were written -/
  writes :
    ∃ words,
      t.Writes (t.sp :: code.scratch) words st.state next ∧
        ∀ w ∈ words,
          start.top - st.size + st.offset ≤ w ∧
            w + t.wordBytes ≤ start.top - st.size + st.offset + t.wordBytes * st.regs.length
  /-- each saved slot holds its register's entry value -/
  values :
    ∀ j (h : j < st.regs.length),
      loadWord t.wordBits (t.mem next) t.wordBytes
          ((BitVec.ofNat t.wordBits (start.top - st.size)).toNat +
            (st.offset + t.wordBytes * (0 + j))) =
        t.regs start.entry st.regs[j]

/-- One prologue stage moves `sp` down by `st.bytes` and stores `st.regs` to consecutive slots at
`st.offset`. -/
private theorem enter_step {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    (start : EnterFrom code) {st : FrameStage t} (req : EnterStepReq start st) :
    ∃ next, EnterStepOut start st next := by
  obtain ⟨fits, noWrap⟩ := start.fits
  have := start.stackSize
  have := req.hbytes
  have hle : st.size ≤ start.frame.stackBytes := by rcases req.hsize with h | h <;> omega
  have baseNat := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := start.top - st.size) (by omega)
  obtain ⟨pushed, hp⟩ :=
    facts.moveSp true (start.top - st.size) st.bytes st.state (by omega) (by simpa using req.sp)
  have spPushed := hp.2.2
  simp only [↓reduceIte] at spPushed
  obtain ⟨next, saveOut⟩ :=
    facts.saves (size := st.size) (offset := st.offset) start.entry st.regs 0 pushed
      (start.inBodyAt
        ⟨req.hsize, spPushed, hp.2.1.regions.trans req.regions, hp.2.1.defined req.defined⟩)
      (by simpa using req.hfit) (fun r h => start.held r (req.regsIn r h).1) fun r h =>
      (hp.2.1.regs r (by simp [facts.kept r (start.held r (req.regsIn r h).1).1])).trans
        (req.regsIn r h).2
  obtain ⟨words, saveWrites, within⟩ := saveOut.writes
  refine
    ⟨next,
      (hp.1.widen (by omega) req.hbytes).append
        (start.straightIn ⟨st.size, req.hsize, saveOut.straight, spPushed⟩),
      saveOut.straight.sp.trans spPushed,
      ⟨words,
        (hp.2.1.trans saveWrites).mono
          (fun r hr => by
            simp only [List.mem_append, List.mem_cons] at hr ⊢
            rcases hr with (rfl | h) | h <;> simp [*])
          (by simp),
        fun w hw => by
        have := within w hw
        simp only [baseNat, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at this
        omega⟩,
      saveOut.values⟩

/-- The head of the prologue runs within the frame and establishes `Headed`. It pushes the 16-byte
record and saves `fp` and `ra`, sets `fp`, and pushes the body and saves the callee-saved
registers. -/
private theorem enter_core {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    (start : EnterFrom code) :
    ∃ headed,
      t.RunsIn (start.top - start.frame.stackBytes) start.top (t.kit.enter start.frame) start.entry
          headed ∧
        Headed start headed := by
  have size := start.stackSize
  have hwb8 : t.wordBytes ≤ 8 := facts.wordBytes_le
  obtain ⟨fits, noWrap⟩ := start.fits
  have record := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := start.top - 16) (by omega)
  have h16 : start.top - 16 + 16 = start.top := by omega
  have hsp :
    start.top - start.frame.stackBytes +
        (start.frame.bodyBytes + t.wordBytes * start.frame.savedRegs.length) =
      start.top - 16 := by
    omega
  obtain ⟨recorded, recOut⟩ :=
    facts.enter_step start (st := FrameStage.record code start.entry)
      ⟨.inl rfl, Nat.le_of_eq h16, by simpa using Nat.mul_le_mul_right 2 hwb8, by
        simpa [h16] using start.sp, rfl, start.defined, fun r h =>
        ⟨List.subset_append_left _ _ h, rfl⟩⟩
  obtain ⟨recWords, recWrites, recWithin⟩ := recOut.writes
  obtain ⟨set, setFp, fpSet⟩ := facts.setFp recorded _ recOut.sp
  have toSet := recWrites.trans setFp.writes
  obtain ⟨headed, saveOut⟩ :=
    facts.enter_step start (st := FrameStage.body start.frame set)
      ⟨.inr rfl, Nat.le_trans (Nat.le_of_eq hsp) (Nat.sub_le _ _),
        Nat.le_of_add_right_le (Nat.le_of_eq size.symm), by
        simpa [hsp] using setFp.straight.sp.trans recOut.sp, toSet.regions,
        toSet.defined start.defined, fun r h =>
        ⟨by simp [h],
          toSet.regs r
            (by
              simp [facts.kept r (start.held r (by simp [h])).1,
                (facts.callee r (start.saved r h)).1])⟩⟩
  obtain ⟨saveWords, saveWrites, saveWithin⟩ := saveOut.writes
  refine
    ⟨headed, by
      rw [facts.enter start.frame start.hwb, List.append_assoc]
      exact
        (recOut.runs.append (start.straightIn ⟨16, .inl rfl, setFp.straight, recOut.sp⟩)).append
          saveOut.runs,
      ⟨recWords ++ saveWords,
        (toSet.trans saveWrites).mono
          (fun r hr => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            rcases hr with ((rfl | h) | rfl) | (rfl | h) <;> simp [*])
          (by simp),
        fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · have := recWithin w hw
          simp only [List.length_cons, List.length_nil] at this
          omega
        · have := saveWithin w hw
          dsimp only at this
          omega⟩,
      saveOut.sp, saveWrites.defRegs _ fpSet, fun j h => ?_, saveOut.values⟩
  rw [← recOut.values j h]
  exact
    loadWord_kept (c := ⟨_, _, recorded, headed⟩) (setFp.writes.trans saveWrites) fun w hw => by
      have := saveWithin w (by simpa using hw)
      simp only [record, Nat.zero_add, List.length_cons, List.length_nil] at h this ⊢
      have hle := Nat.mul_le_mul_left t.wordBytes (show j + 1 ≤ 2 by omega)
      rw [Nat.mul_add_one] at hle
      omega

/-- Entry hypotheses for `fp`, `ra`, and `savedRegs` yield the `EnterFrom.held` invariant. -/
private theorem held_of {t : SelTarget} {code : t.FrameCode} (facts : code.Facts) :
    ∀ {frame : Frame t.Reg} {state : t.State} {retAddr : BitVec t.wordBits},
      t.retAt state retAddr →
        (∀ r ∈ t.keptRegs, (t.regs state r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved) →
        ∀ r ∈ t.fp :: code.ra :: frame.savedRegs,
          r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs state r).isSome := by
  intro frame state retAddr retAt kept saved
  simp only [List.mem_cons]
  rintro r (rfl | rfl | h)
  · exact ⟨.inl rfl, kept _ (List.mem_cons_self ..)⟩
  · simp [facts.retAt _ _ retAt]
  · exact ⟨.inr (.inr (saved r h)), kept r (List.mem_cons_of_mem _ (saved r h))⟩

/-- **The head of the prologue moves `sp` to the body's**, writes only the saved area at the top of
the frame, and changes no register but `sp`, the frame pointer and scratch registers: `enter_core`
from the entry the hypotheses describe. -/
public theorem enter_runs {t : SelTarget} {code : t.FrameCode} (facts : code.Facts) :
    t.EnterRuns := by
  intro frame state top retAddr hwb sp retAt noWrap fits aligned writable defined kept saved
  rw [facts.retBytes, Nat.sub_zero] at sp
  obtain ⟨next, run, head⟩ :=
    facts.enter_core
      ⟨frame, top, state, hwb, sp, ⟨fits, noWrap⟩, aligned, writable, defined,
        facts.held_of retAt kept saved, saved⟩
  obtain ⟨words, writes, within⟩ := head.writes
  refine
    ⟨next, run, head.sp, head.fp, fun r notSp notFp notScratch => writes.regs r ?_, writes.defRegs,
      fun a outside => writes.bytes a fun w hw => ?_, writes.regions, writes.defined defined,
      writes.world, writes.exitStatus⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨notSp, notFp, fun h => notScratch (facts.scratch r h)⟩
  · have := within w hw
    dsimp only at this
    have := (dataOffset_le frame).2
    simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at outside
    omega

/-- Preconditions showing a saved-area word at `a` in `state` matches `headed`. This is proof-only
evidence. -/
private structure SavedAreaEq {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    (headed state : t.State) (a : Nat) : Prop where
  /-- `headed` satisfies the post-prologue `Headed` invariant -/
  head : Headed start headed
  /-- memory regions at `state` match `start.entry` -/
  regions : (t.mem state).regions = (t.mem start.entry).regions
  /-- saved-area bytes at `state` match `headed` -/
  area :
    ∀ b,
      inRange (start.top - start.frame.stackBytes + start.frame.bodyBytes)
            (start.frame.stackBytes - start.frame.bodyBytes) b =
          true →
        (t.mem state).bytes b = (t.mem headed).bytes b
  /-- `a` starts at or above the saved area -/
  lo : start.top - start.frame.stackBytes + start.frame.bodyBytes ≤ a
  /-- the word at `a` ends at or below `start.top` -/
  hi : a + t.wordBytes ≤ start.top

/-- Each word of the saved area in `state` reads as it did at the end of `enter_core`. -/
private theorem leave_word_eq {t : SelTarget} {code : t.FrameCode} {start : EnterFrom code}
    {headed state : t.State} {a : Nat} (req : SavedAreaEq start headed state a) :
    loadWord t.wordBits (t.mem state) t.wordBytes a =
      loadWord t.wordBits (t.mem headed) t.wordBytes a := by
  obtain ⟨_, headWrites, -⟩ := req.head.writes
  have := req.lo
  have := req.hi
  exact
    loadWord_congr_w (req.regions.trans headWrites.regions.symm) fun _ _ =>
      req.area _
        (by
          simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
          omega)

/-- Preconditions for one epilogue restore-and-pop stage (`savedRegs` or `[fp, ra]`). This is
proof-only evidence. -/
private structure LeaveStepReq {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    (st : FrameStage t) : Prop where
  /-- stage starts at `start.top - 16` or `start.top - start.frame.stackBytes` -/
  hsize : st.size = 16 ∨ st.size = start.frame.stackBytes
  /-- popping `st.bytes` stays at or below `start.top` -/
  hbytes : start.top - st.size + st.bytes ≤ start.top
  /-- `st.state` is in the body of the active frame slice -/
  body : t.InBody (BitVec.ofNat t.wordBits (start.top - st.size)) st.size st.state
  /-- every register to restore belongs to `fp :: ra :: savedRegs` -/
  regsIn : ∀ r ∈ st.regs, r ∈ t.fp :: code.ra :: start.frame.savedRegs
  /-- each slot holds its register's entry value -/
  slots :
    ∀ j (h : j < st.regs.length),
      t.spotValue st.state (.slot (st.offset + t.wordBytes * (0 + j))) =
        t.regs start.entry st.regs[j]

/-- Outcome of one epilogue restore-and-pop stage. This is proof-only evidence. -/
private structure LeaveStepOut {t : SelTarget} {code : t.FrameCode} (start : EnterFrom code)
    (st : FrameStage t) (next : t.State) : Prop where
  /-- restoring `st.regs` and popping `st.bytes` runs within `[start.top - stackBytes, start.top]` -/
  runs :
    t.RunsIn (start.top - start.frame.stackBytes) start.top
      ((st.regs.zipIdx.flatMap fun (r, i) => code.load r (st.offset + t.wordBytes * i)) ++
        code.moveSp false st.bytes)
      st.state next
  /-- the stack pointer moved up by `st.bytes` -/
  sp : t.regs next t.sp = some (BitVec.ofNat t.wordBits (start.top - st.size + st.bytes))
  /-- only `st.regs`, `sp`, and frame scratch were written, and no memory -/
  writes : t.Writes ((st.regs ++ code.scratch) ++ (t.sp :: code.scratch)) [] st.state next
  /-- every restored register holds its entry value -/
  restored : ∀ r ∈ st.regs, t.regs next r = t.regs start.entry r

/-- One epilogue stage restores `st.regs` from consecutive slots at `st.offset` and moves `sp` up
by `st.bytes`. -/
private theorem leave_step {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    (start : EnterFrom code) {st : FrameStage t} (req : LeaveStepReq start st) :
    ∃ next, LeaveStepOut start st next := by
  obtain ⟨fits, noWrap⟩ := start.fits
  have := start.stackSize
  have := req.hbytes
  have hle : st.size ≤ start.frame.stackBytes := by rcases req.hsize with h | h <;> omega
  obtain ⟨restored, restores, restoredHeld⟩ :=
    facts.restores (offset := st.offset) start.entry st.regs 0 st.state req.body
      (fun r h => start.held r (req.regsIn r h)) req.slots
  obtain ⟨next, hm⟩ :=
    facts.moveSp false (start.top - st.size) st.bytes restored (by omega)
      (by simpa using restores.straight.sp.trans req.body.sp)
  have spNext := hm.2.2
  simp only [Bool.false_eq_true, ↓reduceIte] at spNext
  refine
    ⟨next,
      (start.straightIn ⟨st.size, req.hsize, restores.straight, req.body.sp⟩).append
        (hm.1.widen (by omega) req.hbytes),
      spNext, restores.writes.trans hm.2.1, fun r hr => ?_⟩
  rw [hm.2.1.regs r (by simp [facts.kept r (start.held r (req.regsIn r hr)).1]), restoredHeld r hr]

/-- Evidence that register `r` is neither `sp`, nor restored by the epilogue, nor scratch, nor
reserved. This is proof-only evidence. -/
private structure LeaveKeptReg {t : SelTarget} (frame : Frame t.Reg) (r : t.Reg) : Prop where
  /-- `r` is not the stack pointer -/
  notSp : r ≠ t.sp
  /-- `r` is neither `fp` nor a saved register -/
  notSaved : r ∉ t.fp :: frame.savedRegs
  /-- `r` is not a target scratch register -/
  notScratch : r ∉ t.kit.conv.scratch
  /-- `r` is not a reserved register -/
  notReserved : r ∉ t.kit.conv.reserved

/-- A register satisfying `LeaveKeptReg` is not in the epilogue's combined written-register list. -/
private theorem leave_not_written {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    {frame : Frame t.Reg} {r : t.Reg} (h : LeaveKeptReg frame r) :
    r ∉
      frame.savedRegs ++ code.scratch ++ (t.sp :: code.scratch) ++
        ([t.fp, code.ra] ++ code.scratch ++ (t.sp :: code.scratch)) := by
  have ns : r ∉ code.scratch := fun hs => h.notScratch (facts.scratch r hs)
  have notSaved := h.notSaved
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at notSaved ⊢
  exact
    ⟨⟨⟨notSaved.2, ns⟩, ⟨h.notSp, ns⟩⟩,
      ⟨⟨⟨notSaved.1, fun e => h.notReserved (by simpa [e] using facts.raReserved)⟩, ns⟩,
        ⟨h.notSp, ns⟩⟩⟩

/-- Epilogue starting state and evidence that the saved area still matches `enter_core`. This is a
mix of data and proof. -/
private structure LeaveFrom {t : SelTarget} (code : t.FrameCode) where
  /-- prologue entry state and invariants -/
  start : EnterFrom code
  /-- machine state produced by `enter_core` -/
  headed : t.State
  /-- machine state entering the epilogue -/
  state : t.State
  /-- `headed` satisfies `Headed start headed` -/
  head : Headed start headed
  /-- `sp` sits at the bottom of the frame in `state` -/
  sp : t.regs state t.sp = some (BitVec.ofNat t.wordBits (start.top - start.frame.stackBytes))
  /-- saved-area bytes in `state` match `headed` -/
  area :
    ∀ b,
      inRange (start.top - start.frame.stackBytes + start.frame.bodyBytes)
            (start.frame.stackBytes - start.frame.bodyBytes) b =
          true →
        (t.mem state).bytes b = (t.mem headed).bytes b
  /-- memory regions in `state` match `start.entry` -/
  regions : (t.mem state).regions = (t.mem start.entry).regions
  /-- all memory bytes in `state` are defined -/
  defined : ∀ a, t.undef state a = false

/-- Restore `savedRegs` from the frame body and move `sp` up to the 16-byte frame record. -/
private theorem leave_body {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    (lf : LeaveFrom code) :
    ∃ moved, LeaveStepOut lf.start (FrameStage.body lf.start.frame lf.state) moved := by
  obtain ⟨fits, noWrap⟩ := lf.start.fits
  have size := lf.start.stackSize
  have low :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n := lf.start.top - lf.start.frame.stackBytes)
      (by omega)
  exact
    facts.leave_step lf.start (st := FrameStage.body lf.start.frame lf.state)
      { hsize := .inr rfl
        hbytes := by
          dsimp only
          omega
        body := lf.start.inBodyAt ⟨.inr rfl, lf.sp, lf.regions, lf.defined⟩
        regsIn := fun _ h => by simp [h]
        slots := fun j h => by
          dsimp only at h ⊢
          have hmul :
            t.wordBytes * (0 + j) + t.wordBytes ≤
              t.wordBytes * lf.start.frame.savedRegs.length := by
            rw [Nat.zero_add, ← Nat.mul_add_one]
            exact Nat.mul_le_mul_left t.wordBytes h
          rw [spotValue_slot_at ⟨lf.sp, lf.defined, by omega⟩,
            leave_word_eq ⟨lf.head, lf.regions, lf.area, by omega, by omega⟩]
          exact lf.head.saved j h }

/-- Restore `fp` and `ra` from the 16-byte frame record and pop the record off the stack. -/
private theorem leave_rec {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    (lf : LeaveFrom code) {moved : t.State}
    (bodyOut : LeaveStepOut lf.start (FrameStage.body lf.start.frame lf.state) moved) :
    ∃ final, LeaveStepOut lf.start (FrameStage.record code moved) final := by
  obtain ⟨fits, noWrap⟩ := lf.start.fits
  have size := lf.start.stackSize
  have hwb8 : t.wordBytes ≤ 8 := facts.wordBytes_le
  have record := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := lf.start.top - 16) (by omega)
  have spMoved : t.regs moved t.sp = some (BitVec.ofNat t.wordBits (lf.start.top - 16)) := by
    have hsp := bodyOut.sp
    dsimp only at hsp
    simpa [show
          lf.start.top - lf.start.frame.stackBytes +
              (lf.start.frame.bodyBytes + t.wordBytes * lf.start.frame.savedRegs.length) =
            lf.start.top - 16
          by omega] using
      hsp
  exact
    facts.leave_step lf.start (st := FrameStage.record code moved)
      { hsize := .inl rfl
        hbytes := by
          dsimp only
          omega
        body :=
          lf.start.inBodyAt
            ⟨.inl rfl, spMoved, bodyOut.writes.regions.trans lf.regions,
              bodyOut.writes.defined lf.defined⟩
        regsIn := fun _ h => List.subset_append_left _ _ h
        slots := fun j h => by
          dsimp only at h ⊢
          have hmul : t.wordBytes * (0 + j) + t.wordBytes ≤ t.wordBytes * 2 := by
            rw [Nat.zero_add, ← Nat.mul_add_one]
            exact Nat.mul_le_mul_left t.wordBytes h
          rw [spotValue_slot_at ⟨spMoved, bodyOut.writes.defined lf.defined, by omega⟩,
            bodyOut.writes.mem_eq, leave_word_eq ⟨lf.head, lf.regions, lf.area, by omega, by omega⟩]
          exact lf.head.record j h }

/-- **The epilogue but its return gives the frame pointer and the saved registers their values at
entry back**, moves `sp` to the caller's and writes no memory, from a state whose saved area holds
what the head of the prologue left there, which `enter_core` describes since a run is determined
by its start. It restores the registers, moves `sp` up to the record, restores the frame pointer
and `ra` from it and moves `sp` past it. -/
public theorem leave_runs {t : SelTarget} {code : t.FrameCode} (facts : code.Facts) :
    t.LeaveRuns := by
  intro frame entry headed state top retAddr hwb spEntry noWrap fits aligned writable defined kept
    saved retAt ran spState area regions stateDefined
  rw [facts.retBytes, Nat.sub_zero] at spEntry ⊢
  let start : EnterFrom code :=
    ⟨frame, top, entry, hwb, spEntry, ⟨fits, noWrap⟩, aligned, writable, defined,
      facts.held_of retAt kept saved, saved⟩
  have size := start.stackSize
  dsimp only [start] at size
  obtain ⟨headed', run, head⟩ := facts.enter_core start
  obtain rfl := RunsIn.det ran run
  let lf : LeaveFrom code := ⟨start, headed, state, head, spState, area, regions, stateDefined⟩
  obtain ⟨moved, bodyOut⟩ := facts.leave_body lf
  obtain ⟨final, recOut⟩ := facts.leave_rec lf bodyOut
  have writes := bodyOut.writes.trans recOut.writes
  have back : ∀ r ∈ t.fp :: code.ra :: frame.savedRegs, t.regs final r = t.regs entry r :=
    fun r h => by
    have keep := facts.kept r (start.held r h).1
    by_cases hs : r ∈ frame.savedRegs
    · rw [recOut.writes.regs r (by simp [keep, facts.callee r (saved r hs)]), bodyOut.restored r hs]
    · exact recOut.restored r (by simpa [hs] using h)
  have spFinal : t.regs final t.sp = some (BitVec.ofNat t.wordBits top) := by
    have hsp := recOut.sp
    simp only [lf, start] at hsp
    simpa [show top - 16 + 16 = top by omega] using hsp
  refine
    ⟨final, by simpa [facts.leave frame hwb] using bodyOut.runs.append recOut.runs, spFinal,
      facts.retAt_of _ _ _ retAt ((back _ (by simp)).trans (facts.retAt _ _ retAt)), fun r hr =>
      back r (by rcases List.mem_cons.mp hr with rfl | hr <;> simp [hr]),
      fun r notSp notSaved notScratch notReserved =>
      writes.regs r (facts.leave_not_written ⟨notSp, notSaved, notScratch, notReserved⟩),
      writes.mem_eq, writes.defined stateDefined, writes.world, writes.exitStatus⟩

end FrameCode.Facts

end SelTarget

end Millipede.Backend
