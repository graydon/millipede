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
    mem.readNat addr count = value % 256 ^ count := by
  induction count generalizing addr value with
  | zero => simp [Memory.readNat, Nat.mod_one]
  | succ count
    ih =>
    rw [SelTarget.readNat_succ,
      ih (addr + 1) (value / 256)
        (fun i lt => by
          have := holds (i + 1) (by omega)
          rw [Nat.add_assoc, Nat.add_comm 1 i, this, Nat.pow_succ', Nat.div_div_eq_div_mul]),
      show mem.bytes addr = _ from holds 0 (by omega), Nat.pow_succ', Nat.mod_mul]
    simp
    omega

/-- A word written to memory that may be written reads back. -/
public theorem loadWord_writeNat {mem : Memory} {addr : Nat} (writable : mem.writable addr 8 = true)
    (value : BitVec 64) : loadWord 64 (mem.writeNat addr 8 value.toNat) 8 addr = some value := by
  have read : (mem.writeNat addr 8 value.toNat).readNat addr 8 = value.toNat := by
    rw [readNat_of_bytes _ addr 8 value.toNat fun i lt => by
        rw [SelTarget.writeNat_bytes]; simp [lt]]
    exact
      Nat.mod_eq_of_lt
        (by
          have := value.isLt; simpa using this)
  have readable :=
    (SelTarget.access_of_regions (mem := mem) (mem' := mem.writeNat addr 8 value.toNat) rfl addr
        8).1
  simp [loadWord, readable, Memory.readable_of_writable writable, read]

/-- A word read depends only on the regions and its bytes. -/
private theorem loadWord_congr_w {wordBits count : Nat} {mem mem' : Memory} {addr : Nat}
    (regions : mem'.regions = mem.regions)
    (bytes : ∀ i, i < count → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    loadWord wordBits mem' count addr = loadWord wordBits mem count addr := by
  simp [loadWord, (SelTarget.access_of_regions regions _ _).1, SelTarget.readNat_congr bytes]

/-- A word read depends only on the regions and its eight bytes. -/
private theorem loadWord_congr {mem mem' : Memory} {addr : Nat} (regions : mem'.regions = mem.regions)
    (bytes : ∀ i, i < 8 → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    loadWord 64 mem' 8 addr = loadWord 64 mem 8 addr :=
  loadWord_congr_w regions bytes

/-- A `mapM` that succeeds gives each element's image. -/
private theorem mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β},
      xs.mapM f = some ys →
        xs.length = ys.length ∧ ∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = some ys[i]
  | [], _, h => by
    cases h; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys, rfl⟩ := h
    have rest := mapM_getElem hys
    refine ⟨by simp [rest.1], fun i h h' => ?_⟩
    cases i with
    | zero => simpa using hy
    | succ i => simpa using rest.2 i (by simpa using h) (by simpa using h')

/-- The model's number of a system call names it back, and the number is below `2^64`. -/
private theorem genericNumber_canonical {number native : Nat} (h : genericNumber number = some native) :
    genericCanonical native = some number ∧ number < 2 ^ 64 := by
  unfold genericNumber at h; split at h <;> cases h <;> decide

namespace SelTarget

open Millipede.Lin (Loc)

/-- The spots of a set of moves are apart when their registers are not scratch registers but the
temporary and their frame words are multiples of `t.wordBytes` within the frame. -/
private theorem SpotsApart.of_frame {t : SelTarget} {place : t.MoveSpots}
    (hbits : t.wordBits = 32 ∨ t.wordBits = 64)
    (noWrap : place.base.toNat + place.size < 2 ^ t.wordBits)
    (regs : ∀ r, Spot.reg r ∈ place.spots → r ∉ t.kit.conv.scratch ∨ r = t.kit.temp)
    (slots : ∀ o, Spot.slot o ∈ place.spots → o % t.wordBytes = 0 ∧ o + t.wordBytes ≤ place.size) :
    t.SpotsApart place :=
  of_words hbits noWrap regs fun o ho => ⟨(slots o ho).1, .inl (slots o ho).2⟩

variable {t : SelTarget}

/-- Straight code from `state` to `next` that writes the registers `regs` and the words at
`words`. This is proof-only evidence. -/
public structure Runs (t : SelTarget) (code : List t.Instr) (regs : List t.Reg) (words : List Nat)
    (state next : t.State) : Prop where
  /-- the code runs straight -/
  straight : t.Straight code state next
  /-- and writes only those registers and words -/
  writes : t.Writes regs words state next

/-- No code writes nothing. -/
public theorem Runs.nil {regs : List t.Reg} {words : List Nat} (state : t.State) :
    t.Runs [] regs words state state :=
  ⟨.nil _, (Writes.refl state).mono (by simp) (by simp)⟩

/-- Two runs one after the other write what each writes. -/
public theorem Runs.append {first second : List t.Instr} {regs regs' : List t.Reg}
    {words words' : List Nat} {state middle next : t.State}
    (one : t.Runs first regs words state middle) (two : t.Runs second regs' words' middle next) :
    t.Runs (first ++ second) (regs ++ regs') (words ++ words') state next :=
  ⟨one.straight.append two.straight, one.writes.trans two.writes⟩

/-- A run may be said to write more. -/
public theorem Runs.mono {code : List t.Instr} {regs regs' : List t.Reg} {words words' : List Nat}
    {state next : t.State} (run : t.Runs code regs words state next)
    (subRegs : ∀ r ∈ regs, r ∈ regs') (subWords : ∀ w ∈ words, w ∈ words') :
    t.Runs code regs' words' state next :=
  ⟨run.straight, run.writes.mono subRegs subWords⟩

/-- A word apart from every word code writes reads as before. -/
private theorem loadWord_kept {regs : List t.Reg} {words : List Nat} {state next : t.State}
    (writes : t.Writes regs words state next) {addr : Nat}
    (apart : ∀ w ∈ words, addr + t.wordBytes ≤ w ∨ w + t.wordBytes ≤ addr) :
    loadWord t.wordBits (t.mem next) t.wordBytes addr =
      loadWord t.wordBits (t.mem state) t.wordBytes addr :=
  loadWord_congr_w writes.regions fun i _ =>
    writes.bytes _ fun w hw => by
      have := apart w hw; omega

/-- A run without jumps is determined by its start. -/
public theorem RunsIn.det {low high low' high' : Nat} {code : List t.Instr} {state one two : t.State}
    (first : t.RunsIn low high code state one) (second : t.RunsIn low' high' code state two) :
    one = two := by
  induction first generalizing two with
  | nil =>
    cases second; rfl
  | cons _ _ _ _ _ _ _ exec _ ih =>
    cases second with
    | cons _ _ _ _ _ _ _ exec' rest =>
      rw [exec] at exec'; cases exec'; exact ih rest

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

/-- **The setup of a system call puts its number and arguments in their registers**, changing
only registers of the save order and scratch registers: the parallel move of
`parallelMove_runs` between the argument registers and the operands' spots, then the number. -/
public theorem SetupFacts.runs {argRegs : List t.Reg} {numReg : t.Reg} {numCode : Nat → List t.Instr}
    (facts : t.SetupFacts argRegs numReg numCode) :
    ∀ (ctx : SelCtx t.Reg) base state (args : List (Lin.Operand (Loc t.Reg))) code vals,
      ctx.frame.wordBytes = t.wordBytes →
        t.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
        t.InBody base ctx.frame.stackBytes state →
        (∀ arg ∈ args, t.OperandOk ctx.frame arg) →
        (args.map ctx.src).mapM (t.srcValue state) = some vals →
        ∃ next,
          t.Straight code state next ∧
            (∃ number rest native,
              vals = number :: rest ∧
                genericCanonical native = some number.toNat ∧
                t.regs next numReg = some (BitVec.ofNat t.wordBits native) ∧
                linuxSyscallArity number.toNat = some rest.length ∧
                ∀ i (h : i < rest.length) (h' : i < argRegs.length),
                  t.regs next argRegs[i] = some rest[i]) ∧
            ∃ regs,
              t.Writes regs [] state next ∧
                ∀ r ∈ regs, r ∈ t.kit.saveOrder ∨ r ∈ t.kit.conv.scratch := by
  intro ctx base state args code vals hwb selected body argsOk held
  obtain ⟨number, srcs, native, argCode, hargs, hnative, arity, moved, rfl⟩ :=
    facts.accepts ctx _ code selected
  obtain ⟨canonical, small⟩ := genericNumber_canonical hnative
  obtain ⟨first, rest, rfl, hfirst, rfl⟩ := List.map_eq_cons_iff.mp hargs
  simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at held
  obtain ⟨_, numberHeld, restVals, restHeld, rfl⟩ := held
  rw [hfirst] at numberHeld; cases numberHeld
  obtain ⟨lengths, each⟩ := mapM_getElem restHeld
  simp only [List.length_map] at lengths arity
  obtain ⟨moved', run, regsHeld, regs, writes, which⟩ :=
    regMoves_run facts.moveLaws facts.alloc ctx hwb body facts.nodup
      (fun r h => (facts.regsOk r h).1) (fun arg h => argsOk arg (List.mem_cons_of_mem _ h)) lengths
      (fun i hi hi' => by
        have := each i (by simpa using hi) hi'; simpa [List.getElem_map] using this)
      moved
  obtain ⟨next, runNum, numHeld⟩ := facts.number native moved'
  have hltNum : number < 2 ^ t.wordBits := by
    have h32 : number < 2 ^ 32 := by
      unfold genericNumber at hnative; split at hnative <;> cases hnative <;> decide
    rcases facts.moveLaws.wordBits_eq with h | h <;> rw [h] <;> omega
  refine
    ⟨next, run.append runNum.straight,
      ⟨_, restVals, native, rfl, by simpa [Nat.mod_eq_of_lt hltNum] using canonical, numHeld, by
        simpa [Nat.mod_eq_of_lt hltNum, ← lengths] using arity, fun i h h' => ?_⟩,
      regs ++ [numReg], (writes.trans runNum.writes).mono (fun r h => h) (by simp), fun r hr => ?_⟩
  · rw [runNum.writes.regs _ (by simpa using (facts.regsOk _ (List.getElem_mem h')).2.2)]
    exact regsHeld i h' h
  · rcases List.mem_append.mp hr with hr | hr
    · exact (which r hr).imp_left fun h => (facts.regsOk r h).2.1
    · cases List.mem_singleton.mp hr; exact .inl facts.numSaved

/-! ## The prologue and the epilogue -/

/-- A frame word through a stack pointer at `base` reads the eight bytes at `base` plus its offset,
when they lie below the end of the address space and every byte is defined. -/
public theorem spotValue_slot_at {state : t.State} {base : BitVec t.wordBits}
    (held : t.regs state t.sp = some base) (defined : ∀ a, t.undef state a = false) {offset : Nat}
    (fits : base.toNat + offset < 2 ^ t.wordBits) :
    t.spotValue state (.slot offset) =
      loadWord t.wordBits (t.mem state) t.wordBytes (base.toNat + offset) := by
  simp only [spotValue, held, Option.bind_some, wordAt, wordAt_addr base fits]
  simp [load8, anyUndef, defined]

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
  /-- store a register to a frame word, and load it back -/
  store : t.Reg → Nat → List t.Instr
  load : t.Reg → Nat → List t.Instr

/-- An entry the head of the prologue runs from: the stack pointer at `top`, a multiple of 16 with
the frame below it writable, every byte defined, and the frame pointer, the return address and
the registers to save, which are callee-saved, holding values. This is proof-only evidence. -/
private structure EnterFrom (code : t.FrameCode) (frame : Frame t.Reg) (top : Nat) (state : t.State) :
    Prop where
  sp : t.regs state t.sp = some (BitVec.ofNat t.wordBits top)
  fits : frame.stackBytes ≤ top ∧ top < 2 ^ t.wordBits
  aligned : top % 16 = 0
  writable : (t.mem state).writable (top - frame.stackBytes) frame.stackBytes = true
  defined : ∀ a, t.undef state a = false
  held :
    ∀ r ∈ t.fp :: code.ra :: frame.savedRegs,
      r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs state r).isSome
  saved : ∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved

/-- What a target's frame code does, as the proofs of `enter_runs` and `leave_runs` need it. This
is proof-only evidence. -/
public structure FrameCode.Facts (code : t.FrameCode) : Prop where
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
  /-- a call leaves the return address in `ra` -/
  retBytes : t.retBytes = 0
  retAt : ∀ state a, t.retAt state a → t.regs state code.ra = some a
  retAt_of : ∀ state next a, t.retAt state a → t.regs next code.ra = some a → t.retAt next a
  /-- the scratch registers are scratch and `ra` is reserved; the frame pointer, `ra` and the
  callee-saved registers are neither `sp` nor scratch, and a callee-saved register is neither of
  the first two -/
  scratch : ∀ r ∈ code.scratch, r ∈ t.kit.conv.scratch
  raReserved : code.ra ∈ t.kit.conv.reserved
  kept : ∀ r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved, r ≠ t.sp ∧ r ∉ code.scratch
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
  /-- one of those registers goes to a frame word, and back -/
  store :
    ∀ base size state r offset value,
      t.InBody base size state →
        offset + t.wordBytes ≤ size →
        t.regs state r = some value →
        r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved →
        ∃ next,
          t.Runs (code.store r offset) code.scratch [base.toNat + offset] state next ∧
            t.spotValue next (.slot offset) = some value
  load :
    ∀ base size state r offset value,
      t.InBody base size state →
        t.spotValue state (.slot offset) = some value →
        r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved →
        ∃ next,
          t.Runs (code.load r offset) (code.scratch ++ [r]) [] state next ∧
            t.regs next r = some value

namespace FrameCode.Facts

variable {code : t.FrameCode}

/-- **The saves store each register at its word**, from the word of index `k`, the values the
registers hold at `entry`. -/
public theorem saves (facts : code.Facts) {base : BitVec t.wordBits} {size offset : Nat}
    (entry : t.State) :
    ∀ (regs : List t.Reg) (k : Nat) (state : t.State),
      t.InBody base size state →
        offset + t.wordBytes * (k + regs.length) ≤ size →
        (∀ r ∈ regs, r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs entry r).isSome) →
        (∀ r ∈ regs, t.regs state r = t.regs entry r) →
        ∃ next,
          t.Straight ((regs.zipIdx k).flatMap fun (r, i) => code.store r (offset + t.wordBytes * i))
              state next ∧
            (∃ words,
              t.Writes code.scratch words state next ∧
                ∀ w ∈ words,
                  base.toNat + offset + t.wordBytes * k ≤ w ∧
                    w + t.wordBytes ≤ base.toNat + offset + t.wordBytes * (k + regs.length)) ∧
            ∀ j (h : j < regs.length),
              loadWord t.wordBits (t.mem next) t.wordBytes
                  (base.toNat + (offset + t.wordBytes * (k + j))) =
                t.regs entry regs[j]
  | [], k, state, _, _, _, _ =>
    ⟨state, .nil _, ⟨[], (Writes.refl state).mono (by simp) (by simp), by simp⟩, by simp⟩
  | r :: rest, k, state, body, fits, ok, same => by
    simp only [List.length_cons] at fits
    obtain ⟨value, holds⟩ := Option.isSome_iff_exists.mp (ok r (List.mem_cons_self ..)).2
    have := body.noWrap
    have hmul :
      offset + t.wordBytes * k + t.wordBytes ≤ offset + t.wordBytes * (k + (rest.length + 1)) := by
      have := Nat.mul_le_mul_left t.wordBytes (show k + 1 ≤ k + (rest.length + 1) by omega)
      rw [Nat.mul_add_one] at this; omega
    obtain ⟨stored, store, at_⟩ :=
      facts.store _ _ _ _ (offset + t.wordBytes * k) value body (by omega)
        ((same r (List.mem_cons_self ..)).trans holds) (ok r (List.mem_cons_self ..)).1
    have bodyStored := body.of_writes store.writes store.straight.sp
    have hkl : t.wordBytes * (k + 1 + rest.length) = t.wordBytes * (k + (rest.length + 1)) := by
      rw [show k + 1 + rest.length = k + (rest.length + 1) by omega]
    obtain ⟨next, run, ⟨words, writes, within⟩, values⟩ :=
      saves facts (offset := offset) entry rest (k + 1) stored bodyStored
        (by
          rw [hkl]; omega)
        (fun r' h => ok r' (List.mem_cons_of_mem _ h)) fun r' h =>
        (store.writes.regs r' (facts.kept r' (ok r' (List.mem_cons_of_mem _ h)).1).2).trans
          (same r' (List.mem_cons_of_mem _ h))
    refine
      ⟨next, store.straight.append run,
        ⟨_, (store.writes.trans writes).mono (by simp) (fun _ h => h), fun w hw => by
          simp only [List.length_cons] at *; rcases List.mem_append.mp hw with hw | hw
          · simp at hw; omega
          · have := within w hw
            have hstep : t.wordBytes * k + t.wordBytes ≤ t.wordBytes * (k + 1) := by
              simp [Nat.mul_add_one]
            omega⟩,
        fun j h => ?_⟩
    cases j with
    | zero =>
      rw [loadWord_kept writes fun w hw => by
          have := within w hw
          have hstep : t.wordBytes * k + t.wordBytes ≤ t.wordBytes * (k + 1) := by
            simp [Nat.mul_add_one]
          simp only [Nat.add_zero] at *; omega]
      rw [spotValue_slot_at bodyStored.sp bodyStored.defined (by omega)] at at_
      simpa [holds] using at_
    | succ j =>
      rw [show k + (j + 1) = k + 1 + j by omega]; exact values j (by simpa using h)

/-- **The restores give each register the value its word holds**, from the word of index `k`. -/
public theorem restores (facts : code.Facts) {base : BitVec t.wordBits} {size offset : Nat}
    (entry : t.State) :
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
      restores facts entry rest (k + 1) loaded (body.of_writes load.writes load.straight.sp)
        (fun r' h => ok r' (List.mem_cons_of_mem _ h)) fun j h => by
        rw [load.writes.slot_apart (load.straight.sp.trans body.sp) body.sp body.defined (by simp),
          show k + 1 + j = k + (j + 1) by omega]
        exact
          holds (j + 1)
            (by
              simp; omega)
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

/-- What the head of the prologue leaves from an entry with `sp` at `top`: it writes `sp`, the frame
pointer, scratch registers and words of the saved area, and the words of the record and of the
saved area hold their registers' values at entry, at the addresses `saves` gives them. This is
proof-only evidence. -/
private structure Headed (code : t.FrameCode) (frame : Frame t.Reg) (top : Nat) (entry headed : t.State) :
    Prop where
  writes :
    ∃ words,
      t.Writes (t.sp :: t.fp :: code.scratch) words entry headed ∧
        ∀ w ∈ words, top - frame.stackBytes + frame.bodyBytes ≤ w ∧ w + t.wordBytes ≤ top
  sp : t.regs headed t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes))
  fp : (t.regs headed t.fp).isSome
  record :
    ∀ j (h : j < [t.fp, code.ra].length),
      loadWord t.wordBits (t.mem headed) t.wordBytes
          ((BitVec.ofNat t.wordBits (top - 16)).toNat + (0 + t.wordBytes * (0 + j))) =
        t.regs entry [t.fp, code.ra][j]
  saved :
    ∀ j (h : j < frame.savedRegs.length),
      loadWord t.wordBits (t.mem headed) t.wordBytes
          ((BitVec.ofNat t.wordBits (top - frame.stackBytes)).toNat +
            (frame.bodyBytes + t.wordBytes * (0 + j))) =
        t.regs entry frame.savedRegs[j]

private theorem inBody_sub {s entry : t.State} {top k size : Nat}
    (sp : t.regs s t.sp = some (BitVec.ofNat t.wordBits (top - k))) (lt : top < 2 ^ t.wordBits)
    (aligned : (top - k) % 16 = 0) (regions : (t.mem s).regions = (t.mem entry).regions)
    (writable : (t.mem entry).writable (top - k) size = true) (fit : top - k + size ≤ top)
    (defined : ∀ a, t.undef s a = false) : t.InBody (BitVec.ofNat t.wordBits (top - k)) size s :=
  have h := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - k) (by omega)
  ⟨sp, by
    rw [h]; exact aligned, by
    rw [h, (access_of_regions regions _ _).2]; exact writable, by
    rw [h]; omega, defined⟩

private theorem straight_runsIn {code : List t.Instr} {s next : t.State} {low top k : Nat}
    (run : t.Straight code s next) (sp : t.regs s t.sp = some (BitVec.ofNat t.wordBits (top - k)))
    (lt : top < 2 ^ t.wordBits) (lo : low ≤ top - k) (hi : top - k ≤ top) :
    t.RunsIn low top code s next :=
  have h := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - k) (by omega)
  run.runsIn
    ⟨_, sp, by
      rw [h]; exact lo, by
      rw [h]; exact hi⟩

/-- **The head of the prologue runs** within the frame and leaves what `Headed` says: `sp` moved
down to the record, the frame pointer and `ra` saved there, the frame pointer set, `sp` moved down
to the body, and the registers saved. -/
private theorem enter_core (facts : code.Facts) {frame : Frame t.Reg} {top : Nat} {entry : t.State}
    (hwb : frame.wordBytes = t.wordBytes) (start : EnterFrom code frame top entry) :
    ∃ headed,
      t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) entry headed ∧
        Headed code frame top entry headed := by
  have size : frame.stackBytes = frame.bodyBytes + t.wordBytes * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, hwb]
  have := frame.stackBytes_aligned
  have := start.aligned
  have hwb8 : t.wordBytes ≤ 8 := facts.wordBytes_le
  have h2w : 0 + t.wordBytes * (0 + 2) ≤ 16 := by omega
  obtain ⟨fits, noWrap⟩ := start.fits
  have record := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - 16) (by omega)
  have low := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - frame.stackBytes) (by omega)
  have keep := fun r h => facts.kept r (start.held r h).1
  obtain ⟨pushed, push, pushWrites, spPushed⟩ :=
    facts.moveSp true (top - 16) 16 entry (by omega)
      (by simpa [show top - 16 + 16 = top by omega] using start.sp)
  simp only [↓reduceIte] at spPushed
  obtain ⟨recorded, saveRecord, ⟨recordWords, recordWrites, recordWithin⟩, recordValues⟩ :=
    facts.saves (size := 16) (offset := 0) entry [t.fp, code.ra] 0 pushed
      (inBody_sub spPushed noWrap (by omega) pushWrites.regions
        (writable_sub start.writable (by omega) (by omega)) (by omega)
        (pushWrites.defined start.defined))
      (by simpa using h2w) (fun r h => start.held r (List.subset_append_left _ _ h)) fun r h =>
      pushWrites.regs r (by simp [keep r (List.subset_append_left _ _ h)])
  have spRecorded := saveRecord.sp.trans spPushed
  obtain ⟨set, setFp, fpSet⟩ := facts.setFp recorded _ spRecorded
  obtain ⟨moved, move, moveWrites, spMoved⟩ :=
    facts.moveSp true (top - frame.stackBytes)
      (frame.bodyBytes + t.wordBytes * frame.savedRegs.length) set (by omega)
      (by
        simp only [↓reduceIte,
          show
              top - frame.stackBytes + (frame.bodyBytes + t.wordBytes * frame.savedRegs.length) =
                top - 16
              by omega]
        exact setFp.straight.sp.trans spRecorded)
  simp only [↓reduceIte] at spMoved
  have toMoved := ((pushWrites.trans recordWrites).trans setFp.writes).trans moveWrites
  obtain ⟨headed, saves, ⟨words, savesWrites, within⟩, values⟩ :=
    facts.saves (size := frame.stackBytes) (offset := frame.bodyBytes) entry frame.savedRegs 0 moved
      (inBody_sub spMoved noWrap (by omega) toMoved.regions start.writable (by omega)
        (toMoved.defined start.defined))
      (by
        simp only [Nat.zero_add]; omega)
      (fun r h => start.held r (by simp [h])) fun r h =>
      toMoved.regs r (by simp [keep r (by simp [h]), (facts.callee r (start.saved r h)).1])
  have h16 : top - frame.stackBytes ≤ top - 16 := by omega
  refine
    ⟨headed, ?_,
      ⟨_,
        (toMoved.trans savesWrites).mono
          (fun r hr => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            by_cases hsp : r = t.sp; · exact .inl hsp
            by_cases hfp : r = t.fp; · exact .inr (.inl hfp)
            exact .inr (.inr (by simpa [hsp, hfp] using hr)))
          (fun _ h => h),
        fun w hw => ?_⟩,
      saves.sp.trans spMoved, savesWrites.defRegs _ (moveWrites.defRegs _ fpSet), fun j h => ?_,
      values⟩
  · rw [facts.enter frame hwb]
    exact
      ((((push.widen h16 (by omega)).append
                    (straight_runsIn saveRecord spPushed noWrap h16 (Nat.sub_le _ _))).append
                (straight_runsIn setFp.straight spRecorded noWrap h16 (Nat.sub_le _ _))).append
            (move.widen (Nat.le_refl _) (by omega))).append
        (straight_runsIn saves spMoved noWrap (Nat.le_refl _) (Nat.sub_le _ _))
  · rcases List.mem_append.mp (by simpa using hw) with hw | hw
    · have := recordWithin w hw; simp only [record, List.length_cons, List.length_nil] at this;
      omega
    · have := within w hw; rw [low] at this; simp only [Nat.zero_add] at this; omega
  · rw [← recordValues j h]
    exact
      loadWord_kept ((setFp.writes.trans moveWrites).trans savesWrites) fun w hw => by
        have := within w (by simpa using hw); rw [low] at this; rw [record]
        simp only [Nat.zero_add, List.length_cons, List.length_nil] at h this ⊢
        have hle : t.wordBytes * j + t.wordBytes ≤ t.wordBytes * 2 := by
          have := Nat.mul_le_mul_left t.wordBytes (show j + 1 ≤ 2 by omega)
          rwa [Nat.mul_add_one] at this
        omega

/-- The frame pointer, `ra` and the registers to save, from the hypotheses of `enter_runs`, are
registers the frame code saves, and they hold values. -/
private theorem held_of (facts : code.Facts) {frame : Frame t.Reg} {state : t.State}
    {retAddr : BitVec t.wordBits} (retAt : t.retAt state retAddr)
    (kept : ∀ r ∈ t.keptRegs, (t.regs state r).isSome)
    (saved : ∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved) :
    ∀ r ∈ t.fp :: code.ra :: frame.savedRegs,
      r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs state r).isSome := by
  simp only [List.mem_cons]
  rintro r (rfl | rfl | h)
  · exact ⟨.inl rfl, kept _ (List.mem_cons_self ..)⟩
  · simp [facts.retAt _ _ retAt]
  · exact ⟨.inr (.inr (saved r h)), kept r (List.mem_cons_of_mem _ (saved r h))⟩

/-- **The head of the prologue moves `sp` to the body's**, writes only the saved area at the top of
the frame, and changes no register but `sp`, the frame pointer and scratch registers: `enter_core`
from the entry the hypotheses describe. -/
public theorem enter_runs (facts : code.Facts) :
    ∀ (frame : Frame t.Reg) state (top : Nat) (retAddr : BitVec t.wordBits),
      frame.wordBytes = t.wordBytes →
        t.regs state t.sp = some (BitVec.ofNat t.wordBits (top - t.retBytes)) →
        t.retAt state retAddr →
        top < 2 ^ t.wordBits →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        (t.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, t.undef state a = false) →
        (∀ r ∈ t.keptRegs, (t.regs state r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved) →
        ∃ next,
          t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) state next ∧
            t.regs next t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes)) ∧
            (t.regs next t.fp).isSome ∧
            (∀ r, r ≠ t.sp → r ≠ t.fp → r ∉ t.kit.conv.scratch → t.regs next r = t.regs state r) ∧
            (∀ r, (t.regs state r).isSome → (t.regs next r).isSome) ∧
            (∀ a,
              inRange (top - frame.stackBytes + frame.bodyBytes)
                    (frame.stackBytes - frame.bodyBytes) a =
                  false →
                (t.mem next).bytes a = (t.mem state).bytes a) ∧
            (t.mem next).regions = (t.mem state).regions ∧
            (∀ a, t.undef next a = false) ∧
            t.world next = t.world state ∧ t.exitStatus next = t.exitStatus state := by
  intro frame state top retAddr hwb sp retAt noWrap fits aligned writable defined kept saved
  rw [facts.retBytes, Nat.sub_zero] at sp
  obtain ⟨next, run, ⟨words, writes, within⟩, spNext, fpNext, -⟩ :=
    facts.enter_core hwb
      ⟨sp, ⟨fits, noWrap⟩, aligned, writable, defined, facts.held_of retAt kept saved, saved⟩
  refine
    ⟨next, run, spNext, fpNext, fun r notSp notFp notScratch => writes.regs r ?_, writes.defRegs,
      fun a outside => writes.bytes a fun w hw => ?_, writes.regions, writes.defined defined,
      writes.world, writes.exitStatus⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨notSp, notFp, fun h => notScratch (facts.scratch r h)⟩
  · have := within w hw
    have := (dataOffset_le frame).2
    simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at outside
    omega

/-- **The epilogue but its return gives the frame pointer and the saved registers their values at
entry back**, moves `sp` to the caller's and writes no memory, from a state whose saved area holds
what the head of the prologue left there, which `enter_core` describes since a run is determined
by its start. It restores the registers, moves `sp` up to the record, restores the frame pointer
and `ra` from it and moves `sp` past it. -/
public theorem leave_runs (facts : code.Facts) :
    ∀ (frame : Frame t.Reg) entry headed state (top : Nat) (retAddr : BitVec t.wordBits),
      frame.wordBytes = t.wordBytes →
        t.regs entry t.sp = some (BitVec.ofNat t.wordBits (top - t.retBytes)) →
        top < 2 ^ t.wordBits →
        frame.stackBytes ≤ top →
        top % 16 = 0 →
        (t.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
        (∀ a, t.undef entry a = false) →
        (∀ r ∈ t.keptRegs, (t.regs entry r).isSome) →
        (∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved) →
        t.retAt entry retAddr →
        t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) entry headed →
        t.regs state t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes)) →
        (∀ a,
          inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
                a =
              true →
            (t.mem state).bytes a = (t.mem headed).bytes a) →
        (t.mem state).regions = (t.mem entry).regions →
        (∀ a, t.undef state a = false) →
        ∃ next,
          t.RunsIn (top - frame.stackBytes) top (t.kit.leave frame) state next ∧
            t.regs next t.sp = some (BitVec.ofNat t.wordBits (top - t.retBytes)) ∧
            t.retAt next retAddr ∧
            (∀ r ∈ t.fp :: frame.savedRegs, t.regs next r = t.regs entry r) ∧
            (∀ r,
              r ≠ t.sp →
                r ∉ t.fp :: frame.savedRegs →
                r ∉ t.kit.conv.scratch → r ∉ t.kit.conv.reserved → t.regs next r = t.regs state r) ∧
            t.mem next = t.mem state ∧
            (∀ a, t.undef next a = false) ∧
            t.world next = t.world state ∧ t.exitStatus next = t.exitStatus state := by
  intro frame entry headed state top retAddr hwb spEntry noWrap fits aligned writable defined kept
    saved retAt ran spState area regions stateDefined
  rw [facts.retBytes, Nat.sub_zero] at spEntry ⊢
  have held := facts.held_of retAt kept saved
  obtain ⟨headed', run, head⟩ :=
    facts.enter_core (code := code) hwb
      ⟨spEntry, ⟨fits, noWrap⟩, aligned, writable, defined, held, saved⟩
  obtain rfl := RunsIn.det ran run
  obtain ⟨_, headWrites, -⟩ := head.writes
  have size : frame.stackBytes = frame.bodyBytes + t.wordBytes * frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, hwb]
  have := frame.stackBytes_aligned
  have low := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - frame.stackBytes) (by omega)
  have record := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - 16) (by omega)
  -- each word of the saved area reads in `state` as at the end of the head of the prologue
  have word :
    ∀ a,
      top - frame.stackBytes + frame.bodyBytes ≤ a →
        a + t.wordBytes ≤ top →
        loadWord t.wordBits (t.mem state) t.wordBytes a =
          loadWord t.wordBits (t.mem headed) t.wordBytes a :=
    fun a lo hi =>
    loadWord_congr_w (regions.trans headWrites.regions.symm) fun i lt =>
      area _
        (by
          simp [inRange]; omega)
  have body := inBody_sub spState noWrap (by omega) regions writable (by omega) stateDefined
  -- the saved registers, `sp` up to the record, the record, and `sp` past it
  obtain ⟨restored, restores, restoredHeld⟩ :=
    facts.restores (offset := frame.bodyBytes) entry frame.savedRegs 0 state body
      (fun r h => held r (by simp [h])) fun j h => by
      have hj : t.wordBytes * (0 + j) + t.wordBytes ≤ t.wordBytes * frame.savedRegs.length := by
        have := Nat.mul_le_mul_left t.wordBytes (show 0 + j + 1 ≤ frame.savedRegs.length by omega)
        rwa [Nat.mul_add_one] at this
      rw [spotValue_slot_at spState stateDefined
          (by
            rw [low]; omega),
        word _
          (by
            rw [low]; omega)
          (by
            rw [low]; omega)]
      exact head.saved j h
  obtain ⟨moved, move, moveWrites, spMoved⟩ :=
    facts.moveSp false (top - frame.stackBytes)
      (frame.bodyBytes + t.wordBytes * frame.savedRegs.length) restored (by omega)
      (by simpa using restores.straight.sp.trans spState)
  simp only [Bool.false_eq_true, ↓reduceIte,
    show
        top - frame.stackBytes + (frame.bodyBytes + t.wordBytes * frame.savedRegs.length) = top - 16
        by omega] at spMoved move
  have toMoved := restores.writes.trans moveWrites
  have bodyMoved :=
    inBody_sub (size := 16) spMoved noWrap (by omega) (toMoved.regions.trans regions)
      (writable_sub writable (by omega) (by omega)) (by omega) (toMoved.defined stateDefined)
  have hwb8 : t.wordBytes ≤ 8 := facts.wordBytes_le
  obtain ⟨popped, pop, poppedHeld⟩ :=
    facts.restores (offset := 0) entry [t.fp, code.ra] 0 moved bodyMoved
      (fun r h => held r (List.subset_append_left _ _ h)) fun j h => by
      simp only [List.length_cons, List.length_nil] at h
      have hj : t.wordBytes * (0 + j) + t.wordBytes ≤ 16 := by
        have := Nat.mul_le_mul_left t.wordBytes (show 0 + j + 1 ≤ 2 by omega)
        rw [Nat.mul_add_one] at this; exact Nat.le_trans this (by omega)
      rw [spotValue_slot_at spMoved bodyMoved.defined
          (by
            rw [record]; omega),
        toMoved.mem_eq,
        word _
          (by
            rw [record]; omega)
          (by
            rw [record]; omega)]
      exact head.record j (by simpa using h)
  obtain ⟨final, up, upWrites, spFinal⟩ :=
    facts.moveSp false (top - 16) 16 popped (by omega)
      (by simpa using pop.straight.sp.trans spMoved)
  simp only [Bool.false_eq_true, ↓reduceIte, show top - 16 + 16 = top by omega] at spFinal up
  have writes := (toMoved.trans pop.writes).trans upWrites
  have back : ∀ r ∈ t.fp :: code.ra :: frame.savedRegs, t.regs final r = t.regs entry r :=
    fun r h => by
    have keep := facts.kept r (held r h).1
    rw [upWrites.regs r (by simp [keep])]
    by_cases hs : r ∈ frame.savedRegs
    · have callee := facts.callee r (saved r hs)
      rw [pop.writes.regs r (by simp [keep, callee]), moveWrites.regs r (by simp [keep]),
        restoredHeld r hs]
    · exact poppedHeld r (by simpa [hs] using h)
  refine
    ⟨final, ?_, spFinal,
      facts.retAt_of _ _ _ retAt ((back _ (by simp)).trans (facts.retAt _ _ retAt)), fun r hr =>
      back r
        (by
          simp only [List.mem_cons] at hr ⊢; rcases hr with rfl | hr; exact .inl rfl;
          exact .inr (.inr hr)),
      fun r notSp notSaved notScratch notReserved =>
      writes.regs r
        (by
          have ns : r ∉ code.scratch := fun h => notScratch (facts.scratch r h)
          simp only [List.mem_cons, not_or] at notSaved
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact
            ⟨⟨⟨⟨notSaved.2, ns⟩, ⟨notSp, ns⟩⟩,
                ⟨⟨notSaved.1, fun e => notReserved (e ▸ facts.raReserved)⟩, ns⟩⟩,
              ⟨notSp, ns⟩⟩),
      writes.mem_eq, writes.defined stateDefined, writes.world, writes.exitStatus⟩
  rw [facts.leave frame hwb]
  have h16 : top - frame.stackBytes ≤ top - 16 := by omega
  exact
    ((straight_runsIn restores.straight spState noWrap (Nat.le_refl _) (Nat.sub_le _ _)).append
          (move.widen (Nat.le_refl _) (by omega))).append
      ((straight_runsIn pop.straight spMoved noWrap h16 (Nat.sub_le _ _)).append
        (up.widen h16 (by omega)))

end FrameCode.Facts

end SelTarget

end Millipede.Backend
