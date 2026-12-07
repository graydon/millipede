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
-/

@[expose] public section

namespace Millipede.Backend

/-- Bytes that hold the little-endian bytes of a number read back as the number truncated to
them. -/
theorem readNat_of_bytes (mem : Memory) (addr count value : Nat)
    (holds : ∀ i, i < count → mem.bytes (addr + i) = UInt8.ofNat (value / 256 ^ i)) :
    mem.readNat addr count = value % 256 ^ count := by
  induction count generalizing addr value with
  | zero => simp [Memory.readNat, Nat.mod_one]
  | succ count ih =>
    rw [SelTarget.readNat_succ, ih (addr + 1) (value / 256) (fun i lt => by
        have := holds (i + 1) (by omega)
        rw [Nat.add_assoc, Nat.add_comm 1 i, this, Nat.pow_succ', Nat.div_div_eq_div_mul]),
      show mem.bytes addr = _ from holds 0 (by omega), Nat.pow_succ', Nat.mod_mul]
    simp
    omega

/-- A word written to memory that may be written reads back. -/
theorem loadWord_writeNat {mem : Memory} {addr : Nat} (writable : mem.writable addr 8 = true)
    (value : BitVec 64) : loadWord 64 (mem.writeNat addr 8 value.toNat) 8 addr = some value := by
  have read : (mem.writeNat addr 8 value.toNat).readNat addr 8 = value.toNat := by
    rw [readNat_of_bytes _ addr 8 value.toNat fun i lt => by rw [SelTarget.writeNat_bytes]; simp [lt]]
    exact Nat.mod_eq_of_lt (by have := value.isLt; simpa using this)
  have readable := (SelTarget.access_of_regions (mem := mem) (mem' := mem.writeNat addr 8 value.toNat)
    rfl addr 8).1
  simp [loadWord, readable, Memory.readable_of_writable writable, read]

/-- A word read depends only on the regions and its eight bytes. -/
theorem loadWord_congr {mem mem' : Memory} {addr : Nat} (regions : mem'.regions = mem.regions)
    (bytes : ∀ i, i < 8 → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    loadWord 64 mem' 8 addr = loadWord 64 mem 8 addr := by
  simp [loadWord, (SelTarget.access_of_regions regions _ _).1, SelTarget.readNat_congr bytes]

/-- A `mapM` that succeeds gives each element's image. -/
theorem mapM_getElem {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → xs.length = ys.length ∧
      ∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = some ys[i]
  | [], ys, h => by simp at h; subst h; simp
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
theorem genericNumber_canonical {number native : Nat} (h : genericNumber number = some native) :
    genericCanonical native = some number ∧ number < 2 ^ 64 := by
  unfold genericNumber at h; split at h <;> cases h <;> decide

namespace SelTarget

open Millipede.Lin (Loc)

variable {t : SelTarget}

/-- Straight code from `state` to `next` that writes the registers `regs` and the words at
`words`. This is proof-only evidence. -/
structure Runs (t : SelTarget) (code : List t.Instr) (regs : List t.Reg) (words : List Nat)
    (state next : t.State) : Prop where
  /-- the code runs straight -/
  straight : t.Straight code state next
  /-- and writes only those registers and words -/
  writes : t.Writes regs words state next

/-- No code writes nothing. -/
theorem Runs.nil {regs : List t.Reg} {words : List Nat} (state : t.State) :
    t.Runs [] regs words state state :=
  ⟨.nil _, (Writes.refl state).mono (by simp) (by simp)⟩

/-- Two runs one after the other write what each writes. -/
theorem Runs.append {first second : List t.Instr} {regs regs' : List t.Reg}
    {words words' : List Nat} {state middle next : t.State} (one : t.Runs first regs words state middle)
    (two : t.Runs second regs' words' middle next) :
    t.Runs (first ++ second) (regs ++ regs') (words ++ words') state next :=
  ⟨one.straight.append two.straight, one.writes.trans two.writes⟩

/-- A run may be said to write more. -/
theorem Runs.mono {code : List t.Instr} {regs regs' : List t.Reg} {words words' : List Nat}
    {state next : t.State} (run : t.Runs code regs words state next)
    (subRegs : ∀ r ∈ regs, r ∈ regs') (subWords : ∀ w ∈ words, w ∈ words') :
    t.Runs code regs' words' state next :=
  ⟨run.straight, run.writes.mono subRegs subWords⟩

/-- A word apart from every word code writes reads as before. -/
theorem loadWord_kept {regs : List t.Reg} {words : List Nat} {state next : t.State}
    (writes : t.Writes regs words state next) {addr : Nat}
    (apart : ∀ w ∈ words, addr + 8 ≤ w ∨ w + 8 ≤ addr) :
    loadWord 64 (t.mem next) 8 addr = loadWord 64 (t.mem state) 8 addr :=
  loadWord_congr writes.regions fun i _ => writes.bytes _ fun w hw => by
    have := apart w hw; omega

/-- A run without jumps is determined by its start. -/
theorem RunsIn.det {low high low' high' : Nat} {code : List t.Instr} {state one two : t.State}
    (first : t.RunsIn low high code state one) (second : t.RunsIn low' high' code state two) :
    one = two := by
  induction first generalizing two with
  | nil => cases second; rfl
  | cons _ _ _ _ _ _ _ exec _ ih =>
    cases second with
    | cons _ _ _ _ _ _ _ exec' rest => rw [exec] at exec'; cases exec'; exact ih rest

/-- A source that holds a word evaluates to it in the store of the state's words. -/
theorem eval_store {state : t.State} {src : Src (Spot t.Reg)} {value : BitVec 64}
    (h : t.srcValue state src = some value) :
    src.eval (fun s => (t.spotValue state s).getD 0) = value := by
  rcases src with s | v
  · exact congrArg (·.getD 0) h
  · exact Option.some.inj h

/-! ## The setup of a system call -/

/-- What the setup of a system call needs of a target: it is the parallel move of the arguments to
`argRegs`, allocatable registers a system call saves, and then `numCode`, which puts the number
in `numReg`. This is proof-only evidence. -/
structure SetupFacts (t : SelTarget) (argRegs : List t.Reg) (numReg : t.Reg)
    (numCode : Nat → List t.Instr) : Prop where
  /-- the moves run -/
  moveLaws : t.MoveLaws
  /-- what the setup accepts: a number the model supports and as many arguments as it takes -/
  accepts : ∀ ctx args code, t.kit.syscallSetup ctx args = .ok code →
    ∃ number rest native argCode, args = .imm number :: rest ∧
      genericNumber number = some native ∧ linuxSyscallArity number = some rest.length ∧
      t.kit.parallelMove t.kit.temp (regMoves argRegs rest) = .ok argCode ∧
      code = argCode ++ numCode native
  /-- the number goes to its register -/
  number : ∀ native state, ∃ next, t.Runs (numCode native) [numReg] [] state next ∧
    t.regs next numReg = some (BitVec.ofNat 64 native)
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
theorem SetupFacts.runs {argRegs : List t.Reg} {numReg : t.Reg} {numCode : Nat → List t.Instr}
    (facts : t.SetupFacts argRegs numReg numCode) :
    ∀ (ctx : SelCtx t.Reg) base state (args : List (Lin.Operand (Loc t.Reg))) code vals,
    t.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
    t.InBody base ctx.frame.stackBytes state → (∀ arg ∈ args, t.OperandOk ctx.frame arg) →
    (args.map ctx.src).mapM (t.srcValue state) = some vals →
    ∃ next, t.Straight code state next ∧
      (∃ number rest native, vals = number :: rest ∧ genericCanonical native = some number.toNat ∧
        t.regs next numReg = some (BitVec.ofNat 64 native) ∧
        linuxSyscallArity number.toNat = some rest.length ∧
        ∀ i (h : i < rest.length) (h' : i < argRegs.length), t.regs next argRegs[i] = some rest[i]) ∧
      ∃ regs, t.Writes regs [] state next ∧
        ∀ r ∈ regs, r ∈ t.kit.saveOrder ∨ r ∈ t.kit.conv.scratch := by
  intro ctx base state args code vals selected body argsOk held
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
  -- the parallel move, between the argument registers and the operands' spots
  let known : List (Spot t.Reg) := rest.flatMap fun | .loc l => [ctx.spot l] | .imm _ => []
  have knownLoc : ∀ s ∈ known, ∃ l, Lin.Operand.loc l ∈ rest ∧ s = ctx.spot l := fun s hs => by
    obtain ⟨arg, harg, hs⟩ := List.mem_flatMap.mp hs
    rcases arg with l | _ <;> simp at hs
    exact ⟨l, harg, hs⟩
  have argOk := fun i (h : i < argRegs.length) => facts.regsOk _ (List.getElem_mem h)
  let store : Spot t.Reg → BitVec 64 := fun s => (t.spotValue state s).getD 0
  obtain ⟨moved', run, done⟩ := parallelMove_runs facts.moveLaws
    { base, size := ctx.frame.stackBytes, known
      spots := .reg t.kit.temp :: (argRegs.map .reg ++ known) } (regMoves argRegs (rest.map ctx.src))
    { tempIn := List.mem_cons_self ..
      distinct := regMoves_nodup facts.nodup _
      noTemp := fun m hm e => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves hm
        exact facts.alloc _ (argOk i h).1 (Spot.reg.inj e ▸ facts.moveLaws.temp_scratch)
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves hm
        simp only [List.getElem_map] at hs
        have h' : i < rest.length := by simpa using h'
        cases hv : rest[i] with
        | loc l =>
          simp only [hv, SelCtx.src, Lin.Operand.loc.injEq] at hs; subst hs
          exact List.mem_flatMap.mpr ⟨_, hv ▸ List.getElem_mem h', List.mem_singleton_self _⟩
        | imm _ => simp [hv, SelCtx.src] at hs }
    (store := store)
    { apart := SpotsApart.of_frame body.noWrap (fun r hr => by
          rcases List.mem_cons.mp hr with e | hr
          · exact .inr (Spot.reg.inj e)
          rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e
            exact .inl (facts.alloc _ (facts.regsOk _ hr').1)
          · obtain ⟨l, hl, e⟩ := knownLoc _ hr
            rcases l with r' | n <;> simp [SelCtx.spot] at e; subst e
            exact .inl (facts.alloc _ (argsOk _ (List.mem_cons_of_mem _ hl))))
        (fun o ho => by
          simp only [List.mem_cons, List.mem_append, List.mem_map, reduceCtorEq, and_false,
            exists_false, false_or] at ho
          obtain ⟨l, hl, e⟩ := knownLoc _ ho
          rcases l with r' | n <;> simp [SelCtx.spot] at e; subst e
          have := ctx.frame.spill_below_data n (argsOk _ (List.mem_cons_of_mem _ hl))
          have := dataOffset_le ctx.frame
          simp only [Frame.spillOffset] at *; omega)
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := mem_regMoves hm
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem h)))
      dstOk := fun m hm => by obtain ⟨i, h, h', rfl⟩ := mem_regMoves hm; exact .inl (argOk i h).1
      holds := fun s hs => by
        obtain ⟨l, hl, rfl⟩ := knownLoc s hs
        obtain ⟨i, h, e⟩ := List.getElem_of_mem hl
        have := each i (by simpa using h) (by omega)
        simp only [List.getElem_map, e, SelCtx.src, srcValue] at this
        simp [store, this]
      body }
    moved
  -- then the number
  obtain ⟨next, runNum, numHeld⟩ := facts.number native moved'
  obtain ⟨regs, writes, which⟩ := done.writes
  refine ⟨next, run.append runNum.straight, ⟨_, restVals, native, rfl,
    by simpa [Nat.mod_eq_of_lt small] using canonical, numHeld,
    by simpa [Nat.mod_eq_of_lt small, ← lengths] using arity, fun i h h' => ?dst⟩,
    regs ++ [numReg], (writes.trans runNum.writes).mono (fun r h => h) (fun w hw => ?words),
    fun r hr => ?which⟩
  case dst =>
    rw [runNum.writes.regs _ (by simpa using (argOk i h').2.2)]
    have := done.dsts _ (regMoves_mem argRegs (rest.map ctx.src) i h' (by simp; omega))
    exact this.trans (congrArg some (eval_store (each i (by simp; omega) h)))
  case words =>
    simp [regMoves] at hw
    obtain ⟨_, ⟨_, _, rfl⟩, hw⟩ := hw
    simp [spotWords] at hw
  case which =>
    rcases List.mem_append.mp hr with hr | hr
    · rcases which r hr with h | h
      · simp only [List.flatMap_map, List.mem_flatMap] at h
        obtain ⟨m, hm, hrm⟩ := h
        obtain ⟨i, h, _, rfl⟩ := mem_regMoves hm
        simp only [spotRegs, List.mem_singleton] at hrm; subst hrm
        exact .inl (argOk i h).2.1
      · exact .inr h
    · simp only [List.mem_singleton] at hr; subst hr; exact .inl facts.numSaved

/-! ## The prologue and the epilogue -/

/-- A frame word through a stack pointer at `base` reads the eight bytes at `base` plus its offset,
when they lie below the end of the address space and every byte is defined. -/
theorem spotValue_slot_at {state : t.State} {base : BitVec 64} (held : t.regs state t.sp = some base)
    (defined : ∀ a, t.undef state a = false) {offset : Nat} (fits : base.toNat + offset < 2 ^ 64) :
    t.spotValue state (.slot offset) = loadWord 64 (t.mem state) 8 (base.toNat + offset) := by
  simp only [spotValue, held, Option.bind_some, wordAt, wordAt_addr base fits]
  simp [load8, anyUndef, defined]

/-- The code of a target's frame record, of its moves of the stack pointer and of its saves and
restores of registers, and the registers it uses. This is data. -/
structure FrameCode (t : SelTarget) where
  /-- the register of the return address -/
  ra : t.Reg
  /-- the scratch registers the code may write -/
  scratch : List t.Reg
  /-- push the frame record, and pop it -/
  push : List t.Instr
  pop : List t.Instr
  /-- move the stack pointer down or up by some bytes -/
  moveSp : Bool → Nat → List t.Instr
  /-- store a register to a frame word, and load it back -/
  store : t.Reg → Nat → List t.Instr
  load : t.Reg → Nat → List t.Instr

/-- An entry the head of the prologue runs from: the stack pointer at `top`, a multiple of 16 with
the frame below it writable, every byte defined, and the frame pointer, the return address and
the registers to save, which are callee-saved, holding values. This is proof-only evidence. -/
structure EnterFrom (code : t.FrameCode) (frame : Frame t.Reg) (top : Nat) (state : t.State) :
    Prop where
  sp : t.regs state t.sp = some (BitVec.ofNat 64 top)
  fits : frame.stackBytes ≤ top ∧ top < 2 ^ 64
  aligned : top % 16 = 0
  writable : (t.mem state).writable (top - frame.stackBytes) frame.stackBytes = true
  defined : ∀ a, t.undef state a = false
  held : ∀ r ∈ t.fp :: code.ra :: frame.savedRegs, (t.regs state r).isSome
  saved : ∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved

/-- What a target's frame code does, as the proofs of `enter_runs` and `leave_runs` need it. This
is proof-only evidence. -/
structure FrameCode.Facts (code : t.FrameCode) : Prop where
  /-- the head of the prologue pushes the record, moves `sp` down and saves the registers -/
  enter : ∀ frame : Frame t.Reg, t.kit.enter frame = code.push ++
    code.moveSp true (frame.bodyBytes + 8 * frame.savedRegs.length) ++
    (frame.savedRegs.zipIdx).flatMap fun (r, i) => code.store r (frame.bodyBytes + 8 * i)
  /-- the epilogue but its return loads them back, moves `sp` up and pops the record -/
  leave : ∀ frame : Frame t.Reg, t.kit.leave frame =
    (frame.savedRegs.zipIdx).flatMap (fun (r, i) => code.load r (frame.bodyBytes + 8 * i)) ++
    code.moveSp false (frame.bodyBytes + 8 * frame.savedRegs.length) ++ code.pop
  /-- a call leaves the return address in `ra` -/
  retBytes : t.retBytes = 0
  retAt : ∀ state a, t.retAt state a → t.regs state code.ra = some a
  retAt_of : ∀ state next a, t.retAt state a → t.regs next code.ra = some a → t.retAt next a
  /-- the scratch registers are scratch and `ra` is reserved; a callee-saved register is none of
  `sp`, the frame pointer, `ra` and the scratch registers -/
  scratch : ∀ r ∈ code.scratch, r ∈ t.kit.conv.scratch
  raReserved : code.ra ∈ t.kit.conv.reserved
  fpOk : t.fp ≠ t.sp ∧ t.fp ∉ code.scratch
  callee : ∀ r ∈ t.kit.conv.calleeSaved, r ≠ t.sp ∧ r ≠ t.fp ∧ r ≠ code.ra ∧ r ∉ code.scratch
  /-- pushing the record stores the frame pointer and the return address below `top` -/
  push : ∀ frame top state, EnterFrom code frame top state → ∃ next,
    t.RunsIn (top - frame.stackBytes) top code.push state next ∧
    t.Writes (t.sp :: t.fp :: code.scratch) [top - 16, top - 8] state next ∧
    t.regs next t.sp = some (BitVec.ofNat 64 (top - 16)) ∧ (t.regs next t.fp).isSome ∧
    loadWord 64 (t.mem next) 8 (top - 16) = t.regs state t.fp ∧
    loadWord 64 (t.mem next) 8 (top - 8) = t.regs state code.ra
  /-- popping it loads them back and moves `sp` past it -/
  pop : ∀ top state vfp vra, t.InBody (BitVec.ofNat 64 (top - 16)) 16 state →
    16 ≤ top ∧ top < 2 ^ 64 →
    t.spotValue state (.slot 0) = some vfp → t.spotValue state (.slot 8) = some vra →
    ∃ next, t.RunsIn (top - 16) top code.pop state next ∧
      t.Writes (t.sp :: t.fp :: code.ra :: code.scratch) [] state next ∧
      t.regs next t.sp = some (BitVec.ofNat 64 top) ∧ t.regs next t.fp = some vfp ∧
      t.regs next code.ra = some vra
  /-- `moveSp` moves `sp` between `low` and `low + bytes` -/
  moveSp : ∀ down low bytes state, low + bytes < 2 ^ 64 →
    t.regs state t.sp = some (BitVec.ofNat 64 (if down then low + bytes else low)) →
    ∃ next, t.RunsIn low (low + bytes) (code.moveSp down bytes) state next ∧
      t.Writes (t.sp :: code.scratch) [] state next ∧
      t.regs next t.sp = some (BitVec.ofNat 64 (if down then low else low + bytes))
  /-- a callee-saved register goes to a frame word, and back -/
  store : ∀ base size state r offset value, t.InBody base size state → offset + 8 ≤ size →
    t.regs state r = some value → r ∈ t.kit.conv.calleeSaved →
    ∃ next, t.Runs (code.store r offset) code.scratch [base.toNat + offset] state next ∧
      t.spotValue next (.slot offset) = some value
  load : ∀ base size state r offset value, t.InBody base size state →
    t.spotValue state (.slot offset) = some value → r ∈ t.kit.conv.calleeSaved →
    ∃ next, t.Runs (code.load r offset) (r :: code.scratch) [] state next ∧
      t.regs next r = some value

namespace FrameCode.Facts

variable {code : t.FrameCode}

/-- **The saves store each register at its word**, from the word of index `k`. -/
theorem saves (facts : code.Facts) {base : BitVec 64} {size offset : Nat} :
    ∀ (regs : List t.Reg) (k : Nat) (state : t.State), t.InBody base size state →
    offset + 8 * (k + regs.length) ≤ size →
    (∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved ∧ (t.regs state r).isSome) →
    ∃ next, t.Runs ((regs.zipIdx k).flatMap fun (r, i) => code.store r (offset + 8 * i))
        code.scratch ((List.range regs.length).map fun j => base.toNat + (offset + 8 * (k + j)))
        state next ∧
      ∀ j (h : j < regs.length),
        t.spotValue next (.slot (offset + 8 * (k + j))) = t.regs state regs[j]
  | [], k, state, _, _, _ => ⟨state, .nil state, by simp⟩
  | r :: rest, k, state, body, fits, ok => by
    simp only [List.length_cons] at fits
    obtain ⟨callee, defined⟩ := ok r (List.mem_cons_self ..)
    obtain ⟨value, holds⟩ := Option.isSome_iff_exists.mp defined
    have fit : offset + 8 * k + 8 ≤ size := by rw [Nat.mul_add] at fits; omega
    obtain ⟨stored, store, kept⟩ := facts.store _ _ _ _ (offset + 8 * k) value body fit holds callee
    have bodyStored := body.of_writes store.writes store.straight.sp
    have restKept : ∀ r ∈ rest, t.regs stored r = t.regs state r := fun r' h =>
      store.writes.regs r' (facts.callee r' (ok r' (List.mem_cons_of_mem _ h)).1).2.2.2
    obtain ⟨next, run, values⟩ := saves facts (offset := offset) rest (k + 1) stored bodyStored
      (by omega)
      fun r' h => ⟨(ok r' (List.mem_cons_of_mem _ h)).1, by
        rw [restKept r' h]; exact (ok r' (List.mem_cons_of_mem _ h)).2⟩
    have noWrap := body.noWrap
    have both := (store.append run).mono (regs' := code.scratch) (by simp)
      (words' := (List.range (rest.length + 1)).map fun j => base.toNat + (offset + 8 * (k + j)))
      fun w hw => by
        simp at hw ⊢; rcases hw with rfl | ⟨j, hj, rfl⟩
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨j + 1, by omega, by omega⟩
    refine ⟨next, by simpa using both, fun j h => ?_⟩
    cases j with
    | zero =>
      show t.spotValue next (.slot (offset + 8 * (k + 0))) = t.regs state r
      rw [Nat.add_zero, holds, ← kept]
      refine run.writes.slot_apart (run.straight.sp.trans bodyStored.sp) bodyStored.sp
        bodyStored.defined fun w hw => ?_
      simp at hw; obtain ⟨j, -, rfl⟩ := hw
      rw [wordAt_addr _ (by omega)]; omega
    | succ j =>
      rw [show k + (j + 1) = k + 1 + j by omega, values j (by simpa using h)]
      exact restKept _ (List.getElem_mem _)

/-- **The restores give each register the value its word holds**, from the word of index `k`. -/
theorem restores (facts : code.Facts) {base : BitVec 64} {size offset : Nat} (entry : t.State) :
    ∀ (regs : List t.Reg) (k : Nat) (state : t.State), t.InBody base size state →
    (∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved ∧ (t.regs entry r).isSome) →
    (∀ j (h : j < regs.length),
      t.spotValue state (.slot (offset + 8 * (k + j))) = t.regs entry regs[j]) →
    ∃ next, t.Runs ((regs.zipIdx k).flatMap fun (r, i) => code.load r (offset + 8 * i))
        (regs ++ code.scratch) [] state next ∧ ∀ r ∈ regs, t.regs next r = t.regs entry r
  | [], k, state, _, _, _ => ⟨state, .nil state, by simp⟩
  | r :: rest, k, state, body, ok, holds => by
    obtain ⟨callee, defined⟩ := ok r (List.mem_cons_self ..)
    obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp defined
    obtain ⟨loaded, load, holdsR⟩ := facts.load _ _ _ r (offset + 8 * k) value body
      ((holds 0 (by simp)).trans hvalue) callee
    obtain ⟨next, run, values⟩ := restores facts entry rest (k + 1) loaded
      (body.of_writes load.writes load.straight.sp) (fun r' h => ok r' (List.mem_cons_of_mem _ h))
      fun j h => by
        rw [load.writes.slot_apart (load.straight.sp.trans body.sp) body.sp body.defined (by simp),
          show k + 1 + j = k + (j + 1) by omega]
        exact holds (j + 1) (by simp; omega)
    refine ⟨next, (load.append run).mono (fun x hx => by simp at hx ⊢; grind) (by simp),
      fun r' hr' => ?_⟩
    by_cases inRest : r' ∈ rest
    · exact values r' inRest
    · obtain rfl : r' = r := by simpa [inRest] using hr'
      rw [run.writes.regs _ (by simp [inRest, (facts.callee _ callee).2.2.2]), holdsR, hvalue]

/-- What the head of the prologue leaves from an entry with `sp` at `top`: it writes `sp`, the frame
pointer, scratch registers and words of the saved area, and each word of the saved area holds its
register's value at entry. This is proof-only evidence. -/
structure Headed (code : t.FrameCode) (frame : Frame t.Reg) (top : Nat) (entry headed : t.State) :
    Prop where
  writes : ∃ words, t.Writes (t.sp :: t.fp :: code.scratch) words entry headed ∧
    ∀ w ∈ words, top - frame.stackBytes + frame.bodyBytes ≤ w ∧ w + 8 ≤ top
  sp : t.regs headed t.sp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  fp : (t.regs headed t.fp).isSome
  record : loadWord 64 (t.mem headed) 8 (top - 16) = t.regs entry t.fp ∧
    loadWord 64 (t.mem headed) 8 (top - 8) = t.regs entry code.ra
  saved : ∀ j (h : j < frame.savedRegs.length),
    loadWord 64 (t.mem headed) 8 (top - frame.stackBytes + (frame.bodyBytes + 8 * j)) =
      t.regs entry frame.savedRegs[j]

/-- **The head of the prologue runs** within the frame and leaves what `Headed` says: the record
pushed, `sp` moved down, and the registers saved. -/
theorem enter_core (facts : code.Facts) {frame : Frame t.Reg} {top : Nat} {entry : t.State}
    (start : EnterFrom code frame top entry) :
    ∃ headed, t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) entry headed ∧
      Headed code frame top entry headed := by
  have size : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := rfl
  have := frame.stackBytes_aligned
  have := start.aligned
  obtain ⟨fits, noWrap⟩ := start.fits
  obtain ⟨pushed, push, pushWrites, spPushed, fpPushed, fpRecord, raRecord⟩ :=
    facts.push frame top entry start
  obtain ⟨moved, move, moveWrites, spMoved⟩ := facts.moveSp true (top - frame.stackBytes)
    (frame.bodyBytes + 8 * frame.savedRegs.length) pushed (by omega) (by
      simp only [↓reduceIte, show top - frame.stackBytes + (frame.bodyBytes +
        8 * frame.savedRegs.length) = top - 16 by omega]; exact spPushed)
  simp only [↓reduceIte] at spMoved
  have low : (BitVec.ofNat 64 (top - frame.stackBytes)).toNat = top - frame.stackBytes := by
    simp; omega
  have toMoved := pushWrites.trans moveWrites
  have body : t.InBody (BitVec.ofNat 64 (top - frame.stackBytes)) frame.stackBytes moved :=
    ⟨spMoved, by rw [low]; omega, by
      rw [low]; exact (access_of_regions toMoved.regions _ _).2.trans start.writable,
      by rw [low]; omega, toMoved.defined start.defined⟩
  have keptMoved : ∀ r ∈ frame.savedRegs, t.regs moved r = t.regs entry r := fun r h =>
    toMoved.regs r (by have := facts.callee r (start.saved r h); simp [this.1, this.2.1, this.2.2.2])
  obtain ⟨headed, saves, values⟩ := facts.saves (offset := frame.bodyBytes) frame.savedRegs 0 moved
    body (by omega) fun r h =>
    ⟨start.saved r h, by rw [keptMoved r h]; exact start.held r (by simp [h])⟩
  have spHeaded := saves.straight.sp.trans spMoved
  have below : ∀ w ∈ [] ++ (List.range frame.savedRegs.length).map fun j =>
      (BitVec.ofNat 64 (top - frame.stackBytes)).toNat + (frame.bodyBytes + 8 * (0 + j)),
      top - frame.stackBytes + frame.bodyBytes ≤ w ∧ w + 8 ≤ top - 16 := fun w hw => by
    simp [low] at hw; omega
  refine ⟨headed, ?_, ⟨_, (toMoved.trans saves.writes).mono (by simp; grind) (fun w hw => hw),
    fun w hw => ?_⟩, spHeaded, saves.writes.defRegs _ (moveWrites.defRegs _ fpPushed), ?_, ?_⟩
  · rw [facts.enter]
    exact (push.append (move.widen (low' := top - frame.stackBytes) (high' := top) (by omega)
      (by omega))).append
      (saves.straight.runsIn ⟨_, spMoved, by rw [low]; omega, by rw [low]; omega⟩)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | hw
    · omega
    · omega
    · have := below w (by simpa using hw); omega
  · rw [← fpRecord, ← raRecord]
    exact ⟨loadWord_kept (moveWrites.trans saves.writes) fun w hw => by
        have := below w hw; omega,
      loadWord_kept (moveWrites.trans saves.writes) fun w hw => by have := below w hw; omega⟩
  · intro j h
    rw [← keptMoved _ (List.getElem_mem h), ← values j h, Nat.zero_add,
      spotValue_slot_at (offset := frame.bodyBytes + 8 * j) spHeaded
        (saves.writes.defined body.defined) (by rw [low]; omega), low]

/-- **The head of the prologue moves `sp` to the body's**, writes only the saved area at the top of
the frame, and changes no register but `sp`, the frame pointer and scratch registers: `enter_core`
from the entry the hypotheses describe. -/
theorem enter_runs (facts : code.Facts) : ∀ (frame : Frame t.Reg) state (top : Nat) (retAddr : BitVec 64),
    t.regs state t.sp = some (BitVec.ofNat 64 (top - t.retBytes)) → t.retAt state retAddr →
    top < 2 ^ 64 → frame.stackBytes ≤ top → top % 16 = 0 →
    (t.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
    (∀ a, t.undef state a = false) → (∀ r ∈ t.keptRegs, (t.regs state r).isSome) →
    (∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved) →
    ∃ next, t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) state next ∧
      t.regs next t.sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) ∧
      (t.regs next t.fp).isSome ∧
      (∀ r, r ≠ t.sp → r ≠ t.fp → r ∉ t.kit.conv.scratch → t.regs next r = t.regs state r) ∧
      (∀ r, (t.regs state r).isSome → (t.regs next r).isSome) ∧
      (∀ a, inRange (top - frame.stackBytes + frame.bodyBytes)
          (frame.stackBytes - frame.bodyBytes) a = false →
        (t.mem next).bytes a = (t.mem state).bytes a) ∧
      (t.mem next).regions = (t.mem state).regions ∧ (∀ a, t.undef next a = false) ∧
      t.world next = t.world state ∧ t.exitStatus next = t.exitStatus state := by
  intro frame state top retAddr sp retAt noWrap fits aligned writable defined kept saved
  rw [facts.retBytes, Nat.sub_zero] at sp
  obtain ⟨next, run, ⟨words, writes, within⟩, spNext, fpNext, -⟩ := facts.enter_core
    ⟨sp, ⟨fits, noWrap⟩, aligned, writable, defined, fun r h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact kept _ (List.mem_cons_self ..)
      · rw [facts.retAt _ _ retAt]; rfl
      · exact kept r (List.mem_cons_of_mem _ (saved r h)), saved⟩
  refine ⟨next, run, spNext, fpNext, fun r notSp notFp notScratch => writes.regs r ?_,
    writes.defRegs, fun a outside => writes.bytes a fun w hw => ?_, writes.regions,
    writes.defined defined, writes.world, writes.exitStatus⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨notSp, notFp, fun h => notScratch (facts.scratch r h)⟩
  · have := within w hw
    have := (dataOffset_le frame).2
    simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at outside
    omega

/-- **The epilogue but its return gives the frame pointer and the saved registers their values at
entry back**, moves `sp` to the caller's and writes no memory, from a state whose saved area holds
what the head of the prologue left there, which `enter_core` describes since a run is determined
by its start. It restores the registers, moves `sp` up to the record and pops it. -/
theorem leave_runs (facts : code.Facts) :
    ∀ (frame : Frame t.Reg) entry headed state (top : Nat) (retAddr : BitVec 64),
    t.regs entry t.sp = some (BitVec.ofNat 64 (top - t.retBytes)) → top < 2 ^ 64 →
    frame.stackBytes ≤ top → top % 16 = 0 →
    (t.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
    (∀ a, t.undef entry a = false) → (∀ r ∈ t.keptRegs, (t.regs entry r).isSome) →
    (∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved) → t.retAt entry retAddr →
    t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) entry headed →
    t.regs state t.sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) →
    (∀ a, inRange (top - frame.stackBytes + frame.bodyBytes)
        (frame.stackBytes - frame.bodyBytes) a = true →
      (t.mem state).bytes a = (t.mem headed).bytes a) →
    (t.mem state).regions = (t.mem entry).regions → (∀ a, t.undef state a = false) →
    ∃ next, t.RunsIn (top - frame.stackBytes) top (t.kit.leave frame) state next ∧
      t.regs next t.sp = some (BitVec.ofNat 64 (top - t.retBytes)) ∧ t.retAt next retAddr ∧
      (∀ r ∈ t.fp :: frame.savedRegs, t.regs next r = t.regs entry r) ∧
      (∀ r, r ≠ t.sp → r ∉ t.fp :: frame.savedRegs → r ∉ t.kit.conv.scratch →
        r ∉ t.kit.conv.reserved → t.regs next r = t.regs state r) ∧
      t.mem next = t.mem state ∧ (∀ a, t.undef next a = false) ∧
      t.world next = t.world state ∧ t.exitStatus next = t.exitStatus state := by
  intro frame entry headed state top retAddr spEntry noWrap fits aligned writable defined kept saved
    retAt ran spState area regions stateDefined
  rw [facts.retBytes, Nat.sub_zero] at spEntry ⊢
  have savedHeld : ∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved ∧ (t.regs entry r).isSome :=
    fun r h => ⟨saved r h, kept r (List.mem_cons_of_mem _ (saved r h))⟩
  obtain ⟨vfp, hfp⟩ := Option.isSome_iff_exists.mp (kept t.fp (List.mem_cons_self ..))
  obtain ⟨headed', run, head⟩ := facts.enter_core (code := code) ⟨spEntry, ⟨fits, noWrap⟩, aligned,
    writable, defined, fun r h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · rw [hfp]; rfl
      · rw [facts.retAt _ _ retAt]; rfl
      · exact (savedHeld r h).2, saved⟩
  obtain rfl := RunsIn.det ran run
  obtain ⟨_, headWrites, -⟩ := head.writes
  have size : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := rfl
  have := frame.stackBytes_aligned
  have low : (BitVec.ofNat 64 (top - frame.stackBytes)).toNat = top - frame.stackBytes := by
    simp; omega
  -- each word of the saved area reads in `state` as at the end of the head of the prologue
  have word : ∀ o, frame.bodyBytes ≤ o → o + 8 ≤ frame.stackBytes →
      loadWord 64 (t.mem state) 8 (top - frame.stackBytes + o) =
        loadWord 64 (t.mem headed) 8 (top - frame.stackBytes + o) := fun o lo hi =>
    loadWord_congr (regions.trans headWrites.regions.symm) fun i lt => area _ (by
      simp [inRange]; omega)
  have body : t.InBody (BitVec.ofNat 64 (top - frame.stackBytes)) frame.stackBytes state :=
    ⟨spState, by rw [low]; omega, by
      rw [low]; exact (access_of_regions regions _ _).2.trans writable, by rw [low]; omega,
      stateDefined⟩
  -- the saved registers, then `sp` up to the record, then the record
  obtain ⟨restored, restores, restoredHeld⟩ := facts.restores (offset := frame.bodyBytes) entry
    frame.savedRegs 0 state body savedHeld fun j h => by
      rw [Nat.zero_add, spotValue_slot_at (offset := frame.bodyBytes + 8 * j) spState stateDefined
        (by rw [low]; omega), low, word _ (by omega) (by omega)]
      exact head.saved j h
  obtain ⟨moved, move, moveWrites, spMoved⟩ := facts.moveSp false (top - frame.stackBytes)
    (frame.bodyBytes + 8 * frame.savedRegs.length) restored (by omega) (by
      simpa using restores.straight.sp.trans spState)
  simp only [Bool.false_eq_true, ↓reduceIte, show top - frame.stackBytes + (frame.bodyBytes +
    8 * frame.savedRegs.length) = top - 16 by omega] at spMoved move
  have toMoved := restores.writes.trans moveWrites
  have record : (BitVec.ofNat 64 (top - 16)).toNat = top - 16 := by simp; omega
  have bodyMoved : t.InBody (BitVec.ofNat 64 (top - 16)) 16 moved :=
    ⟨spMoved, by rw [record]; omega, by
      rw [record, toMoved.mem_eq]
      exact (access_of_regions regions _ _).2.trans (writable_sub writable (by omega) (by omega)),
      by rw [record]; omega, toMoved.defined stateDefined⟩
  have recordAt : ∀ o, o ≤ 8 → t.spotValue moved (.slot o) =
      loadWord 64 (t.mem headed) 8 (top - frame.stackBytes + (frame.stackBytes - 16 + o)) :=
    fun o le => by
      rw [spotValue_slot_at spMoved bodyMoved.defined (by rw [record]; omega), record,
        toMoved.mem_eq, ← word _ (by omega) (by omega)]
      congr 1; omega
  obtain ⟨final, pop, popWrites, spFinal, fpFinal, raFinal⟩ := facts.pop top moved vfp retAddr
    bodyMoved ⟨by omega, noWrap⟩
    ((recordAt 0 (by omega)).trans (by
      rw [show top - frame.stackBytes + (frame.stackBytes - 16 + 0) = top - 16 by omega,
        head.record.1, hfp]))
    ((recordAt 8 (by omega)).trans (by
      rw [show top - frame.stackBytes + (frame.stackBytes - 16 + 8) = top - 8 by omega,
        head.record.2, facts.retAt _ _ retAt]))
  have writes := toMoved.trans popWrites
  refine ⟨final, ?_, spFinal, facts.retAt_of _ _ _ retAt raFinal, fun r hr => ?_,
    fun r notSp notSaved notScratch notReserved => writes.regs r ?_, writes.mem_eq,
    writes.defined stateDefined, writes.world, writes.exitStatus⟩
  · rw [facts.leave]
    exact ((restores.straight.runsIn ⟨_, spState, by rw [low]; omega, by rw [low]; omega⟩).append
      (move.widen (by omega) (by omega))).append (pop.widen (by omega) (by omega))
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact fpFinal.trans hfp.symm
    · have := facts.callee r (saved r hr)
      rw [popWrites.regs r (by simp [this.1, this.2.1, this.2.2.1, this.2.2.2]),
        moveWrites.regs r (by simp [this.1, this.2.2.2]), restoredHeld r hr]
  · have := facts.scratch r
    have := facts.raReserved
    simp only [List.mem_cons, not_or] at notSaved
    simp only [List.mem_append, List.mem_cons, not_or]
    grind

end FrameCode.Facts

end SelTarget

end Millipede.Backend
