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
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp only [hx, hxs, Option.bind_some, Option.some.injEq] at h
        subst h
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

/-- Unpacked result of `SetupFacts.accepts` split into the syscall number and remaining argument
operands. This holds both data and proof-only evidence. -/
private structure SetupAccepted {t : SelTarget} (argRegs : List t.Reg)
    (numCode : Nat → List t.Instr) (ctx : SelCtx t.Reg) (args : List (Lin.Operand (Loc t.Reg)))
    (code : List t.Instr) where
  /-- generic syscall number -/
  number : Nat
  /-- first Lin operand carrying the syscall number -/
  first : Lin.Operand (Loc t.Reg)
  /-- remaining Lin argument operands -/
  rest : List (Lin.Operand (Loc t.Reg))
  /-- target-native syscall number -/
  native : Nat
  /-- emitted parallel-move instructions for `rest` -/
  argCode : List t.Instr
  /-- `args` begins with `first` followed by `rest` -/
  argsEq : args = first :: rest
  /-- `first` lowers to the immediate `number` -/
  firstSrc : ctx.src first = .imm number
  /-- `native` maps canonically to `number` -/
  canonical : genericCanonical native = some number
  /-- `number` fits in 32 bits -/
  small : number < 2 ^ 32
  /-- `rest` has the expected syscall arity -/
  arity : linuxSyscallArity number = some rest.length
  /-- `parallelMove` emits `argCode` for `rest` -/
  moved : t.kit.parallelMove t.kit.temp (regMoves argRegs (rest.map ctx.src)) = .ok argCode
  /-- `code` concatenates `argCode` and `numCode native` -/
  codeEq : code = argCode ++ numCode native

/-- The selection context, Lin argument operands, emitted setup code, and acceptance proof passed to
`SetupFacts.accepts_split`. This holds both data and proof-only evidence. -/
private structure SetupAcceptReq (t : SelTarget) where
  /-- selection context for the enclosing function -/
  ctx : SelCtx t.Reg
  /-- Lin argument operands of the syscall -/
  args : List (Lin.Operand (Loc t.Reg))
  /-- emitted syscall setup instructions -/
  code : List t.Instr
  /-- `syscallSetup` accepted the lowered operands with `code` -/
  selected : t.kit.syscallSetup ctx (args.map ctx.src) = .ok code

/-- An accepted syscall setup unpacks into a named `SetupAccepted` witness. -/
private theorem SetupFacts.accepts_split {t : SelTarget} {argRegs : List t.Reg} {numReg : t.Reg}
    {numCode : Nat → List t.Instr} (facts : t.SetupFacts argRegs numReg numCode)
    (req : SetupAcceptReq t) :
    Nonempty (SetupAccepted argRegs numCode req.ctx req.args req.code) := by
  match facts.accepts req.ctx _ req.code req.selected with
  |
  ⟨number, _, native, argCode, hargs, hnative, arity, moved,
      codeEq⟩ =>
    obtain ⟨canonical, small⟩ := genericNumber_canonical hnative
    match List.map_eq_cons_iff.mp hargs with
    |
    ⟨first, rest, argsEq, firstSrc, restEq⟩ =>
      subst restEq
      exact
        ⟨{ number, first, rest, native, argCode, argsEq, firstSrc, canonical, small,
           arity := by simpa [List.length_map] using arity, moved, codeEq }⟩

/-- The setup of a system call puts its number and arguments in their registers, changing only
registers of the save order and scratch registers, via the parallel move of `parallelMove_runs`
between the argument registers and the operands' spots followed by the number. -/
public theorem SetupFacts.runs {t : SelTarget} {argRegs : List t.Reg} {numReg : t.Reg}
    {numCode : Nat → List t.Instr} (facts : t.SetupFacts argRegs numReg numCode) :
    t.SetupRunsFor (t.FixedTrapReady argRegs numReg) := by
  intro ctx base state args code vals hwb selected body argsOk held
  obtain ⟨acc⟩ := facts.accepts_split ⟨ctx, args, code, selected⟩
  dsimp only at acc
  rw [acc.codeEq]
  rw [acc.argsEq] at argsOk held
  simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at held
  rw [acc.firstSrc] at held
  simp only [srcValue, Option.bind_some] at held
  cases hrestVals : (acc.rest.map ctx.src).mapM (t.srcValue state) with
  | none => simp [hrestVals] at held
  | some restVals =>
    simp only [hrestVals, Option.bind_some, Option.some.injEq] at held
    subst held
    obtain ⟨lengths, each⟩ := mapM_getElem hrestVals
    simp only [List.length_map] at lengths
    let rc : t.RegMovesCtx := ⟨ctx, base, state, argRegs, acc.rest, restVals, acc.argCode⟩
    obtain ⟨moved', regOut⟩ :=
      regMoves_run facts.moveLaws (c := rc)
        { alloc := facts.alloc
          hwb
          body
          nodup := facts.nodup
          dstAlloc := fun r h => (facts.regsOk r h).1
          argsOk := fun arg h => argsOk arg (List.mem_cons_of_mem _ h)
          len := lengths
          held := fun i hi hi' => by
            have hitem := each i (by simpa using hi) hi'
            simpa [rc, List.getElem_map] using hitem
          hcode := acc.moved }
    obtain ⟨regs, writes, which⟩ := regOut.writes
    obtain ⟨next, runNum, numHeld⟩ := facts.number acc.native moved'
    have hltNum : acc.number < 2 ^ t.wordBits := by
      have h32 : acc.number < 2 ^ 32 := acc.small
      rcases facts.moveLaws.wordBits_eq with h | h <;> rw [h] <;> omega
    refine
      ⟨next, regOut.straight.append runNum.straight,
        ⟨_, restVals, acc.native, rfl, by simpa [Nat.mod_eq_of_lt hltNum] using acc.canonical,
          numHeld, by simpa [Nat.mod_eq_of_lt hltNum, ← lengths] using acc.arity, fun i h h' => ?_⟩,
        regs ++ [numReg], (writes.trans runNum.writes).mono (fun _ h => h) (by simp), fun r hr =>
        ?_⟩
    · rw [runNum.writes.regs _ (by simpa using (facts.regsOk _ (List.getElem_mem h')).2.2)]
      exact regOut.regsHeld i h' h
    · rcases List.mem_append.mp hr with hr | hr
      · exact (which r hr).imp_left fun h => (facts.regsOk r h).2.1
      · cases List.mem_singleton.mp hr
        exact .inl facts.numSaved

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
the registers to save, which are callee-saved, holding values. This is proof-only evidence. -/
private structure EnterFrom {t : SelTarget} (code : t.FrameCode) (frame : Frame t.Reg) (top : Nat)
    (state : t.State) : Prop where
  /-- the stack pointer starts at `top` -/
  sp : t.regs state t.sp = some (BitVec.ofNat t.wordBits top)
  /-- the frame fits below `top` and `top` does not wrap -/
  fits : frame.stackBytes ≤ top ∧ top < 2 ^ t.wordBits
  /-- `top` is 16-byte aligned -/
  aligned : top % 16 = 0
  /-- the entire frame below `top` is writable -/
  writable : (t.mem state).writable (top - frame.stackBytes) frame.stackBytes = true
  /-- no byte in memory is undefined -/
  defined : ∀ a, t.undef state a = false
  /-- `fp`, `ra`, and each saved register belong to the frame register set and hold values -/
  held :
    ∀ r ∈ t.fp :: code.ra :: frame.savedRegs,
      r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs state r).isSome
  /-- every saved register is callee-saved -/
  saved : ∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved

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

/-- What the head of the prologue leaves from an entry with `sp` at `top`: it writes `sp`, the frame
pointer, scratch registers and words of the saved area, and the words of the record and of the
saved area hold their registers' values at entry, at the addresses `saves` gives them. This is
proof-only evidence. -/
private structure Headed {t : SelTarget} (code : t.FrameCode) (frame : Frame t.Reg) (top : Nat)
    (entry headed : t.State) : Prop where
  /-- only `sp`, `fp`, frame scratch, and words in the saved area were written -/
  writes :
    ∃ words,
      t.Writes (t.sp :: t.fp :: code.scratch) words entry headed ∧
        ∀ w ∈ words, top - frame.stackBytes + frame.bodyBytes ≤ w ∧ w + t.wordBytes ≤ top
  /-- the stack pointer now sits at the bottom of the frame -/
  sp : t.regs headed t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes))
  /-- the frame pointer holds a defined value -/
  fp : (t.regs headed t.fp).isSome
  /-- the frame record holds `fp` and `ra` from `entry` -/
  record :
    ∀ j (h : j < [t.fp, code.ra].length),
      loadWord t.wordBits (t.mem headed) t.wordBytes
          ((BitVec.ofNat t.wordBits (top - 16)).toNat + (0 + t.wordBytes * (0 + j))) =
        t.regs entry [t.fp, code.ra][j]
  /-- the saved-register area holds each saved register from `entry` -/
  saved :
    ∀ j (h : j < frame.savedRegs.length),
      loadWord t.wordBits (t.mem headed) t.wordBytes
          ((BitVec.ofNat t.wordBits (top - frame.stackBytes)).toNat +
            (frame.bodyBytes + t.wordBytes * (0 + j))) =
        t.regs entry frame.savedRegs[j]

/-- Preconditions for `inBody_sub`. This is proof-only evidence. -/
private structure SubBodyReq (t : SelTarget) (s entry : t.State) (top k size : Nat) : Prop where
  /-- stack pointer sits at `top - k` -/
  sp : t.regs s t.sp = some (BitVec.ofNat t.wordBits (top - k))
  /-- `top` fits in `t.wordBits` bits -/
  lt : top < 2 ^ t.wordBits
  /-- `top - k` is 16-byte aligned -/
  aligned : (top - k) % 16 = 0
  /-- memory regions match `entry` -/
  regions : (t.mem s).regions = (t.mem entry).regions
  /-- the `size` bytes starting at `top - k` are writable at entry -/
  writable : (t.mem entry).writable (top - k) size = true
  /-- the body fits below `top` -/
  fit : top - k + size ≤ top
  /-- no byte is undefined -/
  defined : ∀ a, t.undef s a = false

/-- A state whose stack pointer is at `top - k` satisfies `InBody`. -/
private theorem inBody_sub {t : SelTarget} {s entry : t.State} {top k size : Nat}
    (req : SubBodyReq t s entry top k size) : t.InBody (BitVec.ofNat t.wordBits (top - k)) size s :=
  have h :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - k)
      (by
        have := req.lt
        omega)
  ⟨req.sp, by
    rw [h]
    exact req.aligned, by
    rw [h, (access_of_regions req.regions _ _).2]
    exact req.writable, by
    have := req.lt
    have := req.fit
    rw [h]
    omega, req.defined⟩

/-- Preconditions for lifting a `Straight` run at `top - k` into `RunsIn low top`. This is
proof-only evidence. -/
private structure StraightRunsReq (t : SelTarget) (code : List t.Instr) (s next : t.State)
    (low top k : Nat) : Prop where
  /-- `code` runs straight from `s` to `next` -/
  run : t.Straight code s next
  /-- stack pointer at `s` sits at `top - k` -/
  sp : t.regs s t.sp = some (BitVec.ofNat t.wordBits (top - k))
  /-- `top` fits in `t.wordBits` bits -/
  lt : top < 2 ^ t.wordBits
  /-- `top - k` is at least `low` -/
  lo : low ≤ top - k
  /-- `top - k` is at most `top` -/
  hi : top - k ≤ top

/-- A `Straight` run at `top - k` lifts into `RunsIn low top`. -/
private theorem straight_runsIn {t : SelTarget} {code : List t.Instr} {s next : t.State}
    {low top k : Nat} (req : StraightRunsReq t code s next low top k) :
    t.RunsIn low top code s next :=
  have h :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n := top - k)
      (by
        have := req.lt
        omega)
  req.run.runsIn
    ⟨_, req.sp, by
      rw [h]
      exact req.lo, by
      rw [h]
      exact req.hi⟩

/-- Outcome of the first half of the prologue, which pushes the 16-byte record, saves `fp` and
`ra`, sets `fp`, and moves `sp` down to the body. This is proof-only evidence. -/
private structure EnterRecordOut {t : SelTarget} (code : t.FrameCode) (frame : Frame t.Reg)
    (top : Nat) (entry moved : t.State) : Prop where
  /-- the first four pieces of `enter` run within `[top - frame.stackBytes, top]` -/
  runs :
    t.RunsIn (top - frame.stackBytes) top
      (code.moveSp true 16 ++
        ([t.fp, code.ra].zipIdx.flatMap fun (r, i) => code.store r (0 + t.wordBytes * i)) ++
        code.setFp ++
        code.moveSp true (frame.bodyBytes + t.wordBytes * frame.savedRegs.length))
      entry moved
  /-- the stack pointer now sits at the bottom of the frame -/
  sp : t.regs moved t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes))
  /-- the frame pointer holds a defined value -/
  fp : (t.regs moved t.fp).isSome
  /-- only `sp`, `fp`, frame scratch, and words inside the 16-byte record were written -/
  writes :
    ∃ recordWords,
      t.Writes (t.sp :: t.fp :: code.scratch) recordWords entry moved ∧
        ∀ w ∈ recordWords, top - 16 ≤ w ∧ w + t.wordBytes ≤ top
  /-- the 16-byte record holds `fp` and `ra` from `entry` -/
  record :
    ∀ j (h : j < [t.fp, code.ra].length),
      loadWord t.wordBits (t.mem moved) t.wordBytes
          ((BitVec.ofNat t.wordBits (top - 16)).toNat + (0 + t.wordBytes * (0 + j))) =
        t.regs entry [t.fp, code.ra][j]

/-- Combined register-and-word writes of the first four prologue steps normalize to
`t.sp :: t.fp :: code.scratch` and `recordWords`. -/
private theorem enter_record_writes {t : SelTarget} {code : t.FrameCode} {entry moved : t.State}
    {recordWords : List Nat}
    (w :
      t.Writes (((t.sp :: code.scratch) ++ code.scratch) ++ [t.fp] ++ (t.sp :: code.scratch))
        ((([] ++ recordWords) ++ []) ++ []) entry moved) :
    t.Writes (t.sp :: t.fp :: code.scratch) recordWords entry moved :=
  w.mono
    (fun r hr => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      by_cases hsp : r = t.sp
      · exact .inl hsp
      by_cases hfp : r = t.fp
      · exact .inr (.inl hfp)
      exact .inr (.inr (by simpa [hsp, hfp] using hr)))
    (by simp)

/-- Parameters of a frame-entry run. This is data. -/
private structure FrameEnterCtx (t : SelTarget) where
  /-- frame layout of the function -/
  frame : Frame t.Reg
  /-- caller stack top address -/
  top : Nat
  /-- entry machine state -/
  entry : t.State

/-- The first half of the prologue pushes the record, saves `fp` and `ra`, sets `fp`, and
allocates the body. -/
private theorem enter_record {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    {c : FrameEnterCtx t} (hwb : c.frame.wordBytes = t.wordBytes)
    (start : EnterFrom code c.frame c.top c.entry) :
    ∃ moved, EnterRecordOut code c.frame c.top c.entry moved := by
  have size :
    c.frame.stackBytes = c.frame.bodyBytes + t.wordBytes * c.frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, hwb]
  have := c.frame.stackBytes_aligned
  have := start.aligned
  have hwb8 : t.wordBytes ≤ 8 := facts.wordBytes_le
  have h2w : 0 + t.wordBytes * (0 + 2) ≤ 16 := by omega
  obtain ⟨fits, noWrap⟩ := start.fits
  have record := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := c.top - 16) (by omega)
  have keep := fun r h => facts.kept r (start.held r h).1
  obtain ⟨pushed, hp⟩ :=
    facts.moveSp true (c.top - 16) 16 c.entry (by omega)
      (by simpa [show c.top - 16 + 16 = c.top by omega] using start.sp)
  have spPushed := hp.2.2
  simp only [↓reduceIte] at spPushed
  obtain ⟨recorded, recOut⟩ :=
    facts.saves (size := 16) (offset := 0) c.entry [t.fp, code.ra] 0 pushed
      (inBody_sub
        ⟨spPushed, noWrap, by omega, hp.2.1.regions,
          writable_sub start.writable (by omega) (by omega), by omega,
          hp.2.1.defined start.defined⟩)
      (by simpa using h2w) (fun r h => start.held r (List.subset_append_left _ _ h)) fun r h =>
      hp.2.1.regs r (by simp [keep r (List.subset_append_left _ _ h)])
  obtain ⟨recordWords, recordWrites, recordWithin⟩ := recOut.writes
  have spRecorded := recOut.straight.sp.trans spPushed
  obtain ⟨set, setFp, fpSet⟩ := facts.setFp recorded _ spRecorded
  obtain ⟨moved, hm⟩ :=
    facts.moveSp true (c.top - c.frame.stackBytes)
      (c.frame.bodyBytes + t.wordBytes * c.frame.savedRegs.length) set (by omega)
      (by
        simp only [↓reduceIte,
          show
              c.top - c.frame.stackBytes +
                  (c.frame.bodyBytes + t.wordBytes * c.frame.savedRegs.length) =
                c.top - 16
              by omega]
        exact setFp.straight.sp.trans spRecorded)
  have spMoved := hm.2.2
  simp only [↓reduceIte] at spMoved
  have toMoved := ((hp.2.1.trans recordWrites).trans setFp.writes).trans hm.2.1
  have h16 : c.top - c.frame.stackBytes ≤ c.top - 16 := by omega
  refine
    ⟨moved, ?_, spMoved, hm.2.1.defRegs _ fpSet,
      ⟨recordWords, enter_record_writes toMoved, fun w hw => by
        have := recordWithin w hw
        simp only [record, List.length_cons, List.length_nil] at this
        omega⟩,
      fun j h => by
      rw [← recOut.values j h]
      exact loadWord_kept (c := ⟨_, _, recorded, moved⟩) (setFp.writes.trans hm.2.1) (by simp)⟩
  exact
    (((hp.1.widen h16 (by omega)).append
              (straight_runsIn ⟨recOut.straight, spPushed, noWrap, h16, Nat.sub_le _ _⟩)).append
          (straight_runsIn ⟨setFp.straight, spRecorded, noWrap, h16, Nat.sub_le _ _⟩)).append
      (hm.1.widen (Nat.le_refl _) (by omega))

/-- The head of the prologue runs within the frame and establishes `Headed`. It moves `sp` down
to the record, saves the frame pointer and `ra` there, sets the frame pointer, moves `sp` down to
the body, and saves the callee-saved registers. -/
private theorem enter_core {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    {c : FrameEnterCtx t} (hwb : c.frame.wordBytes = t.wordBytes)
    (start : EnterFrom code c.frame c.top c.entry) :
    ∃ headed,
      t.RunsIn (c.top - c.frame.stackBytes) c.top (t.kit.enter c.frame) c.entry headed ∧
        Headed code c.frame c.top c.entry headed := by
  have size :
    c.frame.stackBytes = c.frame.bodyBytes + t.wordBytes * c.frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, hwb]
  have := c.frame.stackBytes_aligned
  have := start.aligned
  have hwb8 : t.wordBytes ≤ 8 := facts.wordBytes_le
  obtain ⟨fits, noWrap⟩ := start.fits
  have record := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := c.top - 16) (by omega)
  have low :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n := c.top - c.frame.stackBytes) (by omega)
  have keep := fun r h => facts.kept r (start.held r h).1
  obtain ⟨moved, rec⟩ := facts.enter_record hwb start
  obtain ⟨recordWords, toMoved, recordWithin⟩ := rec.writes
  obtain ⟨headed, saveOut⟩ :=
    facts.saves (size := c.frame.stackBytes) (offset := c.frame.bodyBytes) c.entry c.frame.savedRegs
      0 moved
      (inBody_sub
        ⟨rec.sp, noWrap, by omega, toMoved.regions, start.writable, by omega,
          toMoved.defined start.defined⟩)
      (by
        simp only [Nat.zero_add]
        omega)
      (fun r h => start.held r (by simp [h])) fun r h =>
      toMoved.regs r (by simp [keep r (by simp [h]), (facts.callee r (start.saved r h)).1])
  obtain ⟨words, savesWrites, within⟩ := saveOut.writes
  refine
    ⟨headed, ?_,
      ⟨recordWords ++ words,
        (toMoved.trans savesWrites).mono
          (fun r hr => by
            simp only [List.mem_append, List.mem_cons] at hr ⊢
            rcases hr with h | h
            · exact h
            · exact .inr (.inr h))
          (fun _ h => h),
        fun w hw => ?_⟩,
      saveOut.straight.sp.trans rec.sp, savesWrites.defRegs _ rec.fp, fun j h => ?_, saveOut.values⟩
  · rw [facts.enter c.frame hwb]
    exact
      rec.runs.append
        (straight_runsIn ⟨saveOut.straight, rec.sp, noWrap, Nat.le_refl _, Nat.sub_le _ _⟩)
  · rcases List.mem_append.mp hw with hw | hw
    · have := recordWithin w hw
      omega
    · have := within w hw
      rw [low] at this
      simp only [Nat.zero_add] at this
      omega
  · rw [← rec.record j h]
    exact
      loadWord_kept (c := ⟨code.scratch, words, moved, headed⟩) savesWrites fun w hw => by
        have := within w hw
        rw [low] at this
        rw [record]
        simp only [Nat.zero_add, List.length_cons, List.length_nil] at h this ⊢
        have hle : t.wordBytes * j + t.wordBytes ≤ t.wordBytes * 2 := by
          rw [← Nat.mul_add_one]
          exact Nat.mul_le_mul_left t.wordBytes (by omega)
        omega

/-- Preconditions for `held_of`. This is proof-only evidence. -/
private structure HeldOfReq {t : SelTarget} (frame : Frame t.Reg) (state : t.State) : Prop where
  /-- a return address is stored at `state` -/
  retAt : ∃ retAddr, t.retAt state retAddr
  /-- every kept register holds a defined value -/
  kept : ∀ r ∈ t.keptRegs, (t.regs state r).isSome
  /-- every saved register is callee-saved -/
  saved : ∀ r ∈ frame.savedRegs, r ∈ t.kit.conv.calleeSaved

/-- The frame pointer, `ra` and the registers to save, from the hypotheses of `enter_runs`, are
registers the frame code saves, and they hold values. -/
private theorem held_of {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    {frame : Frame t.Reg} {state : t.State} (req : HeldOfReq frame state) :
    ∀ r ∈ t.fp :: code.ra :: frame.savedRegs,
      r ∈ t.fp :: code.ra :: t.kit.conv.calleeSaved ∧ (t.regs state r).isSome := by
  obtain ⟨retAddr, retAt⟩ := req.retAt
  simp only [List.mem_cons]
  rintro r (rfl | rfl | h)
  · exact ⟨.inl rfl, req.kept _ (List.mem_cons_self ..)⟩
  · simp [facts.retAt _ _ retAt]
  · exact ⟨.inr (.inr (req.saved r h)), req.kept r (List.mem_cons_of_mem _ (req.saved r h))⟩

/-- **The head of the prologue moves `sp` to the body's**, writes only the saved area at the top of
the frame, and changes no register but `sp`, the frame pointer and scratch registers: `enter_core`
from the entry the hypotheses describe. -/
public theorem enter_runs {t : SelTarget} {code : t.FrameCode} (facts : code.Facts) :
    t.EnterRuns := by
  intro frame state top retAddr hwb sp retAt noWrap fits aligned writable defined kept saved
  rw [facts.retBytes, Nat.sub_zero] at sp
  obtain ⟨next, run, head⟩ :=
    facts.enter_core (c := ⟨frame, top, state⟩) hwb
      ⟨sp, ⟨fits, noWrap⟩, aligned, writable, defined,
        facts.held_of ⟨⟨retAddr, retAt⟩, kept, saved⟩, saved⟩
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

/-- Parameters for running the epilogue from `state` after `enter_core` produced `headed`. This
is data. -/
private structure LeaveCtx (t : SelTarget) where
  /-- frame layout of the function -/
  frame : Frame t.Reg
  /-- caller stack top address -/
  top : Nat
  /-- entry machine state -/
  entry : t.State
  /-- machine state after `enter_core` -/
  headed : t.State
  /-- machine state before the epilogue -/
  state : t.State

/-- Preconditions shared by `leave_word_eq`, `leave_body`, and `leave_record`. This is proof-only
evidence. -/
private structure LeaveReq {t : SelTarget} (code : t.FrameCode) (c : LeaveCtx t) : Prop where
  /-- frame word size matches target word size -/
  hwb : c.frame.wordBytes = t.wordBytes
  /-- entry preconditions hold -/
  start : EnterFrom code c.frame c.top c.entry
  /-- `c.headed` satisfies `Headed` -/
  head : Headed code c.frame c.top c.entry c.headed
  /-- stack pointer at `c.state` sits at the bottom of the frame -/
  spState : t.regs c.state t.sp = some (BitVec.ofNat t.wordBits (c.top - c.frame.stackBytes))
  /-- saved-area bytes in `c.state` match `c.headed` -/
  area :
    ∀ a,
      inRange (c.top - c.frame.stackBytes + c.frame.bodyBytes)
            (c.frame.stackBytes - c.frame.bodyBytes) a =
          true →
        (t.mem c.state).bytes a = (t.mem c.headed).bytes a
  /-- memory regions in `c.state` match `c.entry` -/
  regions : (t.mem c.state).regions = (t.mem c.entry).regions
  /-- no byte is undefined in `c.state` -/
  stateDefined : ∀ a, t.undef c.state a = false

/-- Evidence that a `t.wordBytes`-byte word at address `a` lies inside the saved area of `frame`
below `top`. This is proof-only evidence. -/
private structure SavedWordIn {t : SelTarget} (frame : Frame t.Reg) (top a : Nat) : Prop where
  /-- `a` starts at or above the saved area -/
  lo : top - frame.stackBytes + frame.bodyBytes ≤ a
  /-- the word at `a` stays below `top` -/
  hi : a + t.wordBytes ≤ top

/-- Each word of the saved area in `c.state` reads as it did at the end of `enter_core`. -/
private theorem leave_word_eq {t : SelTarget} {code : t.FrameCode} {c : LeaveCtx t}
    (req : LeaveReq code c) {a : Nat} (inSaved : SavedWordIn c.frame c.top a) :
    loadWord t.wordBits (t.mem c.state) t.wordBytes a =
      loadWord t.wordBits (t.mem c.headed) t.wordBytes a := by
  obtain ⟨_, headWrites, -⟩ := req.head.writes
  have hlo := inSaved.lo
  have hhi := inSaved.hi
  exact
    loadWord_congr_w (req.regions.trans headWrites.regions.symm) fun _ _ =>
      req.area _
        (by
          simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
          omega)

/-- Outcome of the first half of the epilogue, which restores the saved registers and moves `sp`
up to the 16-byte frame record. This is proof-only evidence. -/
private structure LeaveBodyOut {t : SelTarget} (code : t.FrameCode) (frame : Frame t.Reg)
    (top : Nat) (entry state moved : t.State) : Prop where
  /-- restoring saved registers and deallocating the body runs within the frame -/
  runs :
    t.RunsIn (top - frame.stackBytes) top
      ((frame.savedRegs.zipIdx.flatMap fun (r, i) =>
          code.load r (frame.bodyBytes + t.wordBytes * i)) ++
        code.moveSp false (frame.bodyBytes + t.wordBytes * frame.savedRegs.length))
      state moved
  /-- the stack pointer now sits at the 16-byte frame record -/
  sp : t.regs moved t.sp = some (BitVec.ofNat t.wordBits (top - 16))
  /-- only saved registers, `sp`, and frame scratch were written, and no memory -/
  writes : t.Writes ((frame.savedRegs ++ code.scratch) ++ (t.sp :: code.scratch)) [] state moved
  /-- every saved register holds its entry value -/
  restored : ∀ r ∈ frame.savedRegs, t.regs moved r = t.regs entry r

/-- The first half of the epilogue restores the saved registers and moves `sp` up to the 16-byte
frame record. -/
private theorem leave_body {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    {c : LeaveCtx t} (req : LeaveReq code c) :
    ∃ moved, LeaveBodyOut code c.frame c.top c.entry c.state moved := by
  obtain ⟨fits, noWrap⟩ := req.start.fits
  have size :
    c.frame.stackBytes = c.frame.bodyBytes + t.wordBytes * c.frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, req.hwb]
  have := c.frame.stackBytes_aligned
  have := req.start.aligned
  have low :=
    ofNat_toNat_of_lt (wordBits := t.wordBits) (n := c.top - c.frame.stackBytes) (by omega)
  have body :=
    inBody_sub
      ⟨req.spState, noWrap, by omega, req.regions, req.start.writable, by omega, req.stateDefined⟩
  obtain ⟨restored, restores, restoredHeld⟩ :=
    facts.restores (offset := c.frame.bodyBytes) c.entry c.frame.savedRegs 0 c.state body
      (fun r h => req.start.held r (by simp [h])) fun j h => by
      have hj : t.wordBytes * (0 + j) + t.wordBytes ≤ t.wordBytes * c.frame.savedRegs.length := by
        rw [← Nat.mul_add_one]
        exact Nat.mul_le_mul_left t.wordBytes (by omega)
      rw [spotValue_slot_at
          ⟨req.spState, req.stateDefined, by
            rw [low]
            omega⟩,
        leave_word_eq req
          ⟨by
            rw [low]
            omega, by
            rw [low]
            omega⟩]
      exact req.head.saved j h
  obtain ⟨moved, hm⟩ :=
    facts.moveSp false (c.top - c.frame.stackBytes)
      (c.frame.bodyBytes + t.wordBytes * c.frame.savedRegs.length) restored (by omega)
      (by simpa using restores.straight.sp.trans req.spState)
  have move := hm.1
  have moveWrites := hm.2.1
  have spMoved := hm.2.2
  simp only [Bool.false_eq_true, ↓reduceIte,
    show
        c.top - c.frame.stackBytes + (c.frame.bodyBytes + t.wordBytes * c.frame.savedRegs.length) =
          c.top - 16
        by omega] at spMoved move
  refine
    ⟨moved,
      (straight_runsIn
            ⟨restores.straight, req.spState, noWrap, Nat.le_refl _, Nat.sub_le _ _⟩).append
        (move.widen (Nat.le_refl _) (by omega)),
      spMoved, restores.writes.trans moveWrites, fun r hs => ?_⟩
  rw [moveWrites.regs r (by simp [facts.kept r (req.start.held r (by simp [hs])).1]),
    restoredHeld r hs]

/-- Outcome of the second half of the epilogue, which restores `fp` and `ra` from the 16-byte
frame record and moves `sp` past it back to `top`. This is proof-only evidence. -/
private structure LeaveRecordOut {t : SelTarget} (code : t.FrameCode) (frame : Frame t.Reg)
    (top : Nat) (entry moved final : t.State) : Prop where
  /-- popping the record and moving `sp` to `top` runs within the frame -/
  runs :
    t.RunsIn (top - frame.stackBytes) top
      (([t.fp, code.ra].zipIdx.flatMap fun (r, i) => code.load r (0 + t.wordBytes * i)) ++
        code.moveSp false 16)
      moved final
  /-- the stack pointer is back at `top` -/
  sp : t.regs final t.sp = some (BitVec.ofNat t.wordBits top)
  /-- only `fp`, `ra`, `sp`, and frame scratch were written, and no memory -/
  writes : t.Writes (([t.fp, code.ra] ++ code.scratch) ++ (t.sp :: code.scratch)) [] moved final
  /-- `fp` and `ra` hold their entry values -/
  popped : ∀ r ∈ [t.fp, code.ra], t.regs final r = t.regs entry r

/-- Parameters for the second half of the epilogue after `leave_body` reaches `moved`. This is
data. -/
private structure LeaveRecCtx (t : SelTarget) where
  /-- base epilogue context -/
  base : LeaveCtx t
  /-- machine state after `leave_body` -/
  moved : t.State

/-- Preconditions for `leave_record`. This is proof-only evidence. -/
private structure LeaveRecReq {t : SelTarget} (code : t.FrameCode) (r : LeaveRecCtx t) : Prop where
  /-- base epilogue preconditions hold -/
  req : LeaveReq code r.base
  /-- `leave_body` completed to `r.moved` -/
  bodyOut : LeaveBodyOut code r.base.frame r.base.top r.base.entry r.base.state r.moved

/-- The second half of the epilogue restores `fp` and `ra` from the 16-byte frame record and pops
16 bytes. -/
private theorem leave_record {t : SelTarget} {code : t.FrameCode} (facts : code.Facts)
    {r : LeaveRecCtx t} (rr : LeaveRecReq code r) :
    ∃ final, LeaveRecordOut code r.base.frame r.base.top r.base.entry r.moved final := by
  rcases r with ⟨c, moved⟩
  rcases rr with ⟨req, bodyOut⟩
  dsimp only at req bodyOut ⊢
  obtain ⟨fits, noWrap⟩ := req.start.fits
  have size :
    c.frame.stackBytes = c.frame.bodyBytes + t.wordBytes * c.frame.savedRegs.length + 16 := by
    simp [Frame.stackBytes, Frame.rbpOffset, req.hwb]
  have := c.frame.stackBytes_aligned
  have := req.start.aligned
  have record := ofNat_toNat_of_lt (wordBits := t.wordBits) (n := c.top - 16) (by omega)
  have bodyMoved :=
    inBody_sub (size := 16)
      ⟨bodyOut.sp, noWrap, by omega, bodyOut.writes.regions.trans req.regions,
        writable_sub req.start.writable (by omega) (by omega), by omega,
        bodyOut.writes.defined req.stateDefined⟩
  have hwb8 : t.wordBytes ≤ 8 := facts.wordBytes_le
  obtain ⟨popped, pop, poppedHeld⟩ :=
    facts.restores (offset := 0) c.entry [t.fp, code.ra] 0 moved bodyMoved
      (fun r h => req.start.held r (List.subset_append_left _ _ h)) fun j h => by
      simp only [List.length_cons, List.length_nil] at h
      have hj : t.wordBytes * (0 + j) + t.wordBytes ≤ t.wordBytes * 2 := by
        rw [← Nat.mul_add_one]
        exact Nat.mul_le_mul_left t.wordBytes (by omega)
      rw [spotValue_slot_at
          ⟨bodyOut.sp, bodyMoved.defined, by
            rw [record]
            omega⟩,
        bodyOut.writes.mem_eq,
        leave_word_eq req
          ⟨by
            rw [record]
            omega, by
            rw [record]
            omega⟩]
      exact req.head.record j (by simpa using h)
  obtain ⟨final, hu⟩ :=
    facts.moveSp false (c.top - 16) 16 popped (by omega)
      (by simpa using pop.straight.sp.trans bodyOut.sp)
  have up := hu.1
  have upWrites := hu.2.1
  have spFinal := hu.2.2
  simp only [Bool.false_eq_true, ↓reduceIte, show c.top - 16 + 16 = c.top by omega] at spFinal up
  have h16 : c.top - c.frame.stackBytes ≤ c.top - 16 := by omega
  refine
    ⟨final,
      (straight_runsIn ⟨pop.straight, bodyOut.sp, noWrap, h16, Nat.sub_le _ _⟩).append
        (up.widen h16 (by omega)),
      spFinal, pop.writes.trans upWrites, fun r hr => ?_⟩
  have keep := facts.kept r (req.start.held r (List.subset_append_left _ _ hr)).1
  rw [upWrites.regs r (by simp [keep]), poppedHeld r hr]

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
  have start : EnterFrom code frame top entry :=
    ⟨spEntry, ⟨fits, noWrap⟩, aligned, writable, defined,
      facts.held_of ⟨⟨retAddr, retAt⟩, kept, saved⟩, saved⟩
  obtain ⟨headed', run, head⟩ :=
    facts.enter_core (code := code) (c := ⟨frame, top, entry⟩) hwb start
  obtain rfl := RunsIn.det ran run
  let lc : LeaveCtx t := ⟨frame, top, entry, headed, state⟩
  have lreq : LeaveReq code lc := ⟨hwb, start, head, spState, area, regions, stateDefined⟩
  obtain ⟨moved, bodyOut⟩ := facts.leave_body lreq
  obtain ⟨final, recOut⟩ := facts.leave_record (r := ⟨lc, moved⟩) ⟨lreq, bodyOut⟩
  have writes := bodyOut.writes.trans recOut.writes
  have back : ∀ r ∈ t.fp :: code.ra :: frame.savedRegs, t.regs final r = t.regs entry r :=
    fun r h => by
    have keep := facts.kept r (start.held r h).1
    by_cases hs : r ∈ frame.savedRegs
    · rw [recOut.writes.regs r (by simp [keep, facts.callee r (saved r hs)]), bodyOut.restored r hs]
    · exact recOut.popped r (by simpa [hs] using h)
  refine
    ⟨final, ?_, recOut.sp,
      facts.retAt_of _ _ _ retAt ((back _ (by simp)).trans (facts.retAt _ _ retAt)), fun r hr =>
      back r
        (by
          simp only [List.mem_cons] at hr ⊢
          rcases hr with rfl | hr
          · exact .inl rfl
          · exact .inr (.inr hr)),
      fun r notSp notSaved notScratch notReserved =>
      writes.regs r
        (by
          have ns : r ∉ code.scratch := fun h => notScratch (facts.scratch r h)
          simp only [List.mem_cons, not_or] at notSaved
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact
            ⟨⟨⟨notSaved.2, ns⟩, ⟨notSp, ns⟩⟩,
              ⟨⟨⟨notSaved.1, fun e =>
                    notReserved
                      (by
                        rw [e]
                        exact facts.raReserved)⟩,
                  ns⟩,
                ⟨notSp, ns⟩⟩⟩),
      writes.mem_eq, writes.defined stateDefined, writes.world, writes.exitStatus⟩
  rw [facts.leave frame hwb]
  exact bodyOut.runs.append recOut.runs

end FrameCode.Facts

end SelTarget

end Millipede.Backend
