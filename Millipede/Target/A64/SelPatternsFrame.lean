module

public import Millipede.Target.A64.SelPatternsOps
public import Millipede.Backend.SelReturn

/-!
# The AArch64 prologue, epilogue and system-call setup

`enter_runs` and `leave_runs` prove the head of the prologue and the epilogue but its return,
`setup_runs` the setup of a system call, and `pieces_noLabels` that no piece but a binary
operation defines a label.

The head of the prologue moves `sp` down by 16 and stores the frame record there, moves `sp` to the
body's in steps of at most 4080 bytes, `RunsIn.spSteps`, and stores the saved registers,
`Runs.saves`. `enter_core` says what it leaves, `Headed`: each word of the record and the save
area, `savedWords`, holds its register's value at entry. The epilogue loads them back,
`Runs.restores`, and since a run is determined by its start, `RunsIn.det`, the words `leave_runs`
finds are those `enter_core` describes. The setup of a system call is a parallel move to `x0` to
`x5`, `Backend.SelTarget.parallelMove_runs`, then the number into `x8`.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)
open Millipede.Lin (Loc)

/-! ## Memory and `sp` -/

/-- A word read depends only on the regions and its eight bytes. -/
theorem loadWord_congr {mem mem' : Memory} {addr : Nat} (regions : mem'.regions = mem.regions)
    (bytes : ∀ i, i < 8 → mem'.bytes (addr + i) = mem.bytes (addr + i)) :
    loadWord 64 mem' 8 addr = loadWord 64 mem 8 addr := by
  simp [loadWord, (SelTarget.access_of_regions regions _ _).1, SelTarget.readNat_congr bytes]

/-- A word apart from every word code writes reads as before. -/
theorem loadWord_kept {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) {addr : Nat}
    (apart : ∀ w ∈ words, addr + 8 ≤ w ∨ w + 8 ≤ addr) :
    loadWord 64 next.mem 8 addr = loadWord 64 state.mem 8 addr :=
  loadWord_congr writes.regions fun i _ => writes.bytes _ fun w hw => by
    have := apart w hw; omega

/-- A run without jumps is determined by its start. -/
theorem RunsIn.det {low high low' high' : Nat} : ∀ {code : List Instr} {state next next' : MachState},
    target.RunsIn low high code state next → target.RunsIn low' high' code state next' → next = next'
  | [], _, _, _, .nil _ _, .nil _ _ => rfl
  | _ :: _, _, _, _, .cons _ _ _ _ _ _ _ ran rest, .cons _ _ _ _ _ _ _ ran' rest' => by
    rw [ran] at ran'; cases ran'; exact RunsIn.det rest rest'

/-- A subtraction that does not wrap. -/
theorem ofNat_sub_ofNat {v k : Nat} (le : k ≤ v) (_ : v < 2 ^ 64) :
    BitVec.ofNat 64 v - BitVec.ofNat 64 k = BitVec.ofNat 64 (v - k) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_sub]; omega)

/-- Steps that move `sp` down, or up, keep it between its two ends. -/
theorem RunsIn.spSteps (down : Bool) {low high : Nat} (bound : high < 2 ^ 64) (steps : List Nat) :
    ∀ (state : MachState) (v : Nat), state.regs .sp = some (BitVec.ofNat 64 v) →
    (if down then low + steps.sum ≤ v ∧ v ≤ high else low ≤ v ∧ v + steps.sum ≤ high) →
    target.RunsIn low high (steps.map fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k)
      state (state.setReg .sp (BitVec.ofNat 64 (if down then v - steps.sum else v + steps.sum))) := by
  induction steps with
  | nil =>
    intro state v held within
    have : low ≤ v ∧ v ≤ high := by cases down <;> simp at within <;> omega
    simpa [MachState.setReg_self held] using SelTarget.RunsIn.nil (t := target) (low := low)
      (high := high) state ⟨_, held, by simp; omega, by simp; omega⟩
  | cons k rest ih =>
    intro state v held within
    have : low ≤ v ∧ v ≤ high := by cases down <;> simp at within <;> omega
    -- one step, then the rest from where it leaves `sp`
    let moved := if down then v - k else v + k
    have next := ih (state.setReg .sp (BitVec.ofNat 64 moved)) moved (by simp)
      (by cases down <;> simp [moved] at within ⊢ <;> omega)
    have sum : (if down then moved - rest.sum else moved + rest.sum) =
        (if down then v - (k :: rest).sum else v + (k :: rest).sum) := by
      cases down <;> simp [moved] <;> omega
    rw [MachState.setReg_setReg, sum] at next
    refine .cons _ _ _ _ _ ⟨_, held, by simp; omega, by simp; omega⟩ (by cases down <;> rfl) ?_ next
    cases down <;> simp at within
    · simp [execBasic, held, moved, BitVec.ofNat_add]; rfl
    · simp [execBasic, held, moved, ofNat_sub_ofNat (show k ≤ v by omega) (show v < 2 ^ 64 by omega)]
      rfl

/-- The steps `moveSp` moves `sp` by: steps of 4080 bytes and the rest. -/
def spStepsOf (bytes : Nat) : List Nat :=
  List.replicate (bytes / 4080) 4080 ++ if bytes % 4080 = 0 then [] else [bytes % 4080]

/-- `moveSp` moves `sp` by its steps, which add up to the bytes. -/
theorem moveSp_eq (down : Bool) (bytes : Nat) :
    moveSp down bytes =
      (spStepsOf bytes).map (fun k => if down then .subImm .sp .sp k else .addImm .sp .sp k) ∧
    (spStepsOf bytes).sum = bytes := by
  constructor
  · cases down <;> by_cases h : bytes % 4080 = 0 <;> simp [moveSp, spStepsOf, List.map_replicate, h]
  · simp only [spStepsOf]; split <;> simp <;> omega

/-! ## Saving and restoring registers -/

/-- The stores of registers to the words from `offset` past `sp`, the first of index `k`. -/
def saveCode (offset : Nat) (regs : List Reg) (k : Nat) : List Instr :=
  (regs.zipIdx k).flatMap fun (r, i) => [.str .w8 r .sp (offset + 8 * i)]

/-- The words of `saveCode` from `sp` at `base`, each with the register it saves. -/
def saveWords (base : Nat) (offset : Nat) (regs : List Reg) (k : Nat) : List (Nat × Reg) :=
  (regs.zipIdx k).map fun (r, i) => (base + offset + 8 * i, r)

/-- The words of `saveCode` lie in order from the word of index `k`. -/
theorem saveWords_within {base offset k : Nat} {regs : List Reg} :
    ∀ w ∈ saveWords base offset regs k,
      base + offset + 8 * k ≤ w.1 ∧ w.1 + 8 ≤ base + offset + 8 * (k + regs.length) := by
  intro w hw
  simp only [saveWords, List.mem_map] at hw
  obtain ⟨⟨_, i⟩, mem, rfl⟩ := hw
  have := List.le_snd_of_mem_zipIdx mem; have := List.snd_lt_add_of_mem_zipIdx mem
  simp at *; omega

/-- **The stores of registers each leave the register's value in its word.** -/
theorem Runs.saves {base : BitVec 64} {size offset : Nat} : ∀ (regs : List Reg) (k : Nat)
    (state : MachState), InBody target base size state → offset + 8 * (k + regs.length) ≤ size →
    (∀ r ∈ regs, (state.regs r).isSome) →
    ∃ next, Runs (saveCode offset regs k) [] ((saveWords base.toNat offset regs k).map (·.1))
        state next ∧
      ∀ w ∈ saveWords base.toNat offset regs k, loadWord 64 next.mem 8 w.1 = state.regs w.2
  | [], k, state, _, _, _ => ⟨state, Runs.nil .., by simp [saveWords]⟩
  | r :: rest, k, state, body, fits, defined => by
    obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp (defined r (by simp))
    have noWrap := body.noWrap
    simp only [List.length_cons] at fits
    have first := Runs.strSlot body held (offset := offset + 8 * k) (by omega)
    obtain ⟨next, run, holds⟩ := Runs.saves (offset := offset) rest (k + 1) _ (body.of_writes first.1.2 first.1.1.sp)
      (by omega) (fun r' h => by simpa [MachState.stored] using defined r' (by simp [h]))
    refine ⟨next, by simpa [saveCode, saveWords, Nat.add_assoc] using first.1.append run, ?_⟩
    simp only [saveWords, List.zipIdx_cons, List.map_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, fun w hw => by simpa [MachState.stored] using holds w hw⟩
    -- the first word is apart from the later ones
    rw [loadWord_kept run.2 fun w hw => by
      obtain ⟨w, mem, rfl⟩ := List.mem_map.mp hw; have := saveWords_within w mem; omega]
    rw [held, show base.toNat + offset + 8 * k = base.toNat + (offset + 8 * k) by omega,
      ← spotValue_slot_at (state := state.stored _ value) body.sp (by omega)]
    exact first.2

/-- The loads of registers from the words from `offset` past `sp`, the first of index `k`. -/
def restoreCode (offset : Nat) (regs : List Reg) (k : Nat) : List Instr :=
  (regs.zipIdx k).flatMap fun (r, i) => [.ldr .w8 r .sp (offset + 8 * i)]

/-- **The loads of registers each give the register the value its word holds.** -/
theorem Runs.restores {base : BitVec 64} {size offset : Nat} (old : Reg → BitVec 64) :
    ∀ (regs : List Reg) (k : Nat) (state : MachState), InBody target base size state →
    (∀ r ∈ regs, r ≠ .sp) →
    (∀ w ∈ (regs.zipIdx k), target.spotValue state (.slot (offset + 8 * w.2)) = some (old w.1)) →
    ∃ next, Runs (restoreCode offset regs k) regs [] state next ∧
      ∀ r ∈ regs, next.regs r = some (old r)
  | [], k, state, _, _, _ => ⟨state, Runs.nil .., by simp⟩
  | r :: rest, k, state, body, notSp, holds => by
    have first := Runs.ldrSlot body (notSp r (by simp)) (holds (r, k) (by simp))
    obtain ⟨next, run, loaded⟩ := Runs.restores (offset := offset) old rest (k + 1) _
      (body.of_writes first.2 first.1.sp) (fun r' h => notSp r' (by simp [h]))
      (fun w hw => by
        rw [← holds w (by simp [hw]), spotValue_slot, spotValue_slot]
        simp [Ne.symm (notSp r (by simp))])
    refine ⟨next, by simpa [restoreCode] using first.append run, fun r' hr' => ?_⟩
    by_cases later : r' ∈ rest
    · exact loaded r' later
    · obtain rfl : r' = r := by simpa [later] using hr'
      exact (run.2.regs r' later).trans (by simp)

/-! ## The prologue and the epilogue -/

/-- The words of the frame record and the save area that the head of the prologue fills from an
entry with `sp` at `top`, each with the register whose value at entry it holds. -/
def savedWords (frame : Frame) (top : Nat) : List (Nat × Reg) :=
  (top - 16, .x29) :: (top - 8, .x30) ::
    saveWords (top - frame.stackBytes) frame.bodyBytes frame.savedRegs 0

/-- An entry the head of the prologue runs from: `sp` at `top`, a multiple of 16 with the frame
below it writable, and the registers it saves holding values. This is proof-only evidence. -/
structure EnterFrom (frame : Frame) (top : Nat) (entry : MachState) : Prop where
  /-- `sp` is at `top` -/
  sp : entry.regs .sp = some (BitVec.ofNat 64 top)
  /-- the frame fits below `top`, which is below the end of the address space -/
  fits : frame.stackBytes ≤ top ∧ top < 2 ^ 64
  /-- `top` is a multiple of 16 -/
  aligned : top % 16 = 0
  /-- the frame may be written -/
  writable : entry.mem.writable (top - frame.stackBytes) frame.stackBytes = true
  /-- the registers it saves hold values -/
  defined : ∀ r ∈ Reg.x29 :: Reg.x30 :: frame.savedRegs, (entry.regs r).isSome
  /-- the saved registers are callee-saved -/
  saved : ∀ r ∈ frame.savedRegs, r ∈ regConv.calleeSaved

/-- What the head of the prologue leaves: it writes `sp`, `x29` and the words of `savedWords`,
each of which holds its register's value at entry. This is proof-only evidence. -/
structure Headed (frame : Frame) (top : Nat) (entry headed : MachState) : Prop where
  /-- what it writes -/
  writes : target.Writes [.sp, .x29] ((savedWords frame top).map (·.1)) entry headed
  /-- `sp` is the body's -/
  sp : headed.regs .sp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- `x29` holds a value -/
  fp : (headed.regs .x29).isSome
  /-- each word holds its register's value at entry -/
  saved : ∀ w ∈ savedWords frame top, loadWord 64 headed.mem 8 w.1 = entry.regs w.2

/-- **The head of the prologue runs** within the frame and leaves what `Headed` says. -/
theorem enter_core {frame : Frame} {top : Nat} {entry : MachState}
    (start : EnterFrom frame top entry) :
    ∃ headed, target.RunsIn (top - frame.stackBytes) top (enter frame) entry headed ∧
      Headed frame top entry headed := by
  have := frame.stackBytes_aligned
  have : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := rfl
  obtain ⟨fits, noWrap⟩ := start.fits
  have aligned := start.aligned
  obtain ⟨v29, h29⟩ := Option.isSome_iff_exists.mp (start.defined .x29 (by simp))
  obtain ⟨v30, h30⟩ := Option.isSome_iff_exists.mp (start.defined .x30 (by simp))
  have savedOk : ∀ r ∈ frame.savedRegs, r ≠ .sp ∧ r ≠ .x29 := fun r h => by
    have := start.saved r h; constructor <;> (intro e; subst e; simp [regConv] at this)
  -- push the frame record: `sp` down by 16, the two stores, and `x29` at the record
  have record : (BitVec.ofNat 64 (top - 16)).toNat = top - 16 := by simp; omega
  have sub := RunsIn.spSteps true (low := top - frame.stackBytes) noWrap [16] entry top start.sp
    (by simp; omega)
  simp only [List.map_cons, List.map_nil, ite_true, List.sum_cons, List.sum_nil, Nat.add_zero] at sub
  let e1 := entry.setReg .sp (BitVec.ofNat 64 (top - 16))
  have body1 : InBody target (BitVec.ofNat 64 (top - 16)) 16 e1 :=
    ⟨by simp [e1], by rw [record]; omega, SelTarget.writable_sub start.writable (by omega)
      (by omega), by omega, fun _ => rfl⟩
  have st29 := Runs.strSlot body1 (src := .x29) (value := v29) (by simp [e1, h29]) (offset := 0) (by omega)
  have st30 := Runs.strSlot (body1.of_writes st29.1.2 st29.1.1.sp) (src := .x30)
    (value := v30) (by simp [e1, MachState.stored, h30]) (offset := 8) (by omega)
  simp only [record, Nat.add_zero] at st29 st30
  let e3 := (e1.stored (top - 16) v29).stored (top - 16 + 8) v30
  have fp := Runs.setReg (instr := .addImm .x29 .sp 0) (state := e3)
    (value := BitVec.ofNat 64 (top - 16)) rfl (by simp [execBasic, e3, e1, MachState.stored]; rfl)
    (by decide)
  -- the rest of the frame
  have steps := moveSp_eq true (frame.bodyBytes + 8 * frame.savedRegs.length)
  have move := RunsIn.spSteps true (low := top - frame.stackBytes) noWrap
    (spStepsOf (frame.bodyBytes + 8 * frame.savedRegs.length))
    (e3.setReg .x29 (BitVec.ofNat 64 (top - 16))) (top - 16)
    (by simp [e3, e1, MachState.stored]) (by simp only [steps.2, ite_true]; omega)
  rw [← steps.1, steps.2,
    show top - 16 - (frame.bodyBytes + 8 * frame.savedRegs.length) = top - frame.stackBytes by
      omega] at move
  let e5 := (e3.setReg .x29 (BitVec.ofNat 64 (top - 16))).setReg .sp
    (BitVec.ofNat 64 (top - frame.stackBytes))
  have toNat5 : (BitVec.ofNat 64 (top - frame.stackBytes)).toNat = top - frame.stackBytes := by
    simp; omega
  have body5 : InBody target (BitVec.ofNat 64 (top - frame.stackBytes)) frame.stackBytes e5 :=
    ⟨by simp [e5], by rw [toNat5]; omega,
      by rw [toNat5]; exact (SelTarget.access_of_regions rfl _ _).2.trans start.writable,
      by rw [toNat5]; omega, fun _ => rfl⟩
  obtain ⟨headed, saves, savedHeld⟩ := Runs.saves (offset := frame.bodyBytes) frame.savedRegs 0 e5
    body5 (by omega) fun r h => by
      simpa [e5, e3, e1, MachState.stored, (savedOk r h).1, (savedOk r h).2] using
        start.defined r (by simp [h])
  rw [toNat5] at saves savedHeld
  -- the words the stores of the saved registers write are below the frame record
  have below : ∀ w ∈ (saveWords (top - frame.stackBytes) frame.bodyBytes frame.savedRegs 0).map
      (·.1), w + 8 ≤ top - 16 := fun w hw => by
    obtain ⟨w, mem, rfl⟩ := List.mem_map.mp hw; have := saveWords_within w mem; omega
  refine ⟨headed, ((sub.append ((st29.1.append (st30.1.append fp)).1.runsIn
    ⟨BitVec.ofNat 64 (top - 16), by simp [e1], by rw [record]; omega, by rw [record]; omega⟩)).append
    move).append (saves.1.runsIn ⟨_, body5.sp, by rw [toNat5]; omega, by rw [toNat5]; omega⟩), ?_⟩
  -- what it writes, and what the words hold
  have writes := ((((writes_setReg entry .sp _).trans (st29.1.2.trans st30.1.2)).trans fp.2).trans
    (writes_setReg _ .sp (BitVec.ofNat 64 (top - frame.stackBytes)))).trans saves.2
  have recordWritable : ∀ mem : Memory, mem.regions = entry.mem.regions → ∀ a, top - 16 ≤ a →
      a + 8 ≤ top → mem.writable a 8 = true := fun mem regions a low high =>
    (SelTarget.access_of_regions regions _ _).2.trans
      (SelTarget.writable_sub start.writable (by omega) (by omega))
  refine ⟨writes.mono (by simp) (fun w hw => by
      simp only [savedWords, List.map_cons, List.mem_cons]; simp at hw
      rcases hw with h | h | ⟨_, h⟩
      · exact .inl h
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (List.mem_map.mpr ⟨_, h, rfl⟩))),
    (saves.2.regs .sp (by simp)).trans (by simp [e5]),
    by rw [show headed.regs .x29 = e5.regs .x29 from saves.2.regs .x29 (by simp)]; simp [e5],
    fun w hw => ?_⟩
  simp only [savedWords, List.mem_cons] at hw
  rcases hw with rfl | rfl | hw
  · rw [loadWord_kept saves.2 fun w hw => by have := below w hw; omega]
    show loadWord 64 e3.mem 8 (top - 16) = entry.regs .x29
    rw [loadWord_kept st30.1.2 (by simp), h29]
    exact loadWord_writeNat (recordWritable _ rfl _ (by omega) (by omega)) v29
  · rw [loadWord_kept saves.2 fun w hw => by have := below w hw; omega]
    have := loadWord_writeNat (mem := (e1.stored (top - 16) v29).mem) (addr := top - 16 + 8)
      (recordWritable _ rfl _ (by omega) (by omega)) v30
    rw [show top - 8 = top - 16 + 8 by omega, h30]
    exact this
  · rw [savedHeld w hw]
    obtain ⟨⟨r, i⟩, mem, rfl⟩ := List.mem_map.mp hw
    have := savedOk r (List.fst_mem_of_mem_zipIdx mem)
    simp [e5, e3, e1, MachState.stored, this.1, this.2]

/-- **The head of the prologue moves `sp` to the body's**, writes only the saved area at the top
of the frame, and changes no register but `sp`, `x29` and scratch registers. -/
theorem enter_runs : ∀ (frame : Frame) state (top : Nat) (retAddr : BitVec 64),
    target.regs state target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) →
    target.retAt state retAddr → top < 2 ^ 64 →
    frame.stackBytes ≤ top → top % 16 = 0 →
    (target.mem state).writable (top - frame.stackBytes) frame.stackBytes = true →
    (∀ a, target.undef state a = false) → (∀ r ∈ target.keptRegs, (target.regs state r).isSome) →
    (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) →
    ∃ next, target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) state next ∧
      target.regs next target.sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) ∧
      (target.regs next target.fp).isSome ∧
      (∀ r, r ≠ target.sp → r ≠ target.fp → r ∉ target.kit.conv.scratch →
        target.regs next r = target.regs state r) ∧
      (∀ r, (target.regs state r).isSome → (target.regs next r).isSome) ∧
      (∀ a, inRange (top - frame.stackBytes + frame.bodyBytes)
          (frame.stackBytes - frame.bodyBytes) a = false →
        (target.mem next).bytes a = (target.mem state).bytes a) ∧
      (target.mem next).regions = (target.mem state).regions ∧ (∀ a, target.undef next a = false) ∧
      target.world next = target.world state ∧ target.exitStatus next = target.exitStatus state := by
  intro frame state top retAddr sp retAt noWrap fits aligned writable _ kept saved
  have start : EnterFrom frame top state := ⟨by simpa using sp, ⟨fits, noWrap⟩, aligned, writable,
    fun r h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact kept .x29 (by simp [SelTarget.keptRegs])
      · rw [show state.regs .x30 = some retAddr from retAt]; rfl
      · exact kept r (by simp [SelTarget.keptRegs, saved r h]), saved⟩
  obtain ⟨headed, run, head⟩ := enter_core start
  have := frame.stackBytes_aligned
  have : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := rfl
  refine ⟨headed, run, head.sp, head.fp, fun r notSp notFp _ => head.writes.regs r (by simp [*]),
    head.writes.defRegs, fun a outside => head.writes.bytes a fun w hw => ?_, head.writes.regions,
    fun _ => rfl, head.writes.world, head.writes.exitStatus⟩
  simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Nat.not_lt] at outside
  simp only [savedWords, List.map_cons, List.mem_cons] at hw
  rcases hw with rfl | rfl | hw
  · omega
  · omega
  · obtain ⟨w, mem, rfl⟩ := List.mem_map.mp hw; have := saveWords_within w mem; omega

/-- **The epilogue but its return gives `x29` and the saved registers their values at entry
back**, moves `sp` to the caller's and writes no memory, from a state whose saved area holds what
the head of the prologue left there. -/
theorem leave_runs : ∀ (frame : Frame) entry headed state (top : Nat) (retAddr : BitVec 64),
    target.regs entry target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) → top < 2 ^ 64 →
    frame.stackBytes ≤ top → top % 16 = 0 →
    (target.mem entry).writable (top - frame.stackBytes) frame.stackBytes = true →
    (∀ a, target.undef entry a = false) → (∀ r ∈ target.keptRegs, (target.regs entry r).isSome) →
    (∀ r ∈ frame.savedRegs, r ∈ target.kit.conv.calleeSaved) → target.retAt entry retAddr →
    target.RunsIn (top - frame.stackBytes) top (target.kit.enter frame) entry headed →
    target.regs state target.sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) →
    (∀ a, inRange (top - frame.stackBytes + frame.bodyBytes)
        (frame.stackBytes - frame.bodyBytes) a = true →
      (target.mem state).bytes a = (target.mem headed).bytes a) →
    (target.mem state).regions = (target.mem entry).regions → (∀ a, target.undef state a = false) →
    ∃ next, target.RunsIn (top - frame.stackBytes) top (target.kit.leave frame) state next ∧
      target.regs next target.sp = some (BitVec.ofNat 64 (top - target.retBytes)) ∧
      target.retAt next retAddr ∧
      (∀ r ∈ target.fp :: frame.savedRegs, target.regs next r = target.regs entry r) ∧
      (∀ r, r ≠ target.sp → r ∉ target.fp :: frame.savedRegs → r ∉ target.kit.conv.scratch →
        r ∉ target.kit.conv.reserved → target.regs next r = target.regs state r) ∧
      target.mem next = target.mem state ∧ (∀ a, target.undef next a = false) ∧
      target.world next = target.world state ∧ target.exitStatus next = target.exitStatus state := by
  intro frame entry headed state top retAddr sp noWrap fits aligned writable _ kept saved retAt ran
    spState bytes regions _
  have start : EnterFrom frame top entry := ⟨by simpa using sp, ⟨fits, noWrap⟩, aligned, writable,
    fun r h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact kept .x29 (by simp [SelTarget.keptRegs])
      · rw [show entry.regs .x30 = some retAddr from retAt]; rfl
      · exact kept r (by simp [SelTarget.keptRegs, saved r h]), saved⟩
  obtain ⟨headed', run, head⟩ := enter_core start
  obtain rfl := RunsIn.det run ran
  have := frame.stackBytes_aligned
  have : frame.stackBytes = frame.bodyBytes + 8 * frame.savedRegs.length + 16 := rfl
  have savedOk : ∀ r ∈ frame.savedRegs, r ≠ .sp ∧ r ≠ .x29 ∧ r ≠ .x30 := fun r h => by
    have := saved r h; refine ⟨?_, ?_, ?_⟩ <;> (intro e; subst e; simp [kit, moves, regConv] at this)
  have low : (BitVec.ofNat 64 (top - frame.stackBytes)).toNat = top - frame.stackBytes := by
    simp; omega
  -- each saved word reads in `state` as at the end of the head of the prologue
  have held : ∀ w ∈ savedWords frame top, loadWord 64 state.mem 8 w.1 = entry.regs w.2 :=
    fun w hw => by
      rw [← head.saved w hw]
      have : top - frame.stackBytes + frame.bodyBytes ≤ w.1 ∧ w.1 + 8 ≤ top := by
        simp only [savedWords, List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · simp; omega
        · simp; omega
        · have := saveWords_within w hw; omega
      exact loadWord_congr (regions.trans head.writes.regions.symm) fun i lt =>
        bytes _ (by simp [inRange]; omega)
  have body : InBody target (BitVec.ofNat 64 (top - frame.stackBytes)) frame.stackBytes state :=
    ⟨spState, by rw [low]; omega,
      by rw [low]; exact (SelTarget.access_of_regions regions _ _).2.trans writable,
      by rw [low]; omega, by assumption⟩
  -- the saved registers
  obtain ⟨restored, restores, restoredHeld⟩ := Runs.restores (offset := frame.bodyBytes)
    (fun r => (entry.regs r).getD 0) frame.savedRegs 0 state body (fun r h => (savedOk r h).1)
    fun ⟨r, i⟩ hw => by
      have := List.snd_lt_add_of_mem_zipIdx hw
      have word := held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
        (f := fun (r, i) => (top - frame.stackBytes + frame.bodyBytes + 8 * i, r)) hw)))
      obtain ⟨v, hv⟩ : ∃ v, entry.regs r = some v := Option.isSome_iff_exists.mp
        (kept r (by simp [SelTarget.keptRegs, saved _ (List.fst_mem_of_mem_zipIdx hw)]))
      rw [spotValue_slot_at spState (by rw [low]; simp at this; omega), low, ← Nat.add_assoc, word]
      simp [hv]
  -- `sp` up to the frame record, the record, and `sp` up past it
  have steps := moveSp_eq false (frame.bodyBytes + 8 * frame.savedRegs.length)
  have spRestored : restored.regs .sp = some (BitVec.ofNat 64 (top - frame.stackBytes)) :=
    (restores.2.regs .sp fun h => (savedOk _ h).1 rfl).trans spState
  have move := RunsIn.spSteps false (low := top - frame.stackBytes) noWrap
    (spStepsOf (frame.bodyBytes + 8 * frame.savedRegs.length)) restored _ spRestored
    (by simp only [steps.2]; simp; omega)
  rw [← steps.1, steps.2] at move
  simp only [Bool.false_eq_true, ite_false,
    show top - frame.stackBytes + (frame.bodyBytes + 8 * frame.savedRegs.length) = top - 16 by
      omega] at move
  let moved := restored.setReg .sp (BitVec.ofNat 64 (top - 16))
  have record : (BitVec.ofNat 64 (top - 16)).toNat = top - 16 := by simp; omega
  have memMoved : moved.mem = state.mem := restores.2.mem_eq
  have bodyMoved : InBody target (BitVec.ofNat 64 (top - 16)) 16 moved :=
    ⟨by simp [moved], by rw [record]; omega, by
      show moved.mem.writable _ 16 = true
      rw [record, memMoved]; exact (SelTarget.access_of_regions regions _ _).2.trans
        (SelTarget.writable_sub writable (by omega) (by omega)), by rw [record]; omega,
      fun _ => rfl⟩
  obtain ⟨v29, h29⟩ : ∃ v, entry.regs .x29 = some v :=
    Option.isSome_iff_exists.mp (kept .x29 (by simp [SelTarget.keptRegs]))
  have ld29 := Runs.ldrSlot bodyMoved (dst := .x29) (by decide) (offset := 0) (value := v29) (by
    rw [spotValue_slot_at bodyMoved.sp (by rw [record]; omega), record, memMoved, Nat.add_zero,
      held (top - 16, .x29) (by simp [savedWords])]; exact h29)
  have ld30 := Runs.ldrSlot (bodyMoved.of_writes ld29.2 ld29.1.sp) (dst := .x30) (by decide)
    (offset := 8) (value := retAddr) (by
      rw [spotValue_slot_at (state := moved.setReg .x29 v29) bodyMoved.sp
        (by rw [record]; omega), record, show top - 16 + 8 = top - 8 by omega]
      have := held (top - 8, .x30) (by simp [savedWords])
      rw [show entry.regs .x30 = some retAddr from retAt] at this
      exact (congrArg (loadWord 64 · 8 (top - 8)) memMoved).trans this)
  have add := RunsIn.spSteps false (low := top - frame.stackBytes) noWrap [16]
    ((moved.setReg .x29 v29).setReg .x30 retAddr) (top - 16) (by simp [moved]) (by simp; omega)
  simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, show top - 16 + 16 = top - 0 by omega] at add
  have writes := (((restores.2.trans (writes_setReg _ .sp _)).trans ld29.2).trans ld30.2).trans
    (writes_setReg _ .sp (BitVec.ofNat 64 (top - 0)))
  refine ⟨_, ((restores.1.runsIn ⟨_, spState, by rw [low]; omega, by rw [low]; omega⟩).append
    move).append (((ld29.append ld30).1.runsIn ⟨_, bodyMoved.sp, by rw [record]; omega,
      by rw [record]; omega⟩).append add), by simp, by simp, fun r hr => ?_,
    fun r notSp notSaved _ notReserved => writes.regs r ?_, writes.mem_eq, fun _ => rfl,
    writes.world, writes.exitStatus⟩
  · simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp [h29]
    · obtain ⟨v, hv⟩ : ∃ v, entry.regs r = some v :=
        Option.isSome_iff_exists.mp (kept r (by simp [SelTarget.keptRegs, saved r hr]))
      have := savedOk r hr
      simp [this.1, this.2.1, this.2.2, moved, restoredHeld r hr, hv]
  · simp only [List.mem_cons, not_or] at notSaved
    simp [kit, moves, regConv] at notReserved
    simp [notSp, notSaved.1, notSaved.2, notReserved]

/-! ## The setup of a system call -/

/-- What the setup of a system call accepts: a constant number the model supports with as many
arguments as the call passes, and moves of the arguments that the parallel move makes. -/
theorem syscallSetupWith_ok {ctx : SelCtx} {args : List Src} {code : List Instr}
    (selected : syscallSetupWith ctx args = .ok code) :
    ∃ number native rest, args = .imm number :: rest ∧
      Backend.genericCanonical native = some number ∧ linuxSyscallArity number = some rest.length ∧
      ∃ argCode, kit.parallelMove kit.temp (regMoves syscallArgRegs rest) = .ok argCode ∧
        code = argCode ++ movImm .x8 native := by
  rcases args with _ | ⟨(_ | _) | number, rest⟩ <;>
    simp only [syscallSetupWith, SelCtx.refuse, List.head?, bind, Except.bind,
      pure, Except.pure] at selected
  all_goals try (cases selected; done)
  split at selected
  · rename_i native arity hnative harity
    split at selected
    · split at selected
      · cases selected
      · rename_i argCode hmove; cases selected
        refine ⟨number, native, rest, rfl, ?_, by simp_all, argCode, by simp at hmove; exact hmove, rfl⟩
        unfold genericNumber at hnative; split at hnative <;> cases hnative <;> rfl
    · cases selected
  · cases selected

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

/-- What a parallel move needs of AArch64. -/
theorem moveLaws : target.MoveLaws :=
  ⟨fun base size state dst src value body ok _ held => moveTo_runs base size state dst src value body ok held,
    by decide, by decide, by decide⟩

/-- **The setup of a system call puts its number and arguments where `svc` reads them**,
changing only registers of the save order and scratch registers. -/
theorem setup_runs : ∀ (ctx : SelCtx) base state (args : List (Lin.Operand (Loc Reg))) code vals,
    target.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
    target.InBody base ctx.frame.stackBytes state → (∀ arg ∈ args, target.OperandOk ctx.frame arg) →
    (args.map ctx.src).mapM (target.srcValue state) = some vals →
    ∃ next, target.Straight code state next ∧ target.trapReady next vals ∧
      ∃ regs, target.Writes regs [] state next ∧
        ∀ r ∈ regs, r ∈ target.kit.saveOrder ∨ r ∈ target.kit.conv.scratch := by
  intro ctx base state args code vals selected body argsOk held
  obtain ⟨number, native, srcs, hsrcs, canonical, arity, argCode, moved, rfl⟩ :=
    syscallSetupWith_ok selected
  obtain ⟨first, rest, rfl, hfirst, rfl⟩ := List.map_eq_cons_iff.mp hsrcs
  obtain rfl : first = .imm number := by
    rcases first with (_ | _) | _ <;> simp [SelCtx.src, SelCtx.spot] at hfirst ⊢; exact hfirst
  simp only [List.length_map] at arity
  simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at held
  obtain ⟨_, first, restVals, restHeld, rfl⟩ := held
  simp only [SelCtx.src, SelTarget.srcValue, Option.some.injEq] at first; subst first
  have each := mapM_getElem restHeld
  -- the moves of the arguments, between spots that are apart
  let srcs := rest.map ctx.src
  let known : List Spot := srcs.filterMap fun | .loc s => some s | .imm _ => none
  have knownOk : ∀ s ∈ known, ∃ op ∈ rest, ctx.src op = .loc s := fun s hs => by
    obtain ⟨src, hsrc, e⟩ := List.mem_filterMap.mp hs
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hsrc
    rcases h : ctx.src op with _ | _ <;> rw [h] at e <;> cases e
    exact ⟨op, hop, h⟩
  have moveAt : ∀ m ∈ regMoves syscallArgRegs srcs, ∃ i, ∃ (h : i < srcs.length)
      (h' : i < syscallArgRegs.length), m = { dst := .reg syscallArgRegs[i], src := srcs[i] } := by
    intro m hm
    obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip, Prod.mk.injEq] at e
    simp only [List.length_zip, Nat.lt_min] at hi
    exact ⟨i, hi.2, hi.1, by rw [← e.1, ← e.2]⟩
  let place : target.MoveSpots :=
    { base, size := ctx.frame.stackBytes, known
      spots := .reg scratch0 :: (syscallArgRegs.map Spot.reg ++ known) }
  let store : Spot → BitVec 64 := fun s => (target.spotValue state s).getD 0
  have argRegs : ∀ r ∈ syscallArgRegs, r ∈ regConv.allocatable ∧ r ∉ regConv.scratch ∧
      r ∈ saveOrder ∧ r ≠ .x8 ∧ r ≠ scratch0 := by decide
  have evals : ∀ i (h : i < srcs.length) (h' : i < restVals.length),
      target.srcValue state srcs[i] = some restVals[i] ∧ srcs[i].eval store = restVals[i] := by
    intro i h h'
    have value := each.2 i (by simpa [srcs] using h) h'
    refine ⟨by simpa [srcs] using value, ?_⟩
    rcases e : srcs[i] with spot | imm <;> rw [e] at value <;>
      simp_all [Src.eval, store, SelTarget.srcValue]
  obtain ⟨final, run, done⟩ := SelTarget.parallelMove_runs moveLaws place _
    { tempIn := List.mem_cons_self ..
      distinct := by
        have : (regMoves syscallArgRegs srcs).map (·.dst) =
            ((syscallArgRegs.zip srcs).map Prod.fst).map Spot.reg := by simp [regMoves]
        rw [this]
        exact List.Pairwise.map Spot.reg (fun _ _ h e => h (Spot.reg.inj e))
          (SelTarget.nodup_zip_fst (by decide) srcs)
      noTemp := fun m hm e => by
        obtain ⟨i, h, h', rfl⟩ := moveAt m hm
        exact (argRegs _ (List.getElem_mem h')).2.2.2.2 (Spot.reg.inj e)
      srcsKnown := fun m hm s e => by
        obtain ⟨i, h, h', rfl⟩ := moveAt m hm
        exact List.mem_filterMap.mpr ⟨_, List.getElem_mem h, by simp only at e; simp [e]⟩ }
    (store := store)
    { apart :=
        { regs := fun r hr => by
            simp only [place, List.mem_cons, List.mem_append, List.mem_map] at hr
            rcases hr with e | ⟨_, mem, e⟩ | hr
            · exact .inr (Spot.reg.inj e)
            · cases e; exact .inl (argRegs r mem).2.1
            · obtain ⟨op, hop, e⟩ := knownOk _ hr
              have := operand_reg (argsOk op (by simp [hop])) r e
              have : r ∉ regConv.scratch := by simpa using ((regConv_ok r).1 (by simpa using this)).1
              exact .inl this
          apart := fun o o' ho ho' ne fits => by
            have slot : ∀ o, Spot.slot o ∈ place.spots → ∃ n, n < ctx.frame.spillSlots ∧
                o = ctx.frame.spillOffset n := fun o h => by
              simp only [place, List.mem_cons, List.mem_append, List.mem_map] at h
              rcases h with e | ⟨_, -, e⟩ | h
              · cases e
              · cases e
              · obtain ⟨op, hop, e⟩ := knownOk _ h
                have ok := argsOk op (by simp [hop])
                rcases op with (_ | n) | _ <;> simp [SelCtx.src, SelCtx.spot] at e
                exact ⟨n, ok, e.symm⟩
            obtain ⟨n, hn, rfl⟩ := slot o ho
            obtain ⟨n', hn', rfl⟩ := slot o' ho'
            have := ctx.frame.spill_below_data n hn
            have := (SelTarget.dataOffset_le ctx.frame).2
            have := (SelTarget.dataOffset_le ctx.frame).1
            have := body.noWrap
            change (base + _).toNat + 8 ≤ base.toNat + _ ∨ base.toNat + _ + 8 ≤ (base + _).toNat
            rw [SelTarget.wordAt_addr _ (by omega)]
            have : n ≠ n' := fun e => ne (by rw [e])
            simp only [Frame.spillOffset]; omega }
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := moveAt m hm
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (List.getElem_mem h')))
      dstOk := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := moveAt m hm
        exact .inl (argRegs _ (List.getElem_mem h')).1
      holds := fun s hs => by
        obtain ⟨op, hop, e⟩ := knownOk s hs
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hop
        have := (evals i (by simpa [srcs] using hi) (by have := each.1; simp at this; omega)).1
        simp only [srcs, List.getElem_map, e, SelTarget.srcValue] at this
        simp [store, this]
      body := body }
    moved
  -- then the number
  have x8 := Runs.movImm (dst := .x8) (by decide) final native
  have small : number < 2 ^ 64 := by
    unfold linuxSyscallArity at arity; split at arity <;> first | omega | cases arity
  have lengths : srcs.length = restVals.length := each.1
  obtain ⟨regs, writes, which⟩ := done.writes
  refine ⟨_, run.append x8.1, ⟨BitVec.ofNat 64 number, restVals, native, rfl,
    by simp [Nat.mod_eq_of_lt small, canonical], by simp,
    by simp [Nat.mod_eq_of_lt small, arity]; simpa [srcs] using lengths, fun i h h' => ?_⟩,
    regs ++ [.x8], (writes.trans x8.2).mono (by simp) (fun w hw => by
      simp only [List.append_nil, List.mem_flatMap, List.mem_map] at hw
      obtain ⟨_, ⟨m, hm, rfl⟩, hw⟩ := hw
      obtain ⟨i, h, h', rfl⟩ := moveAt m hm
      simp [SelTarget.spotWords] at hw),
    fun r hr => ?_⟩
  · have hlen : i < (regMoves syscallArgRegs srcs).length := by simp [regMoves]; omega
    have := done.dsts _ (List.getElem_mem hlen)
    simp only [regMoves, List.getElem_map, List.getElem_zip] at this
    rw [(evals i (by omega) h).2] at this
    simpa [SelTarget.spotValue, (argRegs _ (List.getElem_mem h')).2.2.2.1] using this
  · rcases List.mem_append.mp hr with hr | hr
    · rcases which r hr with h | h
      · obtain ⟨d, hd, hr'⟩ := List.mem_flatMap.mp h
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
        obtain ⟨i, h, h', rfl⟩ := moveAt m hm
        simp only [SelTarget.spotRegs, List.mem_singleton] at hr'; subst hr'
        exact .inl (argRegs _ (List.getElem_mem h')).2.2.1
      · exact .inr h
    · simp at hr; subst hr; exact .inl (by decide)

/-! ## Labels -/

/-- A move has no label instruction. -/
theorem label_not_mem_moveTo (dst : Spot) (src : Src) (l : Nat) : Instr.label l ∉ moveTo dst src :=
  fun h => moveTo_plain dst src _ h l rfl

/-- Code without a label instruction defines no label. -/
theorem noLabels_of {code : List Instr} (none : ∀ l, Instr.label l ∉ code) : target.NoLabels code :=
  fun instr mem l e => none l (by rw [target_ctl_label] at e; exact e ▸ mem)

/-- **The pieces other than binary operations and labels define no label.** -/
theorem pieces_noLabels : ∀ (ctx : SelCtx), (∀ dst total code,
      target.kit.frameAddr ctx dst total = .ok code → target.NoLabels code) ∧
    (∀ dst width addr offset code, target.kit.load ctx dst width addr offset = .ok code →
      target.NoLabels code) ∧
    (∀ width addr offset src code, target.kit.store ctx width addr offset src = .ok code →
      target.NoLabels code) ∧
    (∀ src l, target.NoLabels (target.kit.jnz src l)) ∧
    (∀ cmp lhs rhs l, target.NoLabels (target.kit.jcmp cmp lhs rhs l)) ∧
    (∀ args code, target.kit.syscallSetup ctx args = .ok code → target.NoLabels code) ∧
    target.NoLabels target.kit.trapPost ∧ (∀ frame, target.NoLabels (target.kit.enter frame)) ∧
    (∀ frame, target.NoLabels (target.kit.leave frame)) := by
  intro ctx
  have notToReg := label_not_mem_toReg
  have notMove := label_not_mem_moveTo
  have notAddress : ∀ width base offset l, Instr.label l ∉ (addressFor width base offset).code := by
    intro width base offset l; simp only [addressFor]; split <;> (try split) <;> simp [A64.movImm]
  have notCompare : ∀ lhs rhs l, Instr.label l ∉ A64.compare lhs rhs := by
    intro lhs rhs l; simp only [A64.compare]; split <;> (try split) <;> simp [A64.movImm, notToReg]
  have notMoveSp : ∀ down bytes l, Instr.label l ∉ A64.moveSp down bytes := by
    intro down bytes l; rw [(moveSp_eq down bytes).1]; cases down <;> simp
  refine ⟨fun dst total code sel => ?_, fun dst width addr offset code sel => ?_,
    fun width addr offset src code sel => ?_, fun src l => noLabels_of fun l' => ?_,
    fun cmp lhs rhs l => noLabels_of fun l' => ?_, fun args code sel => ?_,
    noLabels_of fun l => by simp [kit], fun frame => noLabels_of fun l => ?_,
    fun frame => noLabels_of fun l => ?_⟩
  · cases sel; exact noLabels_of fun l => by
      simp only [selectFrameAddr, finish]; split <;> simp [A64.movImm, notMove]
  · cases sel; exact noLabels_of fun l => by simp [selectLoad, finish, notToReg, notMove, notAddress]
  · cases sel; exact noLabels_of fun l => by simp [selectStore, notToReg, notAddress]
  · simp [kit, notToReg]
  · simp [kit, notToReg, notCompare]
  · obtain ⟨_, native, _, _, _, _, argCode, moved, rfl⟩ := syscallSetupWith_ok sel
    obtain ⟨seq, -, rfl⟩ := SelTarget.parallelMove_seq (t := target) moved
    exact noLabels_of fun l => by simp [MoveKit.movesCode, notMove, A64.movImm]
  · simp [kit, A64.enter, pushRecord, notMoveSp]
  · simp [kit, A64.leave, notMoveSp]

end Millipede.A64
