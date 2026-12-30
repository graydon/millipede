module

public import Millipede.Target.X64.CallEntry
public import Millipede.Backend.MachRun

/-!
# Straight-line x86-64 Hoare stepping

This module instantiates `Backend.MachRun`'s `StraightRun` and `StraightHoare` on `X64.target`.
`keepsRsp` identifies plain x86-64 instructions that preserve `rsp`, `StraightRun.ofRun` bridges
concrete `run` executions to `StraightRun`, `StraightRun.setReg`, `StraightRun.flags`, and
`StraightRun.store` lift single instructions, and `hoare_moveTo_reg`, `hoare_storeSlot`, and
`moveTo_runs` prove register and frame-slot moves.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes)
open MachState (stored storeAt_some loadAt_stored_same8)

/-! ## Plain instructions that preserve `rsp` -/

/-- Whether an instruction runs as `exec` gives it and leaves `rsp` alone. -/
@[expose]
public def keepsRsp : Instr → Bool
  | .movRR dst _ | .movRR32 dst _ | .movRI dst _ | .load64 dst _ | .load32 dst _ | .load16 dst _ |
    .load8 dst _ | .lea dst _ | .aluRR _ dst _ | .aluRI _ dst _ | .imulRR dst _ | .shiftCL _ dst |
    .shiftI _ dst _ | .rotl32CL dst | .rotl32I dst _ | .notR dst | .setcc _ dst => dst != .rsp
  | .store64 .. | .store32 .. | .store16 .. | .store8 .. | .div _ | .idiv _ | .mulR _ |
    .testRR .. => true
  | _ => false

/-- An instruction that `keepsRsp` accepts is plain. -/
public theorem ctl_of_keepsRsp {instr : Instr} (keeps : keepsRsp instr = true) :
    ctlOf instr = .plain := by cases instr <;> simp_all [keepsRsp, ctlOf]

/-- Executing `MachState.store` preserves `rsp`. -/
private theorem store_rsp {state next : MachState} {count : Nat} {mem : Mem} {val : BitVec 64}
    (hst : state.store count mem val = some next) : next.regs .rsp = state.regs .rsp := by
  simp only [MachState.store, MachState.storeAt, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at hst
  obtain ⟨_, _, h1⟩ := hst
  obtain ⟨_, _, rfl⟩ := h1
  rfl

/-- An instruction that `keepsRsp` accepts leaves `rsp` as it was. -/
private theorem execPlain_rsp {state next : MachState} {rip : BitVec 64} {instr : Instr}
    (keeps : keepsRsp instr = true) (ran : execPlain state rip instr = some next) :
    next.regs .rsp = state.regs .rsp := by
  cases instr <;> simp only [keepsRsp, bne_iff_ne, Bool.false_eq_true] at keeps <;>
    simp only [execPlain, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at ran
  case store64 | store32 | store16 |
    store8 =>
    obtain ⟨_, _, h1⟩ := ran
    obtain ⟨_, hst, rfl⟩ := h1
    have hr := store_rsp hst
    exact hr
  case div =>
    split at ran <;> simp only [Option.bind_eq_some_iff] at ran <;>
      · obtain ⟨_, _, h1⟩ := ran
        obtain ⟨_, _, hif⟩ := h1
        split at hif <;> cases hif
        simp [MachState.setReg]
  case idiv =>
    obtain ⟨_, _, rfl⟩ := ran
    simp [MachState.setReg]
  all_goals
    first
    | ( obtain ⟨_, _, h1⟩ := ran
        obtain ⟨_, _, rfl⟩ := h1
        (try split) <;>
          first
          | rfl
          | simp [MachState.setReg, Ne.symm keeps])
    | ( obtain ⟨_, _, rfl⟩ := ran
        (try split) <;> simp [MachState.setReg, Ne.symm keeps])
    | ( subst ran
        simp [MachState.setReg, Ne.symm keeps])
    | (split <;> simp [MachState.setReg, Ne.symm keeps])

/-- `run` executes a list of plain instructions in order, leaving `rip` unchanged. -/
@[expose]
public def run : List Instr → MachState → Option MachState
  | [], state => some state
  | instr :: rest, state => (execPlain state state.rip instr).bind (run rest)

/-- No instruction runs to the state itself. -/
@[simp]
public theorem run_nil (state : MachState) : run [] state = some state :=
  rfl

/-- A run of a list runs its first instruction, then the rest. -/
@[simp]
public theorem run_cons (instr : Instr) (rest : List Instr) (state : MachState) :
    run (instr :: rest) state = (execPlain state state.rip instr).bind (run rest) :=
  rfl

/-- A run of two lists one after the other runs the first, then the second. -/
public theorem run_append (first second : List Instr) (state : MachState) :
    run (first ++ second) state = (run first state).bind (run second) := by
  induction first generalizing state with
  | nil => rfl
  | cons instr rest ih => cases h : execPlain state state.rip instr <;> simp [h, ih]

/-- A run of instructions that `keepsRsp` accepts is straight. -/
public theorem straight_of_run :
    ∀ {code : List Instr} {state final : MachState},
      code.all keepsRsp = true → run code state = some final → target.Straight code state final
  | [], _, _, _, ran => by
    cases ran
    exact .nil _
  | instr :: rest, state, final, keeps, ran => by
    simp only [List.all_cons, Bool.and_eq_true] at keeps
    simp only [run_cons, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, hexec, ran⟩ := ran
    exact
      .cons instr rest state middle final (ctl_of_keepsRsp keeps.1) hexec
        (execPlain_rsp keeps.1 hexec) (straight_of_run keeps.2 ran)

/-! ## Primitive write effects and `StraightRun` constructors -/

/-- `Writes.trans` specialized to x86-64 registers. -/
public theorem writes_trans {regs regs' : List Reg} {words words' : List Nat}
    {first second third : MachState} (one : target.Writes regs words first second)
    (two : target.Writes regs' words' second third) :
    target.Writes (regs ++ regs') (words ++ words') first third :=
  one.trans two

/-- `Writes.mono` specialized to x86-64 registers. -/
public theorem writes_mono {regs regs' : List Reg} {words words' : List Nat}
    {state next : MachState} (writes : target.Writes regs words state next)
    (subRegs : ∀ r ∈ regs, r ∈ regs') (subWords : ∀ w ∈ words, w ∈ words') :
    target.Writes regs' words' state next :=
  writes.mono subRegs subWords

/-- A register outside those written keeps its value, specialized to x86-64 registers. -/
public theorem writes_kept {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) {r : Reg} (h : r ∉ regs) :
    next.regs r = state.regs r :=
  writes.regs r h

/-- Setting `rip` and `flags` writes nothing `Writes` tracks. -/
public theorem writes_ripFlags {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (rip : BitVec 64) (flags : Flags) :
    target.Writes regs words state
      { next with
        rip, flags } :=
  ⟨⟨writes.regs, writes.defRegs, writes.world, writes.exitStatus⟩, writes.bytes, writes.regions,
    writes.defined⟩

/-- Setting `rip` writes nothing `Writes` tracks. -/
public theorem writes_rip {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (rip : BitVec 64) :
    target.Writes regs words state { next with rip } :=
  writes_ripFlags writes rip next.flags

/-- Setting a register writes only that register. -/
public theorem writes_setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    target.Writes ([r] : List Reg) [] state (state.setReg r value) :=
  ⟨⟨fun _ h =>
      ite_eq_right fun e =>
        h
          (by
            rw [e]
            exact List.mem_singleton_self _),
      fun (other : Reg) (h : (state.regs other).isSome) =>
      show ((state.setReg r value).regs other).isSome by
        by_cases e : other = r <;> simp_all [MachState.setReg],
      rfl, rfl⟩,
    fun _ _ => rfl, rfl, fun h => h⟩

/-- A store of at most eight bytes writes only its word. -/
private theorem writes_storedWidth {state : MachState} {count addr : Nat} (hle : count ≤ 8)
    (value : BitVec 64) : target.Writes [] [addr] state (stored state count addr value) :=
  ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ h =>
    SelTarget.writeNat_bytes_apart _ _
      (by
        have haddr := h addr (by simp)
        simp [SelTarget.wordBytes, target] at haddr
        omega),
    rfl, fun defined a => by
    show (if addr ≤ a ∧ a < addr + count then false else state.undef a) = false
    split
    · rfl
    · exact defined a⟩

/-- A store of an eight-byte word writes only that word. -/
public theorem writes_stored (state : MachState) (addr : Nat) (value : BitVec 64) :
    target.Writes [] [addr] state (stored state 8 addr value) :=
  writes_storedWidth (Nat.le_refl 8) value

/-- Bridges a concrete `run` execution paired with `Writes` into `StraightRun`. -/
private theorem StraightRun.ofRun {code : List Instr} {fp : SelFootprint Reg} {src dst : MachState}
    (keeps : code.all keepsRsp = true) (ran : run code src = some dst)
    (writes : target.Writes fp.regs fp.words src dst) : StraightRun target code fp src dst :=
  ⟨straight_of_run keeps ran, writes⟩

/-- Any register distinct from `d` keeps its value across a single-register x86-64 `StraightRun`. -/
public theorem keptReg {code : List Instr} {d : Reg} {src dst : MachState}
    (h : StraightRun target code (.reg d) src dst) : ∀ r : Reg, r ≠ d → dst.regs r = src.regs r :=
  h.kept_reg

/-- Lifts a single plain instruction setting register `r` and `flags` into `StraightRun`. -/
public theorem StraightRun.setReg {instr : Instr} {r : Reg} {val : BitVec 64} {fl : Flags}
    {state : MachState}
    (h :
      keepsRsp instr = true ∧
        execPlain state state.rip instr =
          some
            { state.setReg r val with
              flags := fl, rip := state.rip }) :
    StraightRun target ([instr] : List Instr) (.reg r) state
      { state.setReg r val with
        flags := fl, rip := state.rip } :=
  StraightRun.ofRun (code := [instr]) (by simp [h.1])
    (by simp only [run_cons, run_nil, h.2, Option.bind_some])
    (writes_ripFlags (writes_setReg state r val) state.rip fl)

/-- Lifts a single plain instruction updating only `flags` into `StraightRun`. -/
public theorem StraightRun.flags {instr : Instr} {fl : Flags} {state : MachState}
    (keeps : keepsRsp instr = true)
    (ran :
      execPlain state state.rip instr =
        some
          { state with
            flags := fl, rip := state.rip }) :
    StraightRun target ([instr] : List Instr) .empty state
      { state with
        flags := fl, rip := state.rip } :=
  StraightRun.ofRun (code := [instr]) (by simp [keeps])
    (by simp only [run_cons, run_nil, ran, Option.bind_some])
    (writes_ripFlags (Writes.refl (t := target) state) state.rip fl)

/-- Preconditions for lifting a single plain store instruction of at most eight bytes into
`StraightRun`. This is proof-only evidence. -/
public structure StoreStepReady (instr : Instr) (count addr : Nat) (val : BitVec 64)
    (state : MachState) : Prop where
  /-- the store writes at most one 8-byte word -/
  fits : count ≤ 8
  /-- the instruction leaves `rsp` unchanged -/
  keeps : keepsRsp instr = true
  /-- executing `instr` updates `state` via `stored` -/
  ran : execPlain state state.rip instr = some { stored state count addr val with rip := state.rip }

/-- Lifts a single plain store instruction of at most eight bytes into `StraightRun`. -/
public theorem StraightRun.store {instr : Instr} {count addr : Nat} {val : BitVec 64}
    {state : MachState} (ready : StoreStepReady instr count addr val state) :
    StraightRun target ([instr] : List Instr) (.word addr) state
      { stored state count addr val with rip := state.rip } :=
  StraightRun.ofRun (code := [instr]) (by simp [ready.keeps])
    (by simp only [run_cons, run_nil, ready.ran, Option.bind_some])
    (writes_rip (writes_storedWidth ready.fits val) state.rip)

/-! ## Addresses, slots, and register predicates -/

/-- An allocatable register is neither `rsp` nor a scratch register. -/
public theorem allocatable_ne {r : Reg} (h : r ∈ regConv.allocatable) :
    r ≠ .rsp ∧ r ≠ .r10 ∧ r ≠ .r11 := by
  revert h
  cases r <;> decide

/-- `r10` and `r11` are scratch registers. -/
public theorem r10_r11_scratch : Reg.r10 ∈ regConv.scratch ∧ Reg.r11 ∈ regConv.scratch := by decide

/-- A spot a move may write is not `rsp`. -/
public theorem dstOk_ne_rsp {size : Nat} {dst : Spot} (ok : target.DstOk size dst) :
    ∀ d, dst = .reg d → d ≠ .rsp := by
  rintro d rfl
  rcases (ok : d ∈ regConv.allocatable ∨ d = .r10) with h | rfl
  · exact (allocatable_ne h).1
  · exact (by decide : Reg.r10 ≠ .rsp)

/-- The address of a word addressed from `rsp`, when it does not wrap. -/
public theorem addr_rsp {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    {offset : Nat} (fits : rsp.toNat + offset < 2 ^ 64) :
    state.addr (slotMem offset) = some (rsp.toNat + offset) :=
  MachState.addr_rsp held offset fits

/-- A frame word is the word of the operand `[rsp + offset]`. -/
public theorem spotValue_slot (state : MachState) (offset : Nat) :
    target.spotValue state (.slot offset) = state.load 8 (slotMem offset) := by
  have ofInt : BitVec.ofInt 64 (offset : Int) = BitVec.ofNat 64 offset :=
    BitVec.eq_of_toNat_eq (by simp)
  have hwbytes : target.wordBytes = 8 := rfl
  simp only [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, hwbytes, MachState.load,
    MachState.addr, slotMem, ofInt, MachState.loadAt]
  cases held : state.regs .rsp <;> simp [target, held]
  rename_i val
  have hadd : (val + BitVec.ofNat 64 offset).toNat = (val.toNat + offset) % 2 ^ 64 := by
    simp [BitVec.toNat_add]
  erw [hadd]
  cases loadWord 64 state.mem 8 _ <;> rfl

/-- The word of a Lin immediate is the immediate truncated to 64 bits. -/
public theorem ofNat_wordOf (value : Nat) :
    BitVec.ofNat 64 (Backend.wordOf value) = BitVec.ofNat 64 value :=
  BitVec.eq_of_toNat_eq (by simp [Backend.wordOf])

/-! ## Hoare rules for moves -/

/-- Moving any source into register `d ≠ rsp` satisfies `StraightHoare` writing only `d`. -/
public theorem hoare_moveTo_reg (d : Reg) (notRsp : d ≠ .rsp) (src : Src) {value : BitVec 64} :
    StraightHoare target (moveTo (.reg d) src) (.reg d)
      (fun s => target.srcValue s src = some value) (fun s => s.regs d = some value) := by
  intro state held
  rcases src with (s | offset) | imm
  · by_cases same : d = s
    · subst same
      simp only [moveTo, ↓reduceIte]
      exact
        ⟨state,
          (StraightRun.refl target state).mono
            ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
          held⟩
    · simp only [moveTo, same, ↓reduceIte]
      refine
        ⟨_,
          StraightRun.setReg (instr := .movRR d s) (r := d) (val := value) (fl := state.flags)
            ⟨by simp [keepsRsp, notRsp], ?_⟩,
          by simp [MachState.setReg]⟩
      simp_all [execPlain, SelTarget.srcValue, SelTarget.spotValue, target]
      rfl
  · have held' : state.load 8 (slotMem offset) = some value :=
      (spotValue_slot state offset).symm.trans held
    simp only [moveTo]
    refine
      ⟨_,
        StraightRun.setReg (instr := .load64 d (slotMem offset)) (r := d) (val := value) (fl :=
          state.flags) ⟨by simp [keepsRsp, notRsp], ?_⟩,
        by simp [MachState.setReg]⟩
    simp [execPlain, held']
    rfl
  · simp only [SelTarget.srcValue] at held
    have hval : BitVec.ofNat 64 imm = value := Option.some.inj held
    subst hval
    simp only [moveTo]
    refine
      ⟨_,
        StraightRun.setReg (instr := .movRI d (wordOf imm)) (r := d) (val :=
          BitVec.ofNat 64 (wordOf imm)) (fl := state.flags) ⟨by simp [keepsRsp, notRsp], rfl⟩,
        ?_⟩
    simp [MachState.setReg, ofNat_wordOf]

/-- Preconditions for storing a register into frame slot `[rsp + offset]` at writable address
`addr`. This is proof-only evidence. -/
public structure StoreSlotReady (offset addr : Nat) (src : Reg) (value : BitVec 64)
    (s : MachState) : Prop where
  /-- `[rsp + offset]` evaluates to `addr` -/
  addrEq : s.addr (slotMem offset) = some addr
  /-- the 8-byte word at `addr` is writable -/
  writable : s.mem.writable addr 8 = true
  /-- `src` holds `value` -/
  held : s.regs src = some value

/-- Storing register `src` to `[rsp + offset]` at writable address `addr` satisfies `StraightHoare`
writing only the word at `addr`. -/
public theorem hoare_storeSlot {offset addr : Nat} {src : Reg} {value : BitVec 64} :
    StraightHoare target [.store64 (slotMem offset) src] (.word addr)
      (StoreSlotReady offset addr src value)
      (fun s => target.spotValue s (.slot offset) = some value) := by
  intro state ready
  refine
    ⟨{ stored state 8 addr value with rip := state.rip },
      StraightRun.store
        ⟨Nat.le_refl 8, rfl, by
          simp [execPlain, ready.held, MachState.store, ready.addrEq,
            storeAt_some value ready.writable]⟩,
      ?_⟩
  simp only [spotValue_slot, MachState.load]
  rw [show
      ({ stored state 8 addr value with rip := state.rip } : MachState).addr (slotMem offset) =
        some addr
      from ready.addrEq,
    Option.bind_eq_bind, Option.bind_some,
    show
      ({ stored state 8 addr value with rip := state.rip } : MachState).loadAt 8 addr =
        (stored state 8 addr value).loadAt 8 addr
      from rfl,
    loadAt_stored_same8 state value ready.writable]
  rfl

/-- Preconditions for staging `src` through `r11` into frame slot `[rsp + offset]`. This is
proof-only evidence. -/
private structure SlotMoveReady (base value : BitVec 64) (offset : Nat) (src : Src)
    (s : MachState) : Prop where
  /-- `rsp` holds `base` -/
  sp : s.regs .rsp = some base
  /-- the slot word fits below `2 ^ 64` -/
  fits : base.toNat + offset + 8 < 2 ^ 64
  /-- the slot word is writable -/
  writable : s.mem.writable (base.toNat + offset) 8 = true
  /-- `src` evaluates to `value` -/
  held : target.srcValue s src = some value

/-- Staging `src` through `r11` and storing to `[rsp + offset]` satisfies `StraightHoare` writing
`r11` and the slot word. -/
private theorem hoare_moveTo_through {base value : BitVec 64} {offset : Nat} {src : Src}
    (hsplit :
      moveTo (.slot offset) src = moveTo (.reg .r11) src ++ [.store64 (slotMem offset) .r11]) :
    StraightHoare target (moveTo (.slot offset) src) ⟨[.r11], [base.toNat + offset]⟩
      (SlotMoveReady base value offset src)
      (fun s => target.spotValue s (.slot offset) = some value) := by
  intro state ready
  obtain ⟨loaded, r1, h11⟩ := hoare_moveTo_reg .r11 (by decide) src state ready.held
  have sp1 : loaded.regs .rsp = some base := r1.straight.sp.trans ready.sp
  have wr1 : loaded.mem.writable (base.toNat + offset) 8 = true :=
    (SelTarget.access_of_regions r1.writes.regions _ _).2.trans ready.writable
  have hfits := ready.fits
  obtain ⟨final, r2, hslot⟩ :=
    hoare_storeSlot (offset := offset) (addr := base.toNat + offset) (src := .r11) (value := value)
      loaded ⟨addr_rsp sp1 (by omega), wr1, h11⟩
  rw [hsplit]
  exact ⟨final, r1.append r2, hslot⟩

/-- A move runs, writing its destination and, for a frame word, `r11`. -/
public theorem moveTo_runs : target.MoveToRuns := by
  intro (base : BitVec 64) size (state : MachState) (dst : Spot) (src : Src) (value : BitVec 64)
    body ok _ held
  cases dst with
  | reg d =>
    obtain ⟨next, run, hval⟩ := hoare_moveTo_reg d (dstOk_ne_rsp ok d rfl) src state held
    exact ⟨next, run.straight, hval, [d], run.writes, fun _ hr => .inl hr⟩
  | slot offset =>
    have hsz : offset + 8 ≤ size := ok
    have hnoWrap : base.toNat + size < 2 ^ 64 := body.noWrap
    have hwr0 : state.mem.writable base.toNat size = true := body.writable
    have hwr : state.mem.writable (base.toNat + offset) 8 = true :=
      SelTarget.writable_sub hwr0 (by omega) (by omega)
    rcases src with (s | offset') | imm
    · obtain ⟨next, run, hval⟩ :=
        hoare_storeSlot (offset := offset) (addr := base.toNat + offset) (src := s) (value := value)
          state ⟨addr_rsp body.sp (by omega), hwr, held⟩
      exact ⟨next, run.straight, hval, [], run.writes, fun _ hr => nomatch hr⟩
    · by_cases same : offset = offset'
      · subst same
        refine
          ⟨state, ?_, held, [], (Writes.refl _).mono (by simp) (by simp), fun _ hr => nomatch hr⟩
        change target.Straight (moveTo (.slot offset) (.loc (.slot offset))) state state
        simp only [moveTo, ↓reduceIte]
        exact SelTarget.Straight.nil (t := target) state
      · obtain ⟨next, run, hval⟩ :=
          hoare_moveTo_through (base := base) (value := value) (offset := offset) (src :=
            .loc (.slot offset')) (by simp [moveTo, same]) state ⟨body.sp, by omega, hwr, held⟩
        exact
          ⟨next, run.straight, hval, [.r11], run.writes, fun r hr =>
            .inr (.inl ⟨List.mem_singleton.mp hr, offset, rfl⟩)⟩
    · obtain ⟨next, run, hval⟩ :=
        hoare_moveTo_through (base := base) (value := value) (offset := offset) (src := .imm imm)
          (by simp [moveTo]) state ⟨body.sp, by omega, hwr, held⟩
      exact
        ⟨next, run.straight, hval, [.r11], run.writes, fun r hr =>
          .inr (.inl ⟨List.mem_singleton.mp hr, offset, rfl⟩)⟩

end Millipede.X64.Sel
