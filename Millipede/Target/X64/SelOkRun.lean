module

public import Millipede.Target.X64.CallEntry

/-!
# Straight-line x86-64 code

`run` runs instructions one after another as `exec` does, and `straight_of_run` makes such a run
`Straight` when every instruction keeps `rsp`; `run_moveTo` runs a move between spots.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes)
open MachState (stored storeAt_some loadAt_stored_same8)

/-! ## Runs of straight-line code -/

/-- Whether an instruction runs as `exec` gives it and leaves `rsp` alone. -/
@[expose] public def keepsRsp : Instr → Bool
  | .movRR dst _ | .movRR32 dst _ | .movRI dst _ | .load64 dst _ | .load32 dst _ | .load16 dst _ |
    .load8 dst _ | .lea dst _ | .aluRR _ dst _ | .aluRI _ dst _ | .imulRR dst _ | .shiftCL _ dst |
    .shiftI _ dst _ | .rotl32CL dst | .rotl32I dst _ | .notR dst | .setcc _ dst => dst != .rsp
  | .store64 .. | .store32 .. | .store16 .. | .store8 .. | .div _ | .idiv _ | .mulR _ |
    .testRR .. => true
  | _ => false

/-- An instruction that `keepsRsp` accepts is plain. -/
public theorem ctl_of_keepsRsp {instr : Instr} (keeps : keepsRsp instr = true) : ctlOf instr = .plain := by
  cases instr <;> simp_all [keepsRsp, ctlOf]

/-- An instruction that `keepsRsp` accepts leaves `rsp` as it was. -/
private theorem execPlain_rsp {state next : MachState} {rip : BitVec 64} {instr : Instr}
    (keeps : keepsRsp instr = true) (ran : execPlain state rip instr = some next) :
    next.regs .rsp = state.regs .rsp := by
  cases instr <;> simp only [keepsRsp, bne_iff_ne, Bool.false_eq_true] at keeps <;>
    simp only [execPlain, MachState.store, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at ran
  all_goals
    first
    |
      (obtain ⟨_, _, _, ⟨_, _, hst⟩, rfl⟩ := ran;
       simp only [MachState.storeAt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst;
       obtain ⟨_, _, rfl⟩ := hst; rfl)
    |
      (split at ran <;> simp only [Option.bind_eq_some_iff] at ran <;>
          obtain ⟨_, _, _, _, ran⟩ := ran <;>
          split at ran <;>
          cases ran <;>
          simp [MachState.setReg])
    |
      (obtain ⟨_, _, _, _, rfl⟩ := ran;
       (try split) <;>
         first
         | rfl
         | simp [MachState.setReg, Ne.symm keeps])
    | (obtain ⟨_, _, rfl⟩ := ran; (try split) <;> simp [MachState.setReg, Ne.symm keeps])
    | (subst ran; simp [MachState.setReg, Ne.symm keeps])
    | (split <;> simp [MachState.setReg, Ne.symm keeps])

/-- Run instructions one after another as `exec` runs each, leaving `rip` as it is. -/
@[expose] public def run : List Instr → MachState → Option MachState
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

/-- **A run of instructions that `keepsRsp` accepts is straight.** -/
public theorem straight_of_run :
    ∀ {code : List Instr} {state final : MachState},
      code.all keepsRsp = true → run code state = some final → target.Straight code state final
  | [], _, _, _, ran => by
    cases ran; exact .nil _
  | instr :: rest, state, final, keeps, ran => by
    simp only [List.all_cons, Bool.and_eq_true] at keeps
    simp only [run_cons, Option.bind_eq_some_iff] at ran
    obtain ⟨middle, hexec, ran⟩ := ran
    exact
      .cons instr rest state middle final (ctl_of_keepsRsp keeps.1) hexec
        (execPlain_rsp keeps.1 hexec) (straight_of_run keeps.2 ran)

/-! ## What instructions write -/

/-- `Writes.trans` over x86-64's registers. -/
public theorem writes_trans {regs regs' : List Reg} {words words' : List Nat}
    {first second third : MachState} (one : target.Writes regs words first second)
    (two : target.Writes regs' words' second third) :
    target.Writes (regs ++ regs') (words ++ words') first third :=
  one.trans two

/-- `Writes.mono` over x86-64's registers. -/
public theorem writes_mono {regs regs' : List Reg} {words words' : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (subRegs : ∀ r ∈ regs, r ∈ regs')
    (subWords : ∀ w ∈ words, w ∈ words') : target.Writes regs' words' state next :=
  writes.mono subRegs subWords

/-- A register outside those written keeps its value. -/
public theorem writes_kept {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) {r : Reg} (h : r ∉ regs) :
    next.regs r = state.regs r :=
  writes.regs r h

/-- Code that writes no word leaves memory as it was. -/
public theorem writes_mem {regs : List Reg} {state next : MachState}
    (writes : target.Writes regs [] state next) : next.mem = state.mem :=
  writes.mem_eq

/-- Setting the next address and the flags writes nothing `Writes` tracks. -/
public theorem writes_ripFlags {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (rip : BitVec 64) (flags : Flags) :
    target.Writes regs words state
      { next with
        rip, flags } :=
  ⟨⟨writes.regs, writes.defRegs, writes.world, writes.exitStatus⟩, writes.bytes, writes.regions,
    writes.defined⟩

/-- Setting the next address writes nothing `Writes` tracks. -/
public theorem writes_rip {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (rip : BitVec 64) :
    target.Writes regs words state { next with rip } :=
  writes_ripFlags writes rip next.flags

/-- Setting a register to a value writes that register. -/
public theorem writes_setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    target.Writes ([r] : List Reg) [] state (state.setReg r value) :=
  ⟨⟨fun _ h =>
      ite_eq_right fun e =>
        h
          (by
            rw [e]; exact List.mem_singleton_self _),
      fun (other : Reg) (h : (state.regs other).isSome) =>
      show ((state.setReg r value).regs other).isSome by
        by_cases e : other = r <;> simp_all [MachState.setReg],
      rfl, rfl⟩,
    fun _ _ => rfl, rfl, fun h => h⟩

/-- A store of at most eight bytes writes its word. -/
private theorem writes_storedWidth {state : MachState} {count addr : Nat} (hle : count ≤ 8)
    (value : BitVec 64) : target.Writes [] [addr] state (stored state count addr value) :=
  ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ h =>
    SelTarget.writeNat_bytes_apart _ _
      (by
        have := h addr (by simp); simp [SelTarget.wordBytes, target] at this; omega),
    rfl, fun defined a => by
    show (if addr ≤ a ∧ a < addr + count then false else state.undef a) = false
    split; rfl; exact defined a⟩

/-- A store of a word writes its eight bytes. -/
public theorem writes_stored (state : MachState) (addr : Nat) (value : BitVec 64) :
    target.Writes [] [addr] state (stored state 8 addr value) :=
  writes_storedWidth (Nat.le_refl 8) value

/-! ## Loads and stores -/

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

/-! ## Moves -/

/-- The word of a Lin immediate is the immediate truncated to 64 bits. -/
public theorem ofNat_wordOf (value : Nat) :
    BitVec.ofNat 64 (Backend.wordOf value) = BitVec.ofNat 64 value :=
  BitVec.eq_of_toNat_eq (by simp [Backend.wordOf])

/-- A move into a register but `rsp` leaves the source's word there, writing nothing else. -/
public theorem run_moveTo_reg (d : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : target.srcValue state src = some value) :
    ∃ next,
      run (moveTo (.reg d) src) state = some next ∧
        next.regs d = some value ∧ target.Writes ([d] : List Reg) [] state next := by
  have w := writes_rip (writes_setReg state d value) state.rip
  rcases src with (s | offset) | imm
  · by_cases same : d = s
    · subst same; exact ⟨state, by simp [moveTo], held, (Writes.refl _).mono (by simp) (by simp)⟩
    · exact
        ⟨{ state.setReg d value with rip := state.rip }, by
          simp_all [moveTo, execPlain, SelTarget.srcValue, SelTarget.spotValue, target], by
          simp [MachState.setReg], w⟩
  · have held' : state.load 8 (slotMem offset) = some value :=
      (spotValue_slot state offset).symm.trans held
    exact
      ⟨{ state.setReg d value with rip := state.rip }, by simp [moveTo, execPlain, held'], by
        simp [MachState.setReg], w⟩
  · simp only [SelTarget.srcValue] at held
    exact
      ⟨{ state.setReg d (BitVec.ofNat 64 (Backend.wordOf imm)) with rip := state.rip }, by
        simp [moveTo, execPlain], by
        simp [MachState.setReg, ofNat_wordOf, ← held]; rfl, writes_rip (writes_setReg state d _) _⟩

/-- Storing a register to a writable frame word leaves its word there, writing only the word. -/
public theorem run_store {state : MachState} {offset a : Nat} {s : Reg} {value : BitVec 64}
    (addr : state.addr (slotMem offset) = some a) (writable : state.mem.writable a 8 = true)
    (held : state.regs s = some value) :
    ∃ next,
      run [.store64 (slotMem offset) s] state = some next ∧
        target.spotValue next (.slot offset) = some value ∧
        target.Writes ([] : List Reg) [a] state next := by
  refine
    ⟨{ stored state 8 a value with rip := state.rip }, by
      simp [execPlain, held, MachState.store, addr, storeAt_some value writable], ?_,
      writes_rip (writes_stored state a value) _⟩
  simp only [spotValue_slot, MachState.load]
  rw [show MachState.addr { stored state 8 a value with rip := state.rip } (slotMem offset) = some a
      from addr,
    Option.bind_eq_bind, Option.bind_some,
    show
      MachState.loadAt { stored state 8 a value with rip := state.rip } 8 a =
        (stored state 8 a value).loadAt 8 a
      from rfl,
    loadAt_stored_same8 state value writable];
  rfl

/-- **A move runs**, writing nothing but the destination and, for a word, `r11`. -/
public theorem run_moveTo {state : MachState} {rsp : BitVec 64} (sp : state.regs .rsp = some rsp)
    (dst : Spot) (src : Src) {value : BitVec 64} (held : target.srcValue state src = some value)
    (ok :
      ∀ offset,
        dst = .slot offset →
          rsp.toNat + offset + 8 < 2 ^ 64 ∧ state.mem.writable (rsp.toNat + offset) 8 = true) :
    ∃ next,
      run (moveTo dst src) state = some next ∧
        target.spotValue next dst = some value ∧
        ∃ regs : List Reg,
          target.Writes regs (target.spotWords rsp dst) state next ∧
            ∀ r ∈ regs, r ∈ target.spotRegs dst ∨ (r = .r11 ∧ ∃ offset, dst = .slot offset) := by
  cases dst with
  | reg d =>
    obtain ⟨next, ran, value, writes⟩ := run_moveTo_reg d src held
    exact ⟨next, ran, value, [d], writes, fun _ hr => .inl hr⟩
  | slot offset =>
    obtain ⟨fits, writable⟩ := ok offset rfl
    have through :
      moveTo (.slot offset) src = moveTo (.reg .r11) src ++ [.store64 (slotMem offset) .r11] →
        ∃ next,
          run (moveTo (.slot offset) src) state = some next ∧
            target.spotValue next (.slot offset) = some value ∧
            ∃ regs : List Reg,
              target.Writes regs (target.spotWords rsp (.slot offset)) state next ∧
                ∀ r ∈ regs,
                  r ∈ target.spotRegs (.slot offset) ∨
                    (r = .r11 ∧ ∃ o, (Spot.slot offset : Spot) = .slot o) := by
      intro hsplit
      obtain ⟨loaded, runL, valL, wL⟩ := run_moveTo_reg .r11 src held
      obtain ⟨final, runS, valS, wS⟩ :=
        run_store (state := loaded) (offset := offset)
          (addr_rsp ((writes_kept wL (r := .rsp) (by decide)).trans sp) (by omega))
          ((SelTarget.access_of_regions wL.regions _ _).2.trans writable) valL
      exact
        ⟨final, by rw [hsplit, run_append, runL, Option.bind_some, runS], valS, [.r11],
          writes_trans wL wS, fun r hr => .inr ⟨List.mem_singleton.mp hr, offset, rfl⟩⟩
    rcases src with (s | offset') | imm
    · obtain ⟨next, ran, v, w⟩ := run_store (addr_rsp sp (by omega)) writable held
      exact ⟨next, ran, v, [], w, fun _ hr => by cases hr⟩
    · by_cases same : offset = offset'
      · subst same;
        exact
          ⟨state, by simp [moveTo], held, [], (Writes.refl _).mono (by simp) (by simp), fun _ hr =>
            by cases hr⟩
      · exact through (by simp [moveTo, same])
    · exact through (by simp [moveTo])

/-! ## Bundled straight runs -/

/-- A straight run of instructions that leave `rsp` alone, paired with the registers and frame
words it writes. This is proof-only evidence. -/
public structure KRun (code : List Instr) (regs : List Reg) (words : List Nat) (state next : MachState) :
    Prop where
  /-- every instruction leaves `rsp` alone -/
  keeps : code.all keepsRsp = true
  /-- the instructions run to `next` -/
  ran : run code state = some next
  /-- only those registers and frame words are written -/
  writes : target.Writes regs words state next

/-- A `KRun` is a `SelTarget.Straight` run. -/
public theorem KRun.straight {code : List Instr} {regs : List Reg} {words : List Nat}
    {state next : MachState} (k : KRun code regs words state next) :
    target.Straight code state next :=
  straight_of_run k.keeps k.ran

/-- Two `KRun`s one after the other join into one. -/
public theorem KRun.append {c1 c2 : List Instr} {r1 r2 : List Reg} {w1 w2 : List Nat}
    {state mid next : MachState} (one : KRun c1 r1 w1 state mid) (two : KRun c2 r2 w2 mid next) :
    KRun (c1 ++ c2) (r1 ++ r2) (w1 ++ w2) state next :=
  ⟨by simp [one.keeps, two.keeps], by rw [run_append, one.ran, Option.bind_some, two.ran],
    one.writes.trans two.writes⟩

/-- One instruction that sets a register other than `rsp` and the flags runs as `KRun`. -/
public theorem KRun.setReg (instr : Instr) (state : MachState) (d : Reg) (v : BitVec 64) (fl : Flags)
    (keeps : keepsRsp instr = true)
    (ran :
      execPlain state state.rip instr =
        some
          { state.setReg d v with
            flags := fl, rip := state.rip }) :
    KRun [instr] [d] [] state
      { state.setReg d v with
        flags := fl, rip := state.rip } :=
  ⟨by simp [keeps], by simp [ran], writes_ripFlags (writes_setReg state d v) _ fl⟩

/-- One instruction that sets only the flags runs as `KRun`. -/
public theorem KRun.flags (instr : Instr) (state : MachState) (fl : Flags) (keeps : keepsRsp instr = true)
    (ran :
      execPlain state state.rip instr =
        some
          { state with
            flags := fl, rip := state.rip }) :
    KRun [instr] [] [] state
      { state with
        flags := fl, rip := state.rip } :=
  ⟨by simp [keeps], by simp [ran], writes_ripFlags (Writes.refl (t := target) state) _ fl⟩

/-- One store instruction of at most eight bytes runs as `KRun`. -/
public theorem KRun.store (instr : Instr) (state : MachState) {count : Nat} (hle : count ≤ 8) (addr : Nat)
    (v : BitVec 64) (keeps : keepsRsp instr = true)
    (ran :
      execPlain state state.rip instr = some { stored state count addr v with rip := state.rip }) :
    KRun [instr] [] [addr] state { stored state count addr v with rip := state.rip } :=
  ⟨by simp [keeps], by simp [ran], writes_rip (writes_storedWidth hle v) _⟩

/-- Moving a source into a register other than `rsp` runs as `KRun`. -/
public theorem KRun.ofMoveToReg (d : Reg) (notRsp : d ≠ .rsp) (src : Src) {state : MachState}
    {value : BitVec 64} (held : target.srcValue state src = some value) :
    ∃ next, KRun (moveTo (.reg d) src) [d] [] state next ∧ next.regs d = some value := by
  obtain ⟨next, ran, h, w⟩ := run_moveTo_reg d src held
  refine ⟨next, ⟨?_, ran, w⟩, h⟩
  rcases src with (s | o) | imm <;> simp only [moveTo] <;> (try split) <;> simp [keepsRsp, notRsp]

end Millipede.X64.Sel
