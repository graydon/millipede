module

public import Millipede.Target.X64.CallEntry
public import Millipede.Backend.MachRun

/-!
# Straight-line x86-64 symbolic execution and Hoare stepping

This module instantiates `Backend.MachRun`'s `StraightRun` and `StraightHoare` on `X64.target`
and provides the pure-register straight-line evaluator `straightExec` with write analysis
`pureWrites`/`codeWrites` and soundness theorems `StraightRun.of_straight`,
`StraightRun.of_straight_post`, and `StraightHoare.of_straight`. It also provides
`StraightRun.store`, `mapM_regs_take`, `hoare_moveTo_reg`, `hoare_condCopy`, `hoare_storeSlot`,
and `moveTo_runs`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes)
open MachState (stored storeAt_some loadAt_stored_same8)

/-! ## Primitive write effects and `straightExec` -/

/-- Setting `rip` and `flags` writes nothing `Writes` tracks. -/
public theorem writes_ripFlags {regs : List Reg} {words : List Nat} {state next : MachState}
    (writes : target.Writes regs words state next) (rip : BitVec 64) (flags : Flags) :
    target.Writes regs words state
      { next with
        rip, flags } :=
  ⟨⟨writes.regs, writes.defRegs, writes.world, writes.exitStatus⟩, writes.bytes, writes.regions,
    writes.defined⟩

/-- Setting a register writes only that register. -/
public theorem writes_setReg (state : MachState) (r : Reg) (value : BitVec 64) :
    target.Writes ([r] : List Reg) [] state (state.setReg r value) :=
  ⟨⟨fun other h =>
      ite_eq_right fun e =>
        h
          (by
            rw [e]
            exact List.mem_singleton_self _),
      fun (other : Reg) (h : (state.regs other).isSome) => by
      show ((state.setReg r value).regs other).isSome
      by_cases e : other = r <;> simp_all [MachState.setReg], rfl, rfl⟩,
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

/-- Registers written by a non-store plain instruction that leaves `rsp` unchanged. -/
@[expose]
public def pureWrites : Instr → Option (List Reg)
  | .movRR d _ | .movRR32 d _ | .movRI d _ | .load64 d _ | .load32 d _ | .load16 d _ | .load8 d _ |
    .lea d _ | .imulRR d _ | .shiftCL _ d | .shiftI _ d _ | .rotl32CL d | .rotl32I d _ | .notR d |
    .setcc _ d => if d != .rsp then some [d] else none
  | .aluRR op d _ | .aluRI op d _ =>
    if d != .rsp then some (if op == .cmp then [] else [d]) else none
  | .testRR _ _ => some []
  | .div _ | .idiv _ | .mulR _ => some [.rax, .rdx]
  | _ => none

/-- Registers written by a list of non-store plain instructions that leave `rsp` unchanged. -/
@[expose]
public def codeWrites (code : List Instr) : Option (List Reg) :=
  (code.mapM pureWrites).map List.flatten

/-- A singleton list's `codeWrites` equals its instruction's `pureWrites`. -/
@[simp]
public theorem codeWrites_singleton (instr : Instr) : codeWrites [instr] = pureWrites instr := by
  simp only [codeWrites, List.mapM_cons, List.mapM_nil, pure, bind]
  cases pureWrites instr <;> simp

/-- Executes a list of plain instructions in order, leaving `rip` unchanged. -/
@[expose]
public def straightExec : List Instr → MachState → Option MachState
  | [], state => some state
  | instr :: rest, state => (execPlain state state.rip instr).bind (straightExec rest)

/-- Machine state reached by applying an ALU operation to `lhs` and `rhs` into `dst`. -/
private def aluNext (state : MachState) (op : AluOp) (dst : Reg) (lhs rhs : BitVec 64) :
    MachState :=
  let res := op.eval lhs rhs
  {
    (match res.value with
    | some v => state.setReg dst v
    | none => state) with
    flags := res.flags, rip := state.rip }

/-- Preservation of `rsp` and register-only writes for one pure instruction step. This is
proof-only evidence. -/
private structure PureRegsWritten (rs : List Reg) (state next : MachState) : Prop where
  /-- `rsp` is preserved across the step -/
  sp : next.regs .rsp = state.regs .rsp
  /-- only the registers in `rs` and no memory words are written -/
  writes : target.Writes rs [] state next

/-- One ALU instruction accepted by `pureWrites` preserves `rsp` and writes only its listed
registers. -/
private theorem alu_pureWrites {state : MachState} {op : AluOp} {dst : Reg} {lhs rhs : BitVec 64}
    (ne : dst ≠ .rsp) :
    PureRegsWritten (if op == .cmp then [] else [dst]) state (aluNext state op dst lhs rhs) := by
  cases op
  case cmp => exact ⟨rfl, writes_ripFlags (Writes.refl (t := target) state) state.rip _⟩
  all_goals
    exact
      ⟨by simp [aluNext, AluOp.eval, MachState.setReg, Ne.symm ne],
        writes_ripFlags (writes_setReg state dst _) state.rip _⟩

/-- Setting a single non-`rsp` register writes only `[d]` and preserves `rsp`. -/
private theorem singleReg_writes {state : MachState} {d : Reg} (ne : d ≠ .rsp) (v : BitVec 64)
    (f : Flags) :
    PureRegsWritten [d] state
      { state.setReg d v with
        rip := state.rip, flags := f } :=
  ⟨by simp [MachState.setReg, Ne.symm ne], writes_ripFlags (writes_setReg ..) ..⟩

/-- Setting `rax` and `rdx` writes only `[rax, rdx]` and preserves `rsp`. -/
private theorem raxRdx_writes {state : MachState} (a b : BitVec 64) (f : Flags) :
    PureRegsWritten [.rax, .rdx] state
      { (state.setReg .rax a).setReg .rdx b with
        rip := state.rip, flags := f } :=
  ⟨by simp [MachState.setReg],
    writes_ripFlags ((writes_setReg state .rax a).trans (writes_setReg _ .rdx b)) ..⟩

/-- Outcome of stepping a single non-store plain instruction accepted by `pureWrites`. This is
proof-only evidence. -/
private structure PureWriteStep (instr : Instr) (rs : List Reg) (state next : MachState) :
    Prop where
  /-- the instruction has plain control flow -/
  plain : ctlOf instr = .plain
  /-- `rsp` is preserved and only `rs` is written -/
  written : PureRegsWritten rs state next

/-- Any single instruction accepted by `pureWrites` is plain, preserves `rsp`, and writes only
its listed registers and no memory. -/
private theorem execPlain_pureWrites {state next : MachState} {instr : Instr} {rs : List Reg}
    (hw : pureWrites instr = some rs) (ran : execPlain state state.rip instr = some next) :
    PureWriteStep instr rs state next := by
  cases instr <;> simp only [pureWrites, bne_iff_ne, Option.some.injEq, reduceCtorEq] at hw <;>
    simp only [execPlain, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at ran
  case movRI | movRR | movRR32 | load64 | load32 | load16 | load8 | lea | imulRR | shiftCL |
    shiftI | rotl32CL | rotl32I | notR |
    setcc =>
    split at hw <;> simp only [Option.some.injEq, reduceCtorEq] at hw
    subst hw
    rename_i ne
    first
    | ( obtain ⟨_, _, h1⟩ := ran
        obtain ⟨_, _, rfl⟩ := h1
        exact ⟨rfl, singleReg_writes ne _ _⟩)
    | ( obtain ⟨_, _, rfl⟩ := ran
        exact ⟨rfl, singleReg_writes ne _ _⟩)
    | ( subst ran
        exact ⟨rfl, singleReg_writes ne _ _⟩)
  case aluRR | aluRI =>
    split at hw <;> simp only [Option.some.injEq, reduceCtorEq] at hw
    subst hw
    rename_i ne
    first
    | ( obtain ⟨_, _, h1⟩ := ran
        obtain ⟨_, _, rfl⟩ := h1
        exact ⟨rfl, alu_pureWrites ne⟩)
    | ( obtain ⟨_, _, rfl⟩ := ran
        exact ⟨rfl, alu_pureWrites ne⟩)
  case testRR =>
    subst hw
    obtain ⟨_, _, h1⟩ := ran
    obtain ⟨_, _, rfl⟩ := h1
    exact ⟨rfl, ⟨rfl, writes_ripFlags (Writes.refl (t := target) state) ..⟩⟩
  case div =>
    subst hw
    split at ran <;> simp only [Option.bind_eq_some_iff] at ran <;>
      · obtain ⟨_, _, h1⟩ := ran
        obtain ⟨_, _, hif⟩ := h1
        split at hif <;> cases hif
        exact ⟨rfl, raxRdx_writes _ _ _⟩
  case idiv =>
    subst hw
    obtain ⟨_, _, rfl⟩ := ran
    exact ⟨rfl, raxRdx_writes _ _ _⟩
  case mulR =>
    subst hw
    obtain ⟨_, _, h1⟩ := ran
    obtain ⟨_, _, rfl⟩ := h1
    exact ⟨rfl, raxRdx_writes _ _ _⟩

/-! ## `StraightRun` and `StraightHoare` constructors -/

/-- Any register distinct from `d` keeps its value across a single-register x86-64 `StraightRun`. -/
public theorem keptReg {code : List Instr} {d : Reg} {src dst : MachState}
    (h : StraightRun target code (.reg d) src dst) : ∀ r : Reg, r ≠ d → dst.regs r = src.regs r :=
  h.kept_reg

/-- Soundness of `straightExec`: any non-store plain instruction list accepted by `codeWrites` and
evaluated by `straightExec` forms a `StraightRun` writing only its computed register list. -/
public theorem StraightRun.of_straight :
    ∀ {code : List Instr} {rs : List Reg} {src dst : MachState},
      codeWrites code = some rs →
        straightExec code src = some dst → StraightRun target code (.ofRegs rs) src dst
  | [], _, src, _, hw, ran => by
    simp only [codeWrites, List.mapM_nil, pure, Option.map_some, List.flatten_nil,
      Option.some.injEq] at hw
    cases hw
    cases ran
    exact StraightRun.refl target src
  | i :: rest, _, src, dst, hw, ran => by
    simp only [codeWrites, List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      pure, Option.some.injEq] at hw
    obtain ⟨_, hmap, rfl⟩ := hw
    obtain ⟨r1, hw1, hrest1⟩ := hmap
    obtain ⟨restMap, hrest, rfl⟩ := hrest1
    obtain ⟨mid, h1, hran⟩ := Option.bind_eq_some_iff.mp ran
    have hstep := execPlain_pureWrites hw1 h1
    have rTail :=
      StraightRun.of_straight (code := rest) (rs := restMap.flatten) (by simp [codeWrites, hrest])
        hran
    exact
      ⟨.cons (t := target) i rest src mid dst hstep.plain h1 hstep.written.sp rTail.straight,
        hstep.written.writes.trans rTail.writes⟩

/-- Lifts an existential `straightExec` evaluation into a `StraightRun` and its postcondition. -/
public theorem StraightRun.of_straight_post {code : List Instr} {rs : List Reg} {src : MachState}
    {post : MachState → Prop} (hw : codeWrites code = some rs)
    (eval : ∃ dst, straightExec code src = some dst ∧ post dst) :
    ∃ dst, StraightRun target code (.ofRegs rs) src dst ∧ post dst :=
  let ⟨dst, hp, hpost⟩ := eval
  ⟨dst, StraightRun.of_straight hw hp, hpost⟩

/-- Lifts a `straightExec` evaluation proof into a `StraightHoare` triple. -/
public theorem StraightHoare.of_straight {code : List Instr} {rs : List Reg}
    {pre post : MachState → Prop} (hw : codeWrites code = some rs)
    (eval : ∀ s, pre s → ∃ dst, straightExec code s = some dst ∧ post dst) :
    StraightHoare target code (.ofRegs rs) pre post := fun s hpre =>
  StraightRun.of_straight_post hw (eval s hpre)

/-- Byte width written by a plain store instruction, or `none` for other instructions. -/
@[expose]
public def storeWidth : Instr → Option Nat
  | .store64 .. => some 8
  | .store32 .. => some 4
  | .store16 .. => some 2
  | .store8 .. => some 1
  | _ => none

/-- Lifts a single plain store instruction into `StraightRun`. -/
public theorem StraightRun.store {instr : Instr} {count addr : Nat} {val : BitVec 64}
    {state : MachState} (hw : storeWidth instr = some count)
    (ran :
      execPlain state state.rip instr =
        some { stored state count addr val with rip := state.rip }) :
    StraightRun target ([instr] : List Instr) (.word addr) state
      { stored state count addr val with rip := state.rip } := by
  have hok : count ≤ 8 ∧ ctlOf instr = .plain := by
    cases instr <;> simp [storeWidth, ctlOf] at hw ⊢
    all_goals omega
  exact
    ⟨.cons (t := target) instr [] state { stored state count addr val with rip := state.rip } _
        hok.2 ran rfl (.nil _),
      writes_ripFlags (writes_storedWidth hok.1 val) state.rip state.flags⟩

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
  simp only [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8,
    show target.wordBytes = 8 from rfl, MachState.load, MachState.addr, slotMem, ofInt,
    MachState.loadAt]
  cases held : state.regs .rsp <;> simp [target, held]
  rename_i val
  erw [show (val + BitVec.ofNat 64 offset).toNat = (val.toNat + offset) % 2 ^ 64 by
      simp [BitVec.toNat_add]]
  cases loadWord 64 state.mem 8 _ <;> rfl

/-- The word of a Lin immediate is the immediate truncated to 64 bits. -/
public theorem ofNat_wordOf (value : Nat) :
    BitVec.ofNat 64 (Backend.wordOf value) = BitVec.ofNat 64 value :=
  BitVec.eq_of_toNat_eq (by simp [Backend.wordOf])

/-- Shared `mapM state.regs` helper for call and syscall argument register prefixes. -/
public theorem mapM_regs_take {state : MachState} {regs : List Reg} {vals : List (BitVec 64)}
    (hlen : (regs.take vals.length).length = vals.length)
    (heach : ∀ i (h : i < regs.length) (h' : i < vals.length), state.regs regs[i] = some vals[i]) :
    (regs.take vals.length).mapM state.regs = some vals :=
  mapM_some_iff.mpr
    ⟨hlen, fun i h h' => by
      simp only [List.getElem_take]
      exact
        heach i
          (by
            simp only [List.length_take] at h
            omega)
          h'⟩

/-! ## Hoare rules for moves and conditional copies -/

/-- Moving any source into register `d ≠ rsp` satisfies `StraightHoare` writing only `d`. -/
public theorem hoare_moveTo_reg (d : Reg) (notRsp : d ≠ .rsp) (src : Src) {value : BitVec 64} :
    StraightHoare target (moveTo (.reg d) src) (.reg d)
      (fun s => target.srcValue s src = some value) (fun s => s.regs d = some value) := by
  rcases src with (s | offset) | imm
  · by_cases same : d = s
    · subst same
      exact fun state held => by
        simpa [moveTo] using
          ⟨state,
            (StraightRun.refl target state).mono
              ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
            held⟩
    · simp only [moveTo, same, ↓reduceIte]
      exact
        StraightHoare.of_straight (code := [.movRR d s]) (rs := [d]) (by simp [pureWrites, notRsp])
          fun state held => by
          have hreg : state.regs s = some value := held
          simp [straightExec, execPlain, hreg, MachState.setReg]
  · exact
      StraightHoare.of_straight (code := [.load64 d (slotMem offset)]) (rs := [d])
        (by simp [pureWrites, notRsp]) fun state held => by
        have held' : state.load 8 (slotMem offset) = some value :=
          (spotValue_slot state offset).symm.trans held
        simp [straightExec, execPlain, held', MachState.setReg]
  · exact
      StraightHoare.of_straight (code := [.movRI d (wordOf imm)]) (rs := [d])
        (by simp [pureWrites, notRsp]) fun state held => by
        have hval : BitVec.ofNat 64 imm = value := Option.some.inj held
        subst hval
        simp [straightExec, execPlain, MachState.setReg, ofNat_wordOf]

/-- Conditional register copy `if cond then [mov dst, src] else []` preserves `ref` whenever
`cond = true` and `ref` is defined. Shared by `rcx` save/restore and syscall `r10` setup. -/
public theorem hoare_condCopy {cond : Bool} {dst src : Reg} {ref : Option (BitVec 64)}
    (hdst : dst ≠ .rsp) (hdef : cond = true → ref.isSome) :
    StraightHoare target (if cond then [.movRR dst src] else []) (.reg dst)
      (fun s => cond = true → s.regs src = ref) (fun s => cond = true → s.regs dst = ref) :=
  StraightHoare.ifCode
    ⟨fun hk =>
      StraightHoare.of_straight (code := [.movRR dst src]) (rs := [dst])
        (by simp [pureWrites, hdst]) fun s hsrc => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hdef hk)
        simp [straightExec, execPlain, (hsrc hk).trans hv, MachState.setReg, hv],
      fun hk _ _ htrue => absurd htrue (by simp [hk])⟩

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
      StraightRun.store rfl
        (by
          simp [execPlain, ready.held, MachState.store, ready.addrEq,
            storeAt_some value ready.writable]),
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

/-- A move runs, writing its destination and, for a frame word, `r11`. -/
public theorem moveTo_runs : target.MoveToRuns := by
  intro (base : BitVec 64) size (state : MachState) (dst : Spot) (src : Src) (value : BitVec 64)
    body ok _ held
  cases dst with
  | reg d =>
    obtain ⟨next, r, hval⟩ := hoare_moveTo_reg d (dstOk_ne_rsp ok d rfl) src state held
    exact ⟨next, r.straight, hval, [d], r.writes, fun _ hr => .inl hr⟩
  | slot offset =>
    have hsz : offset + 8 ≤ size := ok
    have hnoWrap : base.toNat + size < 2 ^ 64 := body.noWrap
    have hwr0 : state.mem.writable base.toNat size = true := body.writable
    have hwr : state.mem.writable (base.toNat + offset) 8 = true :=
      SelTarget.writable_sub hwr0 (by omega) (by omega)
    have through :
      moveTo (.slot offset) src = moveTo (.reg .r11) src ++ [.store64 (slotMem offset) .r11] →
        ∃ next,
          StraightRun target (moveTo (.slot offset) src) ⟨[.r11], [base.toNat + offset]⟩ state
              next ∧
            target.spotValue next (.slot offset) = some value := by
      intro hsplit
      obtain ⟨loaded, r1, h11⟩ := hoare_moveTo_reg .r11 (by decide) src state held
      obtain ⟨final, r2, hslot⟩ :=
        hoare_storeSlot loaded
          ⟨addr_rsp (r1.straight.sp.trans body.sp) (by omega),
            (SelTarget.access_of_regions r1.writes.regions _ _).2.trans hwr, h11⟩
      rw [hsplit]
      exact ⟨final, r1.append r2, hslot⟩
    rcases src with (s | offset') | imm
    · obtain ⟨next, r, hval⟩ := hoare_storeSlot state ⟨addr_rsp body.sp (by omega), hwr, held⟩
      exact ⟨next, r.straight, hval, [], r.writes, fun _ hr => nomatch hr⟩
    · by_cases same : offset = offset'
      · subst same
        refine
          ⟨state, ?_, held, [], (Writes.refl _).mono (by simp) (by simp), fun _ hr => nomatch hr⟩
        change target.Straight (moveTo (.slot offset) (.loc (.slot offset))) state state
        simp only [moveTo, ↓reduceIte]
        exact .nil (t := target) state
      · obtain ⟨next, r, hval⟩ := through (by simp [moveTo, same])
        exact
          ⟨next, r.straight, hval, [.r11], r.writes, fun _ hr =>
            .inr (.inl ⟨List.mem_singleton.mp hr, offset, rfl⟩)⟩
    · obtain ⟨next, r, hval⟩ := through (by simp [moveTo])
      exact
        ⟨next, r.straight, hval, [.r11], r.writes, fun _ hr =>
          .inr (.inl ⟨List.mem_singleton.mp hr, offset, rfl⟩)⟩

end Millipede.X64.Sel
