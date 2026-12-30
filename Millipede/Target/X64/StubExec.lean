module

public import Millipede.Target.X64.Windows
public import Millipede.Target.X64.AsmRuns
public import Millipede.Target.X64.MachLemmas
public import Millipede.Target.X64.LinkFacts
public import Millipede.Backend.MachRun

/-!
# Symbolic straight-line execution for x86-64 Windows runtime stubs

Defines `StubCtx`, `AtPc`, and the total straight-line evaluator `simStep` and `simExec` over
`MachState` modulo `rip` and `flags` via `MachEquiv`, with static footprint checking via
`stubBlockFits` and soundness theorem `simExec_sound` producing `PureRun` and `AtPc`. Also
provides `step_callThunk`, `step_ret`, and shared arithmetic and memory helpers.
-/

namespace Millipede.X64

open Millipede.Backend
open MachState (setReg setRegOpt markBytes)
open SelTarget (writable_sub access_of_regions)

/-! ## Shared arithmetic, memory, and step helpers -/

/-- Subtracting `k ≤ r.toNat` from a 64-bit word does not underflow. -/
public theorem sub_toNat (r : BitVec 64) (k : Nat) (hk : k ≤ r.toNat) :
    (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
  have hlt := r.isLt
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

/-- Two successive non-underflowing subtractions combine into one subtraction. -/
private theorem bv_sub_sub (r : BitVec 64) (j k : Nat) (hj : j ≤ r.toNat) (hk : k ≤ r.toNat - j) :
    r - BitVec.ofNat 64 j - BitVec.ofNat 64 k = r - BitVec.ofNat 64 (j + k) := by
  apply BitVec.eq_of_toNat_eq
  have hjNat := sub_toNat r j hj
  rw [sub_toNat _ k (by omega), hjNat, sub_toNat r (j + k) (by omega)]
  omega

/-- Adding `k ≤ j` after subtracting `j` yields subtraction by `j - k`. -/
public theorem bv_sub_add (r : BitVec 64) (j k : Nat) (hk : k ≤ j) (hj : j ≤ r.toNat) :
    r - BitVec.ofNat 64 j + BitVec.ofNat 64 k = r - BitVec.ofNat 64 (j - k) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := r.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j - k < 2 ^ 64)]
  omega

/-- Converting a non-negative `Int` to `BitVec 64` agrees with `BitVec.ofNat 64 imm.toNat`. -/
private theorem ofInt_eq_ofNat_nonneg {imm : Int} (hnn : 0 ≤ imm) :
    BitVec.ofInt 64 imm = BitVec.ofNat 64 imm.toNat := by
  cases imm with
  | ofNat n =>
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.ofInt]
    omega
  | negSucc _ => omega

/-- Reading 4 bytes back immediately after a 4-byte `stored` yields the low 32 bits of `v`. -/
public theorem loadAt_stored_same4 (s : MachState) {a : Nat} (v : BitVec 64)
    (hw : s.mem.writable a 4 = true) :
    (s.stored 4 a v).loadAt 4 a = some (some (BitVec.ofNat 64 (v.toNat % 2 ^ 32))) := by
  have hr : (s.mem.writeNat a 4 v.toNat).readNat a 4 = v.toNat % 2 ^ 32 :=
    readNat_of_bytes _ a 4 v.toNat fun _ hi => by
      rw [SelTarget.writeNat_bytes]
      simp [hi]
  have hrw : loadWord 64 (s.stored 4 a v).mem 4 a = some (BitVec.ofNat 64 (v.toNat % 2 ^ 32)) := by
    simp [loadWord, MachState.stored, Memory.readable_writeNat, Memory.readable_of_writable hw, hr]
  rw [MachState.loadAt, hrw]
  simp [MachState.anyUndef, MachState.stored_undef]
  omega

/-- Reading a register after `MachState.setReg` without expanding the `MachState` record. -/
public theorem setReg_regs (s : MachState) (r : Reg) (v : BitVec 64) (q : Reg) :
    (s.setReg r v).regs q = if q = r then some v else s.regs q :=
  rfl

/-- `MachState.setReg` leaves byte undefinedness unchanged. -/
public theorem setReg_undef (s : MachState) (r : Reg) (v : BitVec 64) :
    (s.setReg r v).undef = s.undef :=
  rfl

/-- `MachState.setReg` leaves `loadAt` unchanged without expanding the `MachState` record. -/
public theorem loadAt_setReg (s : MachState) (r : Reg) (v : BitVec 64) (c a : Nat) :
    (s.setReg r v).loadAt c a = s.loadAt c a :=
  rfl

/-- `MachState.setReg` preserves `mem.writable` without expanding the `MachState` record. -/
public theorem writable_setReg (s : MachState) (r : Reg) (v : BitVec 64) (a c : Nat) :
    (s.setReg r v).mem.writable a c = s.mem.writable a c :=
  rfl

/-- `MachState.stored` preserves `mem.writable` without unfolding `Memory.writeNat`. -/
public theorem writable_stored (s : MachState) (c a : Nat) (v : BitVec 64) (a' c' : Nat) :
    (s.stored c a v).mem.writable a' c' = s.mem.writable a' c' :=
  Memory.writable_writeNat s.mem a c v.toNat a' c'

/-- A `loadAt` disjoint from an earlier `MachState.stored` returns the prior value. -/
public theorem loadAt_stored_apart (s : MachState) {c1 a1 c2 a2 : Nat} {v : BitVec 64}
    (hapart : a2 + c2 ≤ a1 ∨ a1 + c1 ≤ a2) : (s.stored c1 a1 v).loadAt c2 a2 = s.loadAt c2 a2 :=
  MachState.loadAt_congr rfl (fun _ hi => SelTarget.writeNat_bytes_apart s.mem v.toNat (by omega))
    (fun _ hi => by
      simp only [MachState.stored_undef]
      rw [ite_eq_right (by omega)])

/-- Placed code survives any transition satisfying `MemKept`. -/
public theorem codePlaced_of_kept {env : MachEnv} {m m' : Memory} {pl : Placement} {bs : List UInt8}
    (hpl : CodePlaced env m pl bs) (hk : MemKept m m') : CodePlaced env m' pl bs :=
  ⟨(List.map_congr_left fun _ h => hk.bytes _ (hpl.readOnly _ (by simpa using h))).trans
      hpl.bytesAt,
    hpl.fetchable, fun i hi => by
    rw [(access_of_regions hk.regions _ _).2]
    exact hpl.readOnly i hi, hpl.noWrap⟩

/-- `systemCall` preserves read-only memory and memory regions. -/
public theorem memKept_of_systemCall {env : MachEnv} {s t : MachState} {n : Nat}
    {a : List (BitVec 64)} (h : systemCall env s n a = some t) : MemKept s.mem t.mem := by
  simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨_, he, h⟩ := h
  split at h <;> cases h
  exact MemKept.of_linuxSyscall (inp := ⟨env.syscalls, env.oracle, s.world, s.mem, _⟩) he

/-- Every encoded x86-64 instruction occupies at least one byte. -/
public theorem enc_pos {i : MachInstr} {e : List UInt8} (h : encode i = some e) : 0 < e.length := by
  have hd := decode_encode i e [] h
  cases e with
  | nil => simp [decode, decodeParsed, readPrefixes, decodeOpcode] at hd
  | cons _ _ => exact Nat.zero_lt_succ _

/-- `windowsRun` agrees with `runSteps (windowsStep env ld)` for every step count. -/
public theorem windowsRun_eq_runSteps (env : MachEnv) (ld : Loader.Loaded) (steps : Nat)
    (state : MachState) :
    windowsRun env ld steps state = runSteps (windowsStep env ld) steps state := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
    simp only [windowsRun, runSteps, bind]
    cases windowsStep env ld state <;> simp [ih]

/-! ## Execution context and live state invariant -/

/-- Fixed execution context for stepping a placed Windows runtime stub. This is a mix: the
runtime call, C entries, assembled code, and entry stack pointer are data, and the remaining
fields are proofs. -/
public structure StubCtx where
  /-- runtime call record -/
  call : RuntimeCall
  /-- installed C entries overlaid on `call.env` -/
  cEntries : List CEntry
  /-- stub instructions before assembly -/
  instrs : List Instr
  /-- assembled stub output -/
  asm : AsmOut
  /-- patched stub bytes -/
  bytes : List UInt8
  /-- entry stack pointer word -/
  rsp0 : BitVec 64
  /-- `assemble` produced `asm` from `instrs` -/
  assembled : assemble instrs = .ok asm
  /-- `asm` satisfies `AsmOut.Layout` for `instrs` -/
  layout : asm.Layout instrs
  /-- `patchedBytes` produced `bytes` from `asm` -/
  patched : patchedBytes call.placement asm = some bytes
  /-- placed stub bytes do not wrap 64-bit addresses -/
  noWrap : call.placement.codeBase + bytes.length < 2 ^ 64
  /-- no loaded PE import thunk overlaps the stub bytes -/
  noImport :
    ∀ off < bytes.length,
      call.loaded.imports.find?
          (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 (call.placement.codeBase + off)) =
        none
  /-- no C entry sits at any symbol resolved by `call.placement` -/
  noC :
    ∀ sym addr,
      call.placement.symbolAddr sym = some addr →
        (withC call.env cEntries).cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none
  /-- the environment runs `SyscallSpec.linux` -/
  syscalls : (withC call.env cEntries).syscalls = SyscallSpec.linux
  /-- at least 128 bytes lie below `rsp0` -/
  minAddr : 128 ≤ rsp0.toNat
  /-- `rsp0` is 8 bytes above a 16-byte boundary -/
  aligned : rsp0.toNat % 16 = 8
  /-- the 136-byte runtime stack window is writable at entry -/
  stackWritable : call.state.mem.writable (rsp0.toNat - 128) 136 = true
  /-- every called kernel32 symbol maps to its loaded import thunk -/
  thunks :
    ∀ sym a,
      call.placement.symbolAddr sym = some a →
        call.loaded.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 a) =
          some ⟨sym, a⟩

/-- Machine environment with `c.cEntries` installed. -/
public abbrev StubCtx.env (c : StubCtx) : MachEnv :=
  withC c.call.env c.cEntries

/-- Single-step execution under `c.env` and `c.call.loaded`. -/
public abbrev StubCtx.step (c : StubCtx) :=
  windowsStep c.env c.call.loaded

/-- Byte address of instruction `pc` in `c`. -/
public abbrev StubCtx.pcAddr (c : StubCtx) (pc : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (c.call.placement.codeBase + c.asm.offsets.getD pc 0)

/-- The `PatchedCode` view of `c`. -/
private abbrev StubCtx.code (c : StubCtx) : PatchedCode :=
  ⟨c.call.placement, c.instrs, c.asm, c.bytes⟩

/-- Stack window predicate keeping `rsp` inside `[c.rsp0 - 128, c.rsp0 + 8]`. -/
public abbrev StubCtx.spWin (c : StubCtx) (s : MachState) : Prop :=
  target.SpIn (c.rsp0.toNat - 128) (c.rsp0.toNat + 8) s

/-- The 128-byte runtime stack frame below `c.rsp0`. -/
public abbrev StubCtx.frameSpan (c : StubCtx) : Nat → Prop :=
  InSpan (c.rsp0.toNat - 128) c.rsp0.toNat

/-- The 32-byte Win64 shadow space `[rsp0 - 72, rsp0 - 40)`. -/
public abbrev StubCtx.shadowSpan (c : StubCtx) : Nat → Prop :=
  InSpan (c.rsp0.toNat - 72) (c.rsp0.toNat - 40)

/-- `MachModel` view of `c` for `Backend.MachRun`. -/
public abbrev StubCtx.model (c : StubCtx) : MachModel :=
  ⟨Reg, BitVec 64, MachState, c.step, c.spWin, (·.regs), (·.mem), (·.undef), (·.world),
    (·.exitStatus)⟩

/-- Any sub-slice of `[rsp0 - 128, rsp0 + 8)` is writable in any state sharing entry regions. -/
public theorem StubCtx.writable_of (c : StubCtx) {s : MachState}
    (hreg : s.mem.regions = c.call.state.mem.regions) {a k : Nat} (hlo : c.rsp0.toNat - 128 ≤ a)
    (hhi : a + k ≤ c.rsp0.toNat + 8) : s.mem.writable a k = true := by
  rw [(access_of_regions hreg a k).2]
  have hmin := c.minAddr
  exact writable_sub c.stackWritable hlo (by omega)

/-- `rsp = some (c.rsp0 - k)` with `k ≤ 128` satisfies `c.spWin`. -/
public theorem StubCtx.spIn_sub (c : StubCtx) {s : MachState} {k : Nat} (hk : k ≤ 128)
    (hr : s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 k)) : c.spWin s := by
  have hmin := c.minAddr
  have hn := sub_toNat c.rsp0 k (by omega)
  have hlo : c.rsp0.toNat - 128 ≤ (c.rsp0 - BitVec.ofNat 64 k).toNat := by
    rw [hn]
    omega
  have hhi : (c.rsp0 - BitVec.ofNat 64 k).toNat ≤ c.rsp0.toNat + 8 := by
    rw [hn]
    omega
  exact ⟨c.rsp0 - BitVec.ofNat 64 k, hr, hlo, hhi⟩

/-- Evaluates `[rsp + disp]` when `rsp = c.rsp0 - k` and `disp ≤ k ≤ 128`. -/
private theorem StubCtx.addr_rsp_sub (c : StubCtx) {s : MachState} {k disp : Nat}
    (hr : s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 k)) (hk : k ≤ 128) (hd : disp ≤ k) :
    s.addr { base := .rsp, disp := (disp : Int) } = some (c.rsp0.toNat - (k - disp)) := by
  have hmin := c.minAddr
  have hlt := c.rsp0.isLt
  have hn := sub_toNat c.rsp0 k (by omega)
  rw [MachState.addr_rsp hr disp (by omega), hn]
  congr 1
  omega

/-- A `loadAt` disjoint from `modMem` returns the same result across `MemFrame`. -/
public theorem memFrame_loadAt {c : StubCtx} {src dst : MachState} {modMem : Nat → Prop}
    (hf : MemFrame c.model src dst modMem) {count addr : Nat}
    (hapart : ∀ i, i < count → ¬modMem (addr + i)) :
    dst.loadAt count addr = src.loadAt count addr :=
  MachState.loadAt_congr hf.regions (fun i hi => hf.bytes _ (hapart i hi))
    (fun i hi => hf.undef _ (hapart i hi))

/-- Evidence that `state` is a live state at instruction `pc` of `c` with placed code, entry
memory regions, and `rsp` inside `c.spWin`. This is proof-only evidence. -/
public structure AtPc (c : StubCtx) (pc : Nat) (state : MachState) : Prop where
  /-- the process has not exited -/
  running : state.exitStatus = none
  /-- the stub bytes remain placed in `state.mem` -/
  placed : CodePlaced c.env state.mem c.call.placement c.bytes
  /-- `rip` points to instruction `pc` -/
  rip : state.rip = c.pcAddr pc
  /-- `rsp` lies inside `[c.rsp0 - 128, c.rsp0 + 8]` -/
  spOk : c.spWin state
  /-- accessible memory regions match entry -/
  regions : state.mem.regions = c.call.state.mem.regions

/-- Non-label step preconditions at instruction `pc` of `c`. This is proof-only evidence. -/
private structure AtPcStepOk (c : StubCtx) (pc : Nat) (s t : MachState) (i : Instr) : Prop where
  /-- instruction `i` sits at index `pc` -/
  instrAt : c.instrs[pc]? = some i
  /-- `i` is not a label pseudo-instruction -/
  notLabel : ∀ l, i ≠ .label l
  /-- base x86-64 step advances `s` to `t` -/
  stepped : step c.env s = some t

/-- On a non-label stub instruction at `pc`, `c.step` agrees with `step c.env`. -/
private theorem winStep_of_atPc {c : StubCtx} {pc : Nat} {s t : MachState} {i : Instr}
    (atS : AtPc c pc s) (hstep : AtPcStepOk c pc s t i) : c.step s = some t := by
  have hoff : c.asm.offsets.getD pc 0 < c.bytes.length := by
    have hok := c.layout.instrOk pc i hstep.instrAt
    unfold AsmOut.instrOk at hok
    split at hok
    · exact absurd rfl (hstep.notLabel _)
    (split at hok <;> try cases hok)
    (split at hok <;> try cases hok)
    rename_i enc henc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    have hpos := enc_pos henc
    have hlt := (List.getElem?_eq_some_iff.mp hstep.instrAt).1
    have hle := c.layout.le_length (pc + 1) (by omega)
    have hlen : c.bytes.length = c.asm.bytes.length :=
      (patched_keeps (code := c.code) ⟨c.layout, c.patched⟩ c.asm.bytes.length fun _ hr =>
          .inr (c.layout.reloc_fit _ hr)).1
    omega
  simp [StubCtx.step, windowsStep, atS.running, atS.rip, c.noImport _ hoff, hstep.stepped]

/-- Preconditions for stepping a single plain instruction from `AtPc c pc s`. This is proof-only
evidence. -/
private structure PlainStepOk (c : StubCtx) (pc : Nat) (s next : MachState) (i : Instr) : Prop where
  /-- instruction `i` sits at index `pc` -/
  instrAt : c.instrs[pc]? = some i
  /-- `i` is a plain instruction -/
  isPlain : ctlOf i = .plain
  /-- `execPlain` advances `s` to `next` -/
  execEq : execPlain s (c.pcAddr (pc + 1)) i = some next
  /-- `next.rip` advances to instruction `pc + 1` -/
  ripEq : next.rip = c.pcAddr (pc + 1)
  /-- `next` keeps `rsp` inside `c.spWin` -/
  spOk : c.spWin next

/-- Executes one plain instruction from `AtPc c pc s`, producing a 1-step `BoundedRun` and
`AtPc c (pc + 1) next`. -/
private theorem step_plain {c : StubCtx} {pc : Nat} {s next : MachState} {i : Instr}
    (atS : AtPc c pc s) (hplain : PlainStepOk c pc s next i) :
    BoundedRun c.model 1 s next ∧ AtPc c (pc + 1) next := by
  have hnl : ∀ l, i ≠ .label l := by
    have hp := hplain.isPlain
    cases i <;> simp_all [ctlOf]
  have hstep :=
    step_at { env := c.env, state := s, code := c.code, pc, instr := i, expected := .plain i }
      { valid := ⟨c.layout, c.patched⟩, placed := atS.placed, running := atS.running, rip := atS.rip
        instrAt := hplain.instrAt, notLabel := hnl
        noReloc := by
          have hp := hplain.isPlain
          cases i <;> simp_all [ctlOf, relocAt]
        expectedAt := by
          have hp := hplain.isPlain
          cases i <;> simp_all [ctlOf, expectedAt] }
  dsimp only at hstep
  have hex1 : exec c.env s (c.pcAddr (pc + 1)) (.plain i) = execPlain s (c.pcAddr (pc + 1)) i := by
    cases i <;>
      first
      | rfl
      | ( exfalso
          cases hplain.isPlain)
  rw [hex1, hplain.execEq] at hstep
  have hk := MemKept.of_execPlain hplain.execEq
  exact
    ⟨BoundedRun.single atS.spOk (winStep_of_atPc atS ⟨hplain.instrAt, hnl, hstep⟩) hplain.spOk,
      ⟨hk.2.1.trans atS.running, codePlaced_of_kept atS.placed hk.1, hplain.ripEq, hplain.spOk,
        hk.1.regions.trans atS.regions⟩⟩

/-! ## Direct `MachState` straight-line stub evaluator -/

/-- Agreement between two `MachState`s on registers, memory, and undefinedness marks, ignoring
`rip` and `flags`. -/
@[expose]
public def MachEquiv (a b : MachState) : Prop :=
  a.regs = b.regs ∧ a.mem = b.mem ∧ a.undef = b.undef

/-- `MachEquiv` preserves `loadAt`. -/
public theorem MachEquiv.loadAt {a b : MachState} (h : MachEquiv a b) (count addr : Nat) :
    a.loadAt count addr = b.loadAt count addr := by
  simp [MachState.loadAt, MachState.anyUndef, h.2.1, h.2.2]

/-- Static stack offset after stepping instruction `i` from `spOff`. -/
@[expose]
public def stubNextSpOff (spOff : Nat) : Instr → Nat
  | .aluRI .sub .rsp imm => spOff + imm.toNat
  | .aluRI .add .rsp imm => spOff - imm.toNat
  | .push _ => spOff + 8
  | .pop _ => spOff - 8
  | _ => spOff

/-- Total symbolic step for one straight-line x86-64 stub instruction anchored at `rsp0`. -/
@[expose]
public def simStep (rsp0 : BitVec 64) (spOff : Nat) (s : MachState) : Instr → Option MachState
  | .movRR dst src => if dst = .rsp then none else (s.regs src).map (s.setReg dst)
  | .movRI dst imm => if dst = .rsp then none else some (s.setReg dst (BitVec.ofNat 64 imm))
  | .aluRR .sub dst src =>
    if dst = .rsp then none
    else (s.regs dst).bind fun l => (s.regs src).map fun r => s.setReg dst (l - r)
  | .aluRI .sub .rsp imm =>
    if 0 ≤ imm ∧ spOff + imm.toNat ≤ 128 then
      some (s.setReg .rsp (rsp0 - BitVec.ofNat 64 (spOff + imm.toNat)))
    else none
  | .aluRI .add .rsp imm =>
    if 0 ≤ imm ∧ imm.toNat ≤ spOff then
      some (s.setReg .rsp (rsp0 - BitVec.ofNat 64 (spOff - imm.toNat)))
    else none
  | .lea dst { base := .rsp, index := none, disp } =>
    if dst ≠ .rsp ∧ 0 ≤ disp ∧ disp.toNat ≤ spOff then
      some (s.setReg dst (BitVec.ofNat 64 (rsp0.toNat - (spOff - disp.toNat))))
    else none
  | .load32 dst { base := .rsp, index := none, disp } =>
    if dst ≠ .rsp ∧ 0 ≤ disp ∧ disp.toNat ≤ spOff then
      (s.loadAt 4 (rsp0.toNat - (spOff - disp.toNat))).bind fun o => o.map (s.setReg dst)
    else none
  | .store64 { base := .rsp, index := none, disp } src =>
    if 0 ≤ disp ∧ disp.toNat ≤ spOff then
      (s.regs src).map (s.stored 8 (rsp0.toNat - (spOff - disp.toNat)))
    else none
  | .push src =>
    if spOff + 8 ≤ 128 then
      (s.regs src).map
        ((s.setReg .rsp (rsp0 - BitVec.ofNat 64 (spOff + 8))).stored 8 (rsp0.toNat - (spOff + 8)))
    else none
  | .pop dst =>
    if dst ≠ .rsp ∧ 8 ≤ spOff then
      (s.loadAt 8 (rsp0.toNat - spOff)).bind fun o =>
        o.map ((s.setReg .rsp (rsp0 - BitVec.ofNat 64 (spOff - 8))).setReg dst)
    else none
  | _ => none

/-- Runs a straight-line list of stub instructions symbolically from `spOff` and `s`. -/
@[expose]
public def simExec (rsp0 : BitVec 64) : Nat → List Instr → MachState → Option MachState
  | _, [], s => some s
  | spOff, i :: rest, s => (simStep rsp0 spOff s i).bind (simExec rsp0 (stubNextSpOff spOff i) rest)

/-- Static condition that stepping `i` from `spOff` writes only inside `fp`. -/
@[expose]
public def stubInstrFits (rsp0 : BitVec 64) (fp : Footprint Reg) (spOff : Nat) : Instr → Prop
  | .movRR dst _ => fp.modRegs dst
  | .movRI dst _ => fp.modRegs dst
  | .aluRR .sub dst _ => fp.modRegs dst
  | .aluRI .sub .rsp _ => fp.modRegs .rsp
  | .aluRI .add .rsp _ => fp.modRegs .rsp
  | .lea dst { base := .rsp, index := none, disp := _ } => fp.modRegs dst
  | .load32 dst { base := .rsp, index := none, disp := _ } => fp.modRegs dst
  | .store64 { base := .rsp, index := none, disp } _ =>
    let addr := rsp0.toNat - (spOff - disp.toNat)
    ∀ a, InSpan addr (addr + 8) a → fp.modMem a
  | .push _ =>
    fp.modRegs .rsp ∧ ∀ a, InSpan (rsp0.toNat - (spOff + 8)) (rsp0.toNat - spOff) a → fp.modMem a
  | .pop dst => fp.modRegs .rsp ∧ fp.modRegs dst
  | _ => False

/-- Static condition that every instruction in `seg` writes only inside `fp`. -/
@[expose]
public def stubBlockFits (rsp0 : BitVec 64) (fp : Footprint Reg) (spOff : Nat) : List Instr → Prop
  | [] => True
  | i :: rest => stubInstrFits rsp0 fp spOff i ∧ stubBlockFits rsp0 fp (stubNextSpOff spOff i) rest

/-- `simExec` distributes over list append, advancing `spOff` via `List.foldl stubNextSpOff`. -/
public theorem simExec_append (rsp0 : BitVec 64) (spOff : Nat) (a b : List Instr) (s : MachState) :
    simExec rsp0 spOff (a ++ b) s =
      (simExec rsp0 spOff a s).bind (simExec rsp0 (a.foldl stubNextSpOff spOff) b) := by
  induction a generalizing spOff s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, List.foldl_cons, simExec]
    cases simStep rsp0 spOff s i <;> simp [ih]

/-- Evaluating `simStep` on `.pop dst` without unfolding `s`. -/
public theorem simStep_pop_of {rsp0 v : BitVec 64} {spOff : Nat} {s : MachState} {dst : Reg}
    (hguard : dst ≠ .rsp ∧ 8 ≤ spOff) (hld : s.loadAt 8 (rsp0.toNat - spOff) = some (some v)) :
    simStep rsp0 spOff s (.pop dst) =
      some ((s.setReg .rsp (rsp0 - BitVec.ofNat 64 (spOff - 8))).setReg dst v) := by
  simp [simStep, hguard.1, hguard.2, hld]

/-- Preconditions for running a straight-line instruction block `seg` via `simExec`. This is
proof-only evidence. -/
public structure StubBlockReady (c : StubCtx) (fp : Footprint Reg) (pc spOff : Nat)
    (seg : List Instr) (s sym : MachState) : Prop where
  /-- live invariants at instruction `pc` -/
  atPc : AtPc c pc s
  /-- stack offset lies within the 128-byte runtime stack window -/
  spLe : spOff ≤ 128
  /-- `rsp` sits at `c.rsp0 - spOff` -/
  rsp : s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 spOff)
  /-- machine state agrees with symbolic state modulo `rip` and `flags` -/
  equiv : MachEquiv s sym
  /-- `seg` sits verbatim in `c.instrs` starting at `pc` -/
  slice : ∀ k < seg.length, c.instrs[pc + k]? = seg[k]?
  /-- every instruction of `seg` writes only within `fp` -/
  fits : stubBlockFits c.rsp0 fp spOff seg

/-- Outcome of running a straight-line instruction block `seg` via `simExec`. This is proof-only
evidence. -/
public structure StubBlockOut (c : StubCtx) (fp : Footprint Reg) (pc spOff' steps : Nat)
    (s s' sym' : MachState) : Prop where
  /-- pure run of `steps` steps under `fp` -/
  pure : PureRun c.model fp steps s s'
  /-- live invariants at `pc + steps` -/
  atPc : AtPc c (pc + steps) s'
  /-- final stack offset stays within 128 -/
  spLe : spOff' ≤ 128
  /-- final `rsp` sits at `c.rsp0 - spOff'` -/
  rsp : s'.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 spOff')
  /-- final machine state agrees with final symbolic state modulo `rip` and `flags` -/
  equiv : MachEquiv s' sym'

/-- Input site for `simExec_sound`, bundling context, footprint, start `pc`/`spOff`, slice, and
states. This is data. -/
public structure StubBlockSite where
  /-- stub execution context -/
  ctx : StubCtx
  /-- target write footprint -/
  fp : Footprint Reg
  /-- starting instruction index in `ctx.instrs` -/
  pc : Nat
  /-- starting stack offset below `ctx.rsp0` -/
  spOff : Nat
  /-- concrete straight-line instruction slice -/
  seg : List Instr
  /-- entry machine state -/
  state : MachState
  /-- entry symbolic state -/
  sym : MachState

/-- Preconditions for `step_out` on a single plain instruction. This is proof-only evidence. -/
private structure StepOutReady (b : StubBlockSite) (i : Instr) (next sym' : MachState) : Prop where
  /-- `i` is a plain instruction -/
  isPlain : ctlOf i = .plain
  /-- `execPlain` produces `next` -/
  execEq : execPlain b.state (b.ctx.pcAddr (b.pc + 1)) i = some next
  /-- `next.rip` advances to `b.pc + 1` -/
  ripEq : next.rip = b.ctx.pcAddr (b.pc + 1)
  /-- `world` is unchanged -/
  worldEq : next.world = b.state.world
  /-- `exitStatus` is unchanged -/
  exitEq : next.exitStatus = b.state.exitStatus
  /-- unmodified registers are preserved -/
  regsKept : ∀ r, ¬b.fp.modRegs r → next.regs r = b.state.regs r
  /-- memory changes stay within `b.fp.modMem` -/
  memFrame : MemFrame b.ctx.model b.state next b.fp.modMem
  /-- definedness outside `b.fp.clobberUndef` is preserved -/
  undefKept : ∀ a, ¬b.fp.clobberUndef a → b.state.undef a = false → next.undef a = false
  /-- next stack offset stays within 128 bytes -/
  spLe : stubNextSpOff b.spOff i ≤ 128
  /-- `next.regs .rsp` equals `b.ctx.rsp0 - stubNextSpOff b.spOff i` -/
  rspEq : next.regs .rsp = some (b.ctx.rsp0 - BitVec.ofNat 64 (stubNextSpOff b.spOff i))
  /-- `next` matches `sym'` modulo `rip` and `flags` -/
  equiv : MachEquiv next sym'

/-- Builds `StubBlockOut` for any 1-step plain instruction given its `execPlain`, frame, and
post-state invariants. -/
private theorem step_out {b : StubBlockSite} {i : Instr} {next sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [i] b.state b.sym)
    (h : StepOutReady b i next sym') :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s' sym' := by
  have hi : b.ctx.instrs[b.pc]? = some i := by simpa using ready.slice 0 Nat.zero_lt_one
  obtain ⟨hrun, atN⟩ :=
    step_plain ready.atPc ⟨hi, h.isPlain, h.execEq, h.ripEq, b.ctx.spIn_sub h.spLe h.rspEq⟩
  exact
    ⟨next, ⟨hrun, h.regsKept, h.memFrame, h.undefKept, h.worldEq, h.exitEq⟩, atN, h.spLe, h.rspEq,
      h.equiv⟩

/-- Preconditions for a 1-step register-only update setting `dst` to `val`. This is proof-only
evidence. -/
private structure RegStepReady (b : StubBlockSite) (i : Instr) (dst : Reg) (val : BitVec 64) :
    Prop where
  /-- `dst` belongs to the modified-register footprint -/
  modDst : b.fp.modRegs dst
  /-- next stack offset stays within 128 bytes -/
  spLe : stubNextSpOff b.spOff i ≤ 128
  /-- updated `rsp` matches `stubNextSpOff b.spOff i` -/
  rspEq :
    (b.state.setReg dst val).regs .rsp =
      some (b.ctx.rsp0 - BitVec.ofNat 64 (stubNextSpOff b.spOff i))
  /-- `i` is a plain instruction -/
  isPlain : ctlOf i = .plain
  /-- `execPlain` updates only `dst`, `rip`, and `flags` -/
  execEq :
    ∃ fl,
      execPlain b.state (b.ctx.pcAddr (b.pc + 1)) i =
        some
          { b.state.setReg dst val with
            rip := b.ctx.pcAddr (b.pc + 1), flags := fl }

/-- Builds `StubBlockOut` for any 1-step register-only update setting `dst` to `val`, covering
both non-`rsp` register instructions and `add`/`sub` on `rsp`. -/
private theorem reg_step {b : StubBlockSite} {i : Instr} {dst : Reg} {val : BitVec 64}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [i] b.state b.sym)
    (hstep : RegStepReady b i dst val) :
    ∃ s',
      StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s'
        (b.sym.setReg dst val) := by
  obtain ⟨fl, hex⟩ := hstep.execEq
  exact
    step_out (next :=
      { b.state.setReg dst val with
        rip := b.ctx.pcAddr (b.pc + 1), flags := fl })
      ready
      ⟨hstep.isPlain, hex, rfl, rfl, rfl, fun r hr => by
        have hne : r ≠ dst := fun h => by
          rw [h] at hr
          exact hr hstep.modDst
        simp [setReg, hne], ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ h => h, hstep.spLe,
        hstep.rspEq, by simp [MachEquiv, setReg, ready.equiv.1, ready.equiv.2.1, ready.equiv.2.2]⟩

/-- Preconditions for a 1-step 8-byte memory store from `base` at `av`. This is proof-only
evidence. -/
private structure MemStepReady (b : StubBlockSite) (i : Instr) (base baseSym : MachState)
    (av : Nat × BitVec 64) : Prop where
  /-- `i` is a plain instruction -/
  isPlain : ctlOf i = .plain
  /-- `execPlain` stores `av.2` at `av.1` on top of `base` -/
  execEq :
    execPlain b.state (b.ctx.pcAddr (b.pc + 1)) i =
      some { base.stored 8 av.1 av.2 with rip := b.ctx.pcAddr (b.pc + 1) }
  /-- `base` shares memory with `b.state` -/
  memEq : base.mem = b.state.mem
  /-- `base` shares undefinedness with `b.state` -/
  undefEq : base.undef = b.state.undef
  /-- `base` shares `world` with `b.state` -/
  worldEq : base.world = b.state.world
  /-- `base` shares `exitStatus` with `b.state` -/
  exitEq : base.exitStatus = b.state.exitStatus
  /-- registers outside `b.fp.modRegs` are unchanged in `base` -/
  regsKept : ∀ r, ¬b.fp.modRegs r → base.regs r = b.state.regs r
  /-- written 8-byte span lies in `b.fp.modMem` -/
  modSpan : ∀ a, InSpan av.1 (av.1 + 8) a → b.fp.modMem a
  /-- next stack offset stays within 128 bytes -/
  spLe : stubNextSpOff b.spOff i ≤ 128
  /-- `base.regs .rsp` matches `stubNextSpOff b.spOff i` -/
  rspEq : base.regs .rsp = some (b.ctx.rsp0 - BitVec.ofNat 64 (stubNextSpOff b.spOff i))
  /-- `base` matches `baseSym` modulo `rip` and `flags` -/
  equiv : MachEquiv base baseSym

/-- Builds `StubBlockOut` for a 1-step 8-byte memory store from `store64` or `push`. -/
private theorem mem_step {b : StubBlockSite} {i : Instr} {base baseSym : MachState}
    {av : Nat × BitVec 64} (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [i] b.state b.sym)
    (h : MemStepReady b i base baseSym av) :
    ∃ s',
      StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s'
        (baseSym.stored 8 av.1 av.2) :=
  step_out (next := { base.stored 8 av.1 av.2 with rip := b.ctx.pcAddr (b.pc + 1) }) ready
    ⟨h.isPlain, h.execEq, rfl, h.worldEq, h.exitEq, h.regsKept,
      (MemFrame.of_writeNat (m := b.ctx.model) (src := b.state) (dst :=
            { base.stored 8 av.1 av.2 with rip := b.ctx.pcAddr (b.pc + 1) }) (val := av.2.toNat)
            (by simp [MachState.stored, h.memEq])
            (fun a => by simp [MachState.stored_undef, h.undefEq])).weaken
        h.modSpan,
      fun a _ ha => by
      simp only [MachState.stored_undef, h.undefEq]
      split <;>
        first
        | rfl
        | exact ha,
      h.spLe, h.rspEq,
      ⟨h.equiv.1, by simp [MachState.stored, h.equiv.2.1], by
        funext a
        simp only [MachState.stored_undef, h.equiv.2.2]⟩⟩

/-- Soundness of one symbolic step for pure non-`rsp` register instructions. -/
private theorem simStep_reg_sound {b : StubBlockSite} {i : Instr} {sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [i] b.state b.sym)
    (hstep : simStep b.ctx.rsp0 b.spOff b.sym i = some sym')
    (hkind :
      (∃ d r, i = .movRR d r) ∨
        (∃ d n, i = .movRI d n) ∨
        (∃ op d r, i = .aluRR op d r) ∨ (∃ d m, i = .lea d m) ∨ ∃ d m, i = .load32 d m) :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s' sym' := by
  have hfits := ready.fits.1
  rcases hkind with ⟨d, r, rfl⟩ | ⟨d, n, rfl⟩ | ⟨op, d, r, rfl⟩ | ⟨d, ⟨base, disp, idx⟩, rfl⟩ |
    ⟨d, ⟨base, disp, idx⟩, rfl⟩
  · simp only [simStep] at hstep
    split at hstep <;> try cases hstep
    rename_i hne
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact
      reg_step ready
        ⟨hfits, ready.spLe, by simpa [stubNextSpOff, setReg, Ne.symm hne] using ready.rsp, rfl,
          b.state.flags, by simp [execPlain, ready.equiv.1, hv, setReg]⟩
  · simp only [simStep] at hstep
    split at hstep <;> try cases hstep
    rename_i hne
    exact
      reg_step ready
        ⟨hfits, ready.spLe, by simpa [stubNextSpOff, setReg, Ne.symm hne] using ready.rsp, rfl,
          b.state.flags, rfl⟩
  · cases op <;> simp only [simStep] at hstep
    all_goals try cases hstep
    split at hstep <;> try cases hstep
    rename_i hne
    obtain ⟨l, hl, hr⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hr
    exact
      reg_step ready
        ⟨hfits, ready.spLe, by simpa [stubNextSpOff, setReg, Ne.symm hne] using ready.rsp, rfl, _,
          by
          simp only [execPlain, bind, ready.equiv.1, hl, hr', Option.bind_some,
            show (AluOp.sub.eval l r').value = some (l - r') from rfl]
          rfl⟩
  · cases base <;> cases idx <;> simp only [simStep] at hstep
    all_goals try cases hstep
    split at hstep <;> try cases hstep
    rename_i hc
    exact
      reg_step ready
        ⟨hfits, ready.spLe, by simpa [stubNextSpOff, setReg, hc.1.symm] using ready.rsp, rfl,
          b.state.flags, by
          have ha := b.ctx.addr_rsp_sub ready.rsp ready.spLe hc.2.2
          simp only [execPlain, bind]
          rw [show disp = (disp.toNat : Int) by omega, ha]
          rfl⟩
  · cases base <;> cases idx <;> simp only [simStep] at hstep
    all_goals try cases hstep
    split at hstep <;> try cases hstep
    rename_i hc
    obtain ⟨o, hld, ho⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact
      reg_step ready
        ⟨hfits, ready.spLe, by simpa [stubNextSpOff, setReg, hc.1.symm] using ready.rsp, rfl,
          b.state.flags, by
          have ha := b.ctx.addr_rsp_sub ready.rsp ready.spLe hc.2.2
          simp only [execPlain, MachState.load, bind]
          rw [show disp = (disp.toNat : Int) by omega, ha, Option.bind_some, ready.equiv.loadAt,
            hld]
          rfl⟩

/-- Soundness of one symbolic step for `add rsp, imm` or `sub rsp, imm`. -/
private theorem simStep_adjRsp_sound {b : StubBlockSite} {i : Instr} {sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [i] b.state b.sym)
    (hstep : simStep b.ctx.rsp0 b.spOff b.sym i = some sym')
    (hkind :
      match i with
      | .aluRI _ _ _ => True
      | _ => False) :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s' sym' := by
  cases i with
  | aluRI op dst imm =>
    have hfits := ready.fits.1
    have hmin := b.ctx.minAddr
    have hspLe := ready.spLe
    cases op <;> cases dst <;> simp only [simStep] at hstep
    all_goals try cases hstep
    · split at hstep <;> try cases hstep
      rename_i hc
      have hle : stubNextSpOff b.spOff (.aluRI .add .rsp imm) ≤ 128 := by
        dsimp [stubNextSpOff]
        omega
      have hev :
        (AluOp.add.eval (b.ctx.rsp0 - BitVec.ofNat 64 b.spOff) (BitVec.ofInt 64 imm)).value =
          some (b.ctx.rsp0 - BitVec.ofNat 64 (b.spOff - imm.toNat)) := by
        rw [ofInt_eq_ofNat_nonneg hc.1]
        exact congrArg some (bv_sub_add b.ctx.rsp0 b.spOff imm.toNat hc.2 (by omega))
      exact
        reg_step ready
          ⟨hfits, hle, by simp [stubNextSpOff, setReg], rfl, _, by
            simp only [execPlain, bind, ready.rsp, Option.bind_some, hev]
            rfl⟩
    · split at hstep <;> try cases hstep
      rename_i hc
      have hev :
        (AluOp.sub.eval (b.ctx.rsp0 - BitVec.ofNat 64 b.spOff) (BitVec.ofInt 64 imm)).value =
          some (b.ctx.rsp0 - BitVec.ofNat 64 (b.spOff + imm.toNat)) := by
        rw [ofInt_eq_ofNat_nonneg hc.1]
        exact congrArg some (bv_sub_sub b.ctx.rsp0 b.spOff imm.toNat (by omega) (by omega))
      exact
        reg_step ready
          ⟨hfits, hc.2, by simp [stubNextSpOff, setReg], rfl, _, by
            simp only [execPlain, bind, ready.rsp, Option.bind_some, hev]
            rfl⟩
  | _ => cases hkind

/-- Soundness of one symbolic step for `pop dst`. -/
private theorem simStep_pop_sound {b : StubBlockSite} {dst : Reg} {sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [.pop dst] b.state b.sym)
    (hstep : simStep b.ctx.rsp0 b.spOff b.sym (.pop dst) = some sym') :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff (.pop dst)) 1 b.state s' sym' := by
  have hfits := ready.fits.1
  have hmin := b.ctx.minAddr
  have hspLe := ready.spLe
  simp only [simStep] at hstep
  split at hstep <;> try cases hstep
  rename_i hc
  obtain ⟨o, hld, ho⟩ := Option.bind_eq_some_iff.mp hstep
  obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.mp ho
  have ha :
    b.ctx.rsp0 - BitVec.ofNat 64 b.spOff + 8 = b.ctx.rsp0 - BitVec.ofNat 64 (b.spOff - 8) := by
    simpa using bv_sub_add b.ctx.rsp0 b.spOff 8 hc.2 (by omega)
  exact
    step_out (next :=
      { (b.state.setReg .rsp (b.ctx.rsp0 - BitVec.ofNat 64 (b.spOff - 8))).setReg dst v with
        rip := b.ctx.pcAddr (b.pc + 1) })
      ready
      ⟨rfl, by
        simp only [execPlain, MachState.pop, bind, ready.rsp, Option.bind_some,
          sub_toNat b.ctx.rsp0 b.spOff (by omega), ready.equiv.loadAt, hld, ha, Option.pure_def,
          setRegOpt]
        rfl, rfl, rfl, rfl, fun r hr => by
        have h1 : r ≠ .rsp := fun h => by
          rw [h] at hr
          exact hr hfits.1
        have h2 : r ≠ dst := fun h => by
          rw [h] at hr
          exact hr hfits.2
        simp [setReg, h1, h2], ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ h => h, by
        dsimp [stubNextSpOff]
        omega, by simp [stubNextSpOff, setReg, hc.1.symm], by
        simp [MachEquiv, setReg, ready.equiv.1, ready.equiv.2.1, ready.equiv.2.2]⟩

/-- Soundness of one symbolic step for `store64 mem src` or `push src`. -/
private theorem simStep_mem_sound {b : StubBlockSite} {i : Instr} {sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [i] b.state b.sym)
    (hstep : simStep b.ctx.rsp0 b.spOff b.sym i = some sym')
    (hkind : (∃ mem src, i = .store64 mem src) ∨ ∃ src, i = .push src) :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s' sym' := by
  have hfits := ready.fits.1
  have hmin := b.ctx.minAddr
  have hspLe := ready.spLe
  rcases hkind with ⟨⟨base, disp, idx⟩, src, rfl⟩ | ⟨src, rfl⟩
  · cases base <;> cases idx <;> simp only [simStep] at hstep
    all_goals try cases hstep
    split at hstep <;> try cases hstep
    rename_i hc
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    let addr := b.ctx.rsp0.toNat - (b.spOff - disp.toNat)
    have hw : b.state.mem.writable addr 8 = true :=
      b.ctx.writable_of ready.atPc.regions (by omega) (by omega)
    have ha : b.state.addr { base := .rsp, disp } = some addr := by
      rw [show disp = (disp.toNat : Int) by omega]
      exact b.ctx.addr_rsp_sub ready.rsp hspLe hc.2
    exact
      mem_step (base := b.state) (baseSym := b.sym) (av := (addr, v)) ready
        ⟨rfl, by
          simp [execPlain, MachState.store, ha, ready.equiv.1, hv, MachState.storeAt_some _ hw,
            addr],
          rfl, rfl, rfl, rfl, fun _ _ => rfl, hfits, hspLe, ready.rsp, ready.equiv⟩
  · simp only [simStep] at hstep
    split at hstep <;> try cases hstep
    rename_i hoff
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    let nextOff := b.spOff + 8
    let addr := b.ctx.rsp0.toNat - nextOff
    have hsub :
      b.ctx.rsp0 - BitVec.ofNat 64 b.spOff - 8 = b.ctx.rsp0 - BitVec.ofNat 64 nextOff := by
      simpa using bv_sub_sub b.ctx.rsp0 b.spOff 8 (by omega) (by omega)
    have hnat : (b.ctx.rsp0 - BitVec.ofNat 64 b.spOff - 8).toNat = addr := by
      rw [hsub]
      exact sub_toNat b.ctx.rsp0 nextOff (by omega)
    have hw : b.state.mem.writable (b.ctx.rsp0 - BitVec.ofNat 64 b.spOff - 8).toNat 8 = true := by
      rw [hnat]
      exact b.ctx.writable_of ready.atPc.regions (by omega) (by omega)
    exact
      mem_step (base := b.state.setReg .rsp (b.ctx.rsp0 - BitVec.ofNat 64 nextOff)) (baseSym :=
        b.sym.setReg .rsp (b.ctx.rsp0 - BitVec.ofNat 64 nextOff)) (av := (addr, v)) ready
        ⟨rfl, by
          dsimp only [execPlain]
          rw [ready.equiv.1, hv, show b.state.pushOpt (some v) = b.state.push v from rfl,
            push_eq v ready.rsp hw, hnat, hsub]
          rfl, rfl, rfl, rfl, rfl, fun r hr => by
          have hne : r ≠ .rsp := fun h => by
            rw [h] at hr
            exact hr hfits.1
          simp [setReg, hne], fun a ha => hfits.2 a ⟨ha.1, by omega⟩, hoff, by
          simp [stubNextSpOff, setReg, nextOff], by
          simp [MachEquiv, setReg, ready.equiv.1, ready.equiv.2.1, ready.equiv.2.2, nextOff]⟩

/-- Soundness of `simExec`: if `b.seg` sits at `b.pc` in `b.ctx.instrs`, `simExec b.ctx.rsp0
b.spOff b.seg b.sym = some sym'`, and `stubBlockFits` holds, then `b.ctx` runs `b.seg.length` steps
under `b.fp` to a live state at `b.pc + b.seg.length` matching `sym'` modulo `rip` and `flags`. -/
public theorem simExec_sound (b : StubBlockSite) {sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff b.seg b.state b.sym)
    (hexec : simExec b.ctx.rsp0 b.spOff b.seg b.sym = some sym') :
    ∃ s',
      StubBlockOut b.ctx b.fp b.pc (b.seg.foldl stubNextSpOff b.spOff) b.seg.length b.state s'
        sym' := by
  cases b with
  | mk c fp pc spOff seg s sym =>
    dsimp only at ready hexec ⊢
    induction seg generalizing pc spOff s sym with
    | nil =>
      cases hexec
      exact
        ⟨s,
          ⟨⟨rfl, fun _ _ hk hrun => by
              cases Nat.le_zero.mp hk
              cases hrun
              exact ready.atPc.spOk⟩,
            fun _ _ => rfl, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ h => h, rfl, rfl⟩,
          ready.atPc, ready.spLe, ready.rsp, ready.equiv⟩
    | cons i rest ih =>
      obtain ⟨sym1, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hexec
      have hi : c.instrs[pc]? = some i := by simpa using ready.slice 0 (Nat.zero_lt_succ _)
      have r1 : StubBlockReady c fp pc spOff [i] s sym :=
        ⟨ready.atPc, ready.spLe, ready.rsp, ready.equiv, fun k hk => by
          cases Nat.lt_one_iff.mp hk
          exact hi, ⟨ready.fits.1, trivial⟩⟩
      obtain ⟨s1, out1⟩ : ∃ s1, StubBlockOut c fp pc (stubNextSpOff spOff i) 1 s s1 sym1 := by
        let b1 : StubBlockSite := ⟨c, fp, pc, spOff, [i], s, sym⟩
        cases i with
        | movRR d r => exact simStep_reg_sound (b := b1) r1 hstep (.inl ⟨d, r, rfl⟩)
        | movRI d n => exact simStep_reg_sound (b := b1) r1 hstep (.inr (.inl ⟨d, n, rfl⟩))
        | aluRR op d r =>
          exact simStep_reg_sound (b := b1) r1 hstep (.inr (.inr (.inl ⟨op, d, r, rfl⟩)))
        | lea d m =>
          exact simStep_reg_sound (b := b1) r1 hstep (.inr (.inr (.inr (.inl ⟨d, m, rfl⟩))))
        | load32 d m =>
          exact simStep_reg_sound (b := b1) r1 hstep (.inr (.inr (.inr (.inr ⟨d, m, rfl⟩))))
        | aluRI _ _ _ => exact simStep_adjRsp_sound (b := b1) r1 hstep trivial
        | pop d => exact simStep_pop_sound (b := b1) r1 hstep
        | store64 m r => exact simStep_mem_sound (b := b1) r1 hstep (.inl ⟨m, r, rfl⟩)
        | push r => exact simStep_mem_sound (b := b1) r1 hstep (.inr ⟨r, rfl⟩)
        | _ => simp [simStep] at hstep
      obtain ⟨s', out2⟩ :=
        ih (pc + 1) (stubNextSpOff spOff i) s1 sym1
          ⟨out1.atPc, out1.spLe, out1.rsp, out1.equiv, fun k hk => by
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using ready.slice (k + 1) (Nat.succ_lt_succ hk),
            ready.fits.2⟩
          hrest
      exact
        ⟨s', by simpa [Nat.add_comm 1] using out1.pure.seqSame out2.pure, by
          simpa [Nat.add_assoc, Nat.add_comm 1] using out2.atPc, out2.spLe, out2.rsp, out2.equiv⟩

/-! ## Kernel32 thunk call and return steps -/

/-- Preconditions for stepping a final `ret` instruction from `AtPc c pc s`. This is proof-only
evidence. -/
public structure RetReady (c : StubCtx) (pc : Nat) (s : MachState) (retAddr : BitVec 64) :
    Prop where
  /-- `ret` sits at index `pc` -/
  instrAt : c.instrs[pc]? = some .ret
  /-- `rsp` has been restored to `c.rsp0` -/
  rspEq : s.regs .rsp = some c.rsp0
  /-- `[c.rsp0]` holds `retAddr` -/
  retAt : s.loadAt 8 c.rsp0.toNat = some (some retAddr)
  /-- `c.rsp0 + 8` does not wrap 64-bit addresses -/
  noWrap : c.rsp0.toNat + 8 < 2 ^ 64

/-- Steps a final `ret` instruction when `rsp = c.rsp0` and `[c.rsp0]` holds `retAddr`. -/
public theorem step_ret {c : StubCtx} {pc : Nat} {s : MachState} {retAddr : BitVec 64}
    (atS : AtPc c pc s) (hret : RetReady c pc s retAddr) :
    BoundedRun c.model 1 s { s.setReg .rsp (c.rsp0 + 8) with rip := retAddr } := by
  have hstep :=
    step_at { env := c.env, state := s, code := c.code, pc, instr := .ret, expected := .plain .ret }
      ⟨⟨c.layout, c.patched⟩, atS.placed, atS.running, atS.rip, hret.instrAt, by simp, rfl, rfl⟩
  simp only [exec, execPlain, MachState.pop, bind, hret.rspEq, Option.bind_some, hret.retAt,
    Option.pure_def] at hstep
  have hadd : (c.rsp0 + 8).toNat = c.rsp0.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hret.noWrap]
  have hlo : c.rsp0.toNat - 128 ≤ (c.rsp0 + 8).toNat := by
    rw [hadd]
    omega
  have hhi : (c.rsp0 + 8).toNat ≤ c.rsp0.toNat + 8 := by
    rw [hadd]
    omega
  have hsp : c.spWin { s.setReg .rsp (c.rsp0 + 8) with rip := retAddr } :=
    ⟨(c.rsp0 + 8 : BitVec 64), by
      change (s.setReg .rsp (c.rsp0 + 8)).regs .rsp = some (c.rsp0 + 8)
      simp [setReg], hlo, hhi⟩
  exact BoundedRun.single atS.spOk (winStep_of_atPc atS ⟨hret.instrAt, by simp, hstep⟩) hsp

/-- Preconditions for stepping `call sym` at `pc` into its kernel32 thunk entry state. This is
proof-only evidence. -/
public structure CallThunkReady (c : StubCtx) (pc off : Nat) (sym : String) (s : MachState) :
    Prop where
  /-- `call sym` sits at index `pc` -/
  instrAt : c.instrs[pc]? = some (.call sym)
  /-- `rsp` sits `off` bytes below `c.rsp0` -/
  rspEq : s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 off)
  /-- pushing the 8-byte return address stays within the 128-byte stub frame -/
  room : off + 8 ≤ 128

/-- Outcome of stepping `call sym` to its kernel32 thunk entry state. This is proof-only
evidence. -/
public structure CallThunkOut (c : StubCtx) (pc : Nat) (sym : String) (off : Nat)
    (src entry : MachState) : Prop where
  /-- one-step pure run pushing the return address into `[rsp0 - (off + 8), rsp0 - off)` -/
  pure :
    PureRun c.model
      ⟨(· = .rsp), InSpan (c.rsp0.toNat - (off + 8)) (c.rsp0.toNat - off), fun _ => False⟩ 1 src
      entry
  /-- the next Windows step invokes `kernel32Call` for `sym` -/
  stepKernel : c.step entry = kernel32Call c.env c.call.loaded.stdHandles sym entry
  /-- the stub bytes remain placed in `entry.mem` -/
  placed : CodePlaced c.env entry.mem c.call.placement c.bytes
  /-- `rsp` drops by 8 to `c.rsp0 - (off + 8)` -/
  rspEq : entry.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 (off + 8))
  /-- `entry.pop` pops return address `pc + 1` and restores `c.rsp0 - off` -/
  popEq :
    entry.pop = some ⟨some (c.pcAddr (pc + 1)), entry.setReg .rsp (c.rsp0 - BitVec.ofNat 64 off)⟩

/-- Steps `call sym` at `pc` into the kernel32 thunk entry state. -/
public theorem step_callThunk {c : StubCtx} {pc off : Nat} {sym : String} {s : MachState}
    (atS : AtPc c pc s) (hcall : CallThunkReady c pc off sym s) :
    ∃ entry, CallThunkOut c pc sym off s entry := by
  have hmin := c.minAddr
  have hoff := hcall.room
  let r := c.rsp0 - BitVec.ofNat 64 off - 8
  have hsub : r = c.rsp0 - BitVec.ofNat 64 (off + 8) :=
    bv_sub_sub c.rsp0 off 8 (by omega) (by omega)
  have hnat : r.toNat = c.rsp0.toNat - (off + 8) := by
    rw [hsub]
    exact sub_toNat c.rsp0 (off + 8) (by omega)
  have hw : s.mem.writable r.toNat 8 = true := by
    rw [hnat]
    exact c.writable_of atS.regions (by omega) (by omega)
  obtain ⟨addr, haddr⟩ := Sel.call_symbol c.code ⟨c.assembled, c.patched⟩ hcall.instrAt
  have hstep :=
    call_step { env := c.env, code := c.code, state := s, index := pc, sym, addr }
      ⟨c.assembled, c.patched, atS.placed, hcall.instrAt, haddr, atS.running, atS.rip⟩
  simp only [exec, atS.rip, callRel_target, c.noC sym addr haddr,
    push_eq (c.pcAddr (pc + 1)) hcall.rspEq hw, Option.pure_def, bind, Option.bind_some] at hstep
  let entry := calleeEntry s (c.rsp0 - BitVec.ofNat 64 off) (c.pcAddr (pc + 1)) addr
  have hrspE : entry.regs .rsp = some r := by simp [entry, calleeEntry, setReg, r]
  have hrspEq : entry.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 (off + 8)) :=
    hrspE.trans (congrArg some hsub)
  have hmemF : MemFrame c.model s entry (InSpan (c.rsp0.toNat - (off + 8)) (c.rsp0.toNat - off)) :=
    (MemFrame.of_writeNat (m := c.model) (src := s) (dst := entry) (addr := r.toNat) (count := 8)
          (val := (c.pcAddr (pc + 1)).toNat) rfl
          (MachState.stored_undef (s.setReg .rsp r) 8 r.toNat (c.pcAddr (pc + 1)))).weakenSpan
      (by omega) (by omega)
  have hlE : entry.loadAt 8 r.toNat = some (some (c.pcAddr (pc + 1))) :=
    MachState.loadAt_stored_same8 _ (c.pcAddr (pc + 1)) hw
  refine
    ⟨entry,
      ⟨BoundedRun.single atS.spOk (winStep_of_atPc atS ⟨hcall.instrAt, by simp, hstep⟩)
          (c.spIn_sub (k := off + 8) hoff hrspEq),
        fun _ hr => by
        dsimp only at hr
        simp [entry, calleeEntry, setReg, hr], hmemF, fun _ _ ha => by
        simp only [entry, calleeEntry, MachState.stored, markBytes, setReg]
        split <;>
          first
          | rfl
          | exact ha,
        rfl, rfl⟩,
      by
      simp [StubCtx.step, windowsStep, entry, calleeEntry, setReg, atS.running,
        c.thunks sym addr haddr],
      codePlaced_of_kept atS.placed
        (MemKept.of_storeAt
            (MachState.storeAt_some (state := s.setReg .rsp r) (c.pcAddr (pc + 1)) hw)).1,
      hrspEq, ?_⟩
  dsimp only [MachState.pop, bind]
  rw [hrspE, Option.bind_some, hlE]
  dsimp only [Option.bind, Option.pure_def, r]
  rw [BitVec.sub_add_cancel]

end Millipede.X64
