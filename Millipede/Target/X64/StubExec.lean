module

public import Millipede.Target.X64.Windows
public import Millipede.Target.X64.AsmRuns
public import Millipede.Target.X64.MachLemmas
public import Millipede.Target.X64.LinkFacts
public import Millipede.Backend.MachRun

/-!
# Symbolic straight-line and frame-slot execution for x86-64 Windows stubs

Defines `StubCtx`, `AtPc`, the total straight-line evaluator `simStep` and `simExec` with static
footprint soundness `simExec_sound`, symbolic frame-slot laws `push3_loads`, `scrub4`, and
`evalEpilogue10`, and the Win64 call-gate combinators `step_callThunk`, `evalKernel32Call`,
`evalK32Exit`, `evalK32GetStd`, and `step_ret`.
-/

namespace Millipede.X64

open Millipede.Backend
open MachState (setReg setRegOpt markBytes)
open SelTarget (writable_sub access_of_regions)

/-! ## Shared arithmetic, memory, and layout helpers -/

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

/-- `stdStream` maps `(-10) - fd` back to `fd` for `fd < 3`. -/
private theorem stdStream_sub_ten {fd : BitVec 64} (hlt : fd.toNat < 3) :
    stdStream (BitVec.ofNat 64 (2 ^ 64 - 10) - fd) = some fd.toNat := by
  have hv : (BitVec.ofNat 64 (2 ^ 64 - 10) - fd).toNat = 2 ^ 64 - 10 - fd.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hltFd := fd.isLt
    omega
  simp [stdStream, hv, show (2 ^ 64 - 10 - fd.toNat) % 2 ^ 32 = 2 ^ 32 - 10 - fd.toNat by omega,
    show 2 ^ 32 - 12 ≤ 2 ^ 32 - 10 - fd.toNat by omega]
  omega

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
private theorem writable_stored (s : MachState) (c a : Nat) (v : BitVec 64) (a' c' : Nat) :
    (s.stored c a v).mem.writable a' c' = s.mem.writable a' c' :=
  Memory.writable_writeNat s.mem a c v.toNat a' c'

/-- A `loadAt` disjoint from an earlier `MachState.stored` returns the prior value. -/
private theorem loadAt_stored_apart (s : MachState) {c1 a1 c2 a2 : Nat} {v : BitVec 64}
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

/-- Any non-label instruction at index `pc` has a byte offset strictly below `code.bytes.length`.
The proof decodes the instruction's encoding to show its length is positive and compares with the
patched byte length. -/
public theorem nonLabel_offset_lt {code : PatchedCode} {pc : Nat} {instr : Instr}
    (hvalid : code.Valid) (hget : code.instrs[pc]? = some instr) (hnl : ∀ l, instr ≠ .label l) :
    code.asm.offsets.getD pc 0 < code.bytes.length := by
  have hok := hvalid.layout.instrOk pc instr hget
  unfold AsmOut.instrOk at hok
  split at hok
  · exact absurd rfl (hnl _)
  split at hok <;> try cases hok
  split at hok <;> try cases hok
  rename_i enc henc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hpos : 0 < enc.length := by
    have hd := decode_encode _ enc [] henc
    cases enc with
    | nil => simp [decode, decodeParsed, readPrefixes, decodeOpcode] at hd
    | cons _ _ => exact Nat.zero_lt_succ _
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hle := hvalid.layout.le_length (pc + 1) (by omega)
  have hlen : code.bytes.length = code.asm.bytes.length :=
    (patched_keeps (code := code) hvalid code.asm.bytes.length fun _ hr =>
        .inr (hvalid.layout.reloc_fit _ hr)).1
  omega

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

/-- A slice `(code.drop pc).take n` sits verbatim in `c.instrs` when `c.instrs = code`. The proof
rewrites `c.instrs` to `code` and applies `List.getElem?_take_of_lt` and `List.getElem?_drop`. -/
public theorem StubCtx.slice_of_eq (c : StubCtx) {code : List Instr} (heq : c.instrs = code)
    (pc n : Nat) :
    ∀ k < ((code.drop pc).take n).length, c.instrs[pc + k]? = ((code.drop pc).take n)[k]? := by
  intro k hk
  simp only [List.length_take] at hk
  rw [heq, List.getElem?_take_of_lt (by omega), List.getElem?_drop]

/-- The Win64 ABI alignment and 32-byte shadow-space writability check succeeds at `rsp0 - (off + 8)`
for stub call offsets `40` and `72`. The proof reduces the offset arithmetic via `sub_toNat` and
discharges writability with `StubCtx.writable_of`. -/
public theorem StubCtx.k32Guard_false (c : StubCtx) {s : MachState} {off : Nat}
    (hreg : s.mem.regions = c.call.state.mem.regions) (hoff : off = 40 ∨ off = 72) :
    (decide ((c.rsp0 - BitVec.ofNat 64 (off + 8)).toNat % 16 ≠ 8) ||
        !s.mem.writable ((c.rsp0 - BitVec.ofNat 64 (off + 8)).toNat + 8) 32) =
      false := by
  have hmin := c.minAddr
  have halign := c.aligned
  have hmod : off % 16 = 8 := by rcases hoff with rfl | rfl <;> decide
  have hroom : 32 ≤ off ∧ off + 8 ≤ 128 := by rcases hoff with rfl | rfl <;> decide
  rw [sub_toNat c.rsp0 (off + 8) (by omega), c.writable_of hreg (by omega) (by omega)]
  simp [show (c.rsp0.toNat - (off + 8)) % 16 = 8 by omega]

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

/-- Witness that instruction `i` at `pc` is non-label and steps `s` to `t` under `step c.env`.
This is proof-only evidence. -/
private structure AtPcStepOk (c : StubCtx) (pc : Nat) (s t : MachState) (i : Instr) : Prop where
  /-- instruction `i` sits at index `pc` -/
  instrAt : c.instrs[pc]? = some i
  /-- `i` is not a label -/
  nonLabel : ∀ l, i ≠ .label l
  /-- `step c.env` steps `s` to `t` -/
  stepped : step c.env s = some t

/-- On a non-label stub instruction at `pc`, `c.step` agrees with `step c.env`. -/
private theorem winStep_of_atPc {c : StubCtx} {pc : Nat} {s t : MachState} {i : Instr}
    (atS : AtPc c pc s) (hstep : AtPcStepOk c pc s t i) : c.step s = some t := by
  have hoff :=
    nonLabel_offset_lt (code := c.code) ⟨c.layout, c.patched⟩ hstep.instrAt hstep.nonLabel
  simp [StubCtx.step, windowsStep, atS.running, atS.rip, c.noImport _ hoff, hstep.stepped]

/-! ## Direct `MachState` straight-line stub evaluator -/

/-- Agreement between two `MachState`s on registers, memory, and undefinedness marks, ignoring
`rip` and `flags`. -/
@[expose]
public def MachEquiv (a b : MachState) : Prop :=
  a.regs = b.regs ∧ a.mem = b.mem ∧ a.undef = b.undef

/-- `MachEquiv` gives register-map equality. -/
private theorem MachEquiv.regsEq {a b : MachState} (h : MachEquiv a b) : a.regs = b.regs :=
  h.1

/-- `MachEquiv` gives memory equality. -/
private theorem MachEquiv.memEq {a b : MachState} (h : MachEquiv a b) : a.mem = b.mem :=
  h.2.1

/-- `MachEquiv` gives undefinedness-map equality. -/
private theorem MachEquiv.undefEq {a b : MachState} (h : MachEquiv a b) : a.undef = b.undef :=
  h.2.2

/-- `MachEquiv` preserves `loadAt`. -/
public theorem MachEquiv.loadAt {a b : MachState} (h : MachEquiv a b) (count addr : Nat) :
    a.loadAt count addr = b.loadAt count addr := by
  simp [MachState.loadAt, MachState.anyUndef, h.memEq, h.undefEq]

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

/-- Preconditions for running a straight-line instruction block `seg` via `simExec`. This is
proof-only evidence. -/
public structure StubBlockReady (c : StubCtx) (fp : Footprint Reg) (pc spOff : Nat)
    (seg : List Instr) (s : MachState) : Prop where
  /-- live invariants at instruction `pc` -/
  atPc : AtPc c pc s
  /-- stack offset lies within the 128-byte runtime stack window -/
  spLe : spOff ≤ 128
  /-- `rsp` sits at `c.rsp0 - spOff` -/
  rsp : s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 spOff)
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
entry state. This is data. -/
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

/-- Copies `sym`'s registers, memory, and definedness onto `s` with updated `rip` and `flags`. -/
private abbrev withMeta (s sym : MachState) (rip : BitVec 64) (fl : Flags) : MachState :=
  { sym with
    rip, flags := fl, world := s.world, exitStatus := s.exitStatus }

/-- Agreement between two `MachState`s on `rip`, `flags`, `world`, and `exitStatus`. This is
proof-only evidence. -/
private structure MachMetaEq (a b : MachState) : Prop where
  /-- instruction pointers match -/
  rip : a.rip = b.rip
  /-- processor flags match -/
  flags : a.flags = b.flags
  /-- external worlds match -/
  world : a.world = b.world
  /-- exit statuses match -/
  exitStatus : a.exitStatus = b.exitStatus

/-- Equality between two `MachState`s sharing `MachEquiv` and `MachMetaEq`. -/
private theorem machState_eq {a b : MachState} (heq : MachEquiv a b) (hmeta : MachMetaEq a b) :
    a = b := by
  cases a
  cases b
  cases hmeta
  simp_all [MachEquiv]

/-- Agreement between `bM` and `s` on `flags`, `world`, and `exitStatus` for `stored_withMeta`.
This is proof-only evidence. -/
private structure StoredMetaEq (s bM : MachState) : Prop where
  /-- processor flags match -/
  flags : bM.flags = s.flags
  /-- external worlds match -/
  world : bM.world = s.world
  /-- exit statuses match -/
  exitStatus : bM.exitStatus = s.exitStatus

/-- `MachState.stored` on `bM` agrees with `withMeta s (base.stored 8 a v)` whenever `bM` matches
`base` on registers, memory, and undefinedness and matches `s` on flags, world, and exit status. -/
private theorem stored_withMeta {s bM base : MachState} {rip : BitVec 64} {a : Nat} {v : BitVec 64}
    (heq : MachEquiv bM base) (hmeta : StoredMetaEq s bM) :
    { bM.stored 8 a v with rip } = withMeta s (base.stored 8 a v) rip s.flags :=
  machState_eq
    ⟨by simp [MachState.stored, markBytes, heq.regsEq], by simp [MachState.stored, heq.memEq], by
      funext x
      simp [MachState.stored_undef, heq.undefEq]⟩
    ⟨rfl, hmeta.flags, hmeta.world, hmeta.exitStatus⟩

/-- Witness that `i` is a plain instruction whose `execPlain` produces `withMeta b.state sym'`.
This is proof-only evidence. -/
private structure PlainExecEq (b : StubBlockSite) (i : Instr) (sym' : MachState) : Prop where
  /-- `i` is classified as a plain control instruction -/
  plain : ctlOf i = .plain
  /-- `execPlain` produces `withMeta b.state sym'` for some flags -/
  exec :
    ∃ fl,
      execPlain b.state (b.ctx.pcAddr (b.pc + 1)) i =
        some (withMeta b.state sym' (b.ctx.pcAddr (b.pc + 1)) fl)

/-- Postconditions for finishing one plain stub instruction step in `simStep_finish`. This is
proof-only evidence. -/
private structure SimStepPost (b : StubBlockSite) (i : Instr) (sym' : MachState) : Prop where
  /-- next stack offset stays within 128 -/
  spLe : stubNextSpOff b.spOff i ≤ 128
  /-- `rsp` moves to `b.ctx.rsp0 - stubNextSpOff b.spOff i` -/
  rsp : sym'.regs .rsp = some (b.ctx.rsp0 - BitVec.ofNat 64 (stubNextSpOff b.spOff i))
  /-- registers outside `b.fp.modRegs` are unchanged -/
  regs : ∀ r, ¬b.fp.modRegs r → sym'.regs r = b.state.regs r
  /-- memory and undefinedness outside `b.fp.modMem` are unchanged -/
  mem : MemFrame b.ctx.model b.state sym' b.fp.modMem
  /-- definedness outside `b.fp.clobberUndef` is preserved -/
  undefPres : ∀ a, ¬b.fp.clobberUndef a → b.state.undef a = false → sym'.undef a = false

/-- Finishes any 1-step plain stub instruction whose `execPlain` produces `withMeta b.state sym'`. -/
private theorem simStep_finish {b : StubBlockSite} {i : Instr} {sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [i] b.state) (hex : PlainExecEq b i sym')
    (hpost : SimStepPost b i sym') :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s' sym' := by
  have hplain := hex.plain
  obtain ⟨fl, hexFl⟩ := hex.exec
  have hi : b.ctx.instrs[b.pc]? = some i := by simpa using ready.slice 0 Nat.zero_lt_one
  have hnl : ∀ l, i ≠ .label l := by cases i <;> simp_all [ctlOf]
  have hstep :=
    step_at ⟨b.ctx.env, b.state, b.ctx.code, b.pc, i, .plain i⟩
      ⟨⟨b.ctx.layout, b.ctx.patched⟩, ready.atPc.placed, ready.atPc.running, ready.atPc.rip, hi,
        hnl, by cases i <;> simp_all [ctlOf, relocAt], by cases i <;> simp_all [ctlOf, expectedAt]⟩
  dsimp only at hstep
  rw [show
      exec b.ctx.env b.state (b.ctx.pcAddr (b.pc + 1)) (.plain i) =
        execPlain b.state (b.ctx.pcAddr (b.pc + 1)) i
      by cases i <;> simp_all [ctlOf, exec],
    hexFl] at hstep
  have hk := MemKept.of_execPlain hexFl
  have hspOk := b.ctx.spIn_sub hpost.spLe hpost.rsp
  exact
    ⟨_,
      ⟨BoundedRun.single ready.atPc.spOk (winStep_of_atPc ready.atPc ⟨hi, hnl, hstep⟩) hspOk,
        hpost.regs, ⟨hpost.mem.regions, hpost.mem.bytes, hpost.mem.undef⟩, hpost.undefPres, rfl,
        rfl⟩,
      ⟨hk.2.1.trans ready.atPc.running, codePlaced_of_kept ready.atPc.placed hk.1, rfl, hspOk,
        hk.1.regions.trans ready.atPc.regions⟩,
      hpost.spLe, hpost.rsp, ⟨rfl, rfl, rfl⟩⟩

/-- Combined preconditions for stepping one symbolic instruction `i` from a state matching `sym`.
This is proof-only evidence. -/
private structure SimStepReady (b : StubBlockSite) (i : Instr) (sym : MachState) : Prop where
  /-- single-instruction block preconditions on `b.state` -/
  block : StubBlockReady b.ctx b.fp b.pc b.spOff [i] b.state
  /-- `b.state` matches `sym` on registers, memory, and undefinedness -/
  equiv : MachEquiv b.state sym

/-- Description of a 1-step register update setting `dst` to `val`. This is data. -/
private structure Reg1Update where
  /-- instruction executed -/
  instr : Instr
  /-- destination register written -/
  dst : Reg
  /-- value written into `dst` -/
  val : BitVec 64

/-- Preconditions for finishing one register-only update in `reg1_step_out`. This is proof-only
evidence. -/
private structure Reg1StepReq (b : StubBlockSite) (u : Reg1Update) (sym : MachState) : Prop where
  /-- instruction is classified as plain -/
  plain : ctlOf u.instr = .plain
  /-- `execPlain` updates only `u.dst` to `u.val` -/
  exec :
    ∃ fl,
      execPlain b.state (b.ctx.pcAddr (b.pc + 1)) u.instr =
        some
          { b.state.setReg u.dst u.val with
            rip := b.ctx.pcAddr (b.pc + 1), flags := fl }
  /-- destination register lies inside `b.fp.modRegs` -/
  modReg : b.fp.modRegs u.dst
  /-- next stack offset stays within 128 -/
  spLe : stubNextSpOff b.spOff u.instr ≤ 128
  /-- `rsp` after setting `u.dst` matches the updated stack offset -/
  rsp :
    (sym.setReg u.dst u.val).regs .rsp =
      some (b.ctx.rsp0 - BitVec.ofNat 64 (stubNextSpOff b.spOff u.instr))

/-- Builds `StubBlockOut` for any 1-step register-only update described by `u`. -/
private theorem reg1_step_out {b : StubBlockSite} {u : Reg1Update} {sym : MachState}
    (ready : SimStepReady b u.instr sym) (req : Reg1StepReq b u sym) :
    ∃ s',
      StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff u.instr) 1 b.state s'
        (sym.setReg u.dst u.val) := by
  obtain ⟨fl, hexFl⟩ := req.exec
  rw [show
      { b.state.setReg u.dst u.val with
          rip := b.ctx.pcAddr (b.pc + 1), flags := fl } =
        withMeta b.state (sym.setReg u.dst u.val) (b.ctx.pcAddr (b.pc + 1)) fl
      from
      machState_eq ⟨by simp [setReg, ready.equiv.regsEq], ready.equiv.memEq, ready.equiv.undefEq⟩
        ⟨rfl, rfl, rfl, rfl⟩] at hexFl
  exact
    simStep_finish ready.block ⟨req.plain, fl, hexFl⟩
      ⟨req.spLe, req.rsp, fun r hr => by
        have hne : r ≠ u.dst := fun e => by
          rw [e] at hr
          exact hr req.modReg
        simp [setReg, hne, ready.equiv.regsEq],
        ⟨by simp [setReg, ready.equiv.memEq], fun _ _ => by simp [setReg, ready.equiv.memEq],
          fun _ _ => by simp [setReg, ready.equiv.undefEq]⟩,
        fun _ _ h => by simpa [setReg, ← ready.equiv.undefEq] using h⟩

/-- Preconditions for finishing one non-`rsp` register update in `reg1_nonRsp_out`. This is
proof-only evidence. -/
private structure Reg1NonRspReq (b : StubBlockSite) (u : Reg1Update) : Prop where
  /-- destination register is not `rsp` -/
  nonRsp : u.dst ≠ .rsp
  /-- stack offset does not change -/
  spSame : stubNextSpOff b.spOff u.instr = b.spOff
  /-- destination register lies inside `b.fp.modRegs` -/
  modReg : b.fp.modRegs u.dst
  /-- instruction is classified as plain -/
  plain : ctlOf u.instr = .plain
  /-- `execPlain` updates only `u.dst` to `u.val` -/
  exec :
    ∃ fl,
      execPlain b.state (b.ctx.pcAddr (b.pc + 1)) u.instr =
        some
          { b.state.setReg u.dst u.val with
            rip := b.ctx.pcAddr (b.pc + 1), flags := fl }

/-- Specialization of `reg1_step_out` for a non-`rsp` destination leaving `spOff` unchanged. -/
private theorem reg1_nonRsp_out {b : StubBlockSite} {u : Reg1Update} {sym : MachState}
    (ready : SimStepReady b u.instr sym) (req : Reg1NonRspReq b u) :
    ∃ s',
      StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff u.instr) 1 b.state s'
        (sym.setReg u.dst u.val) :=
  reg1_step_out ready
    ⟨req.plain, req.exec, req.modReg, by
      rw [req.spSame]
      exact ready.block.spLe, by
      rw [req.spSame]
      simpa [setReg, req.nonRsp.symm, ready.equiv.regsEq] using ready.block.rsp⟩

/-- Description of a 1-step 8-byte store writing `val` to `addr`. This is data. -/
private structure Store1Update where
  /-- instruction executed -/
  instr : Instr
  /-- byte address written -/
  addr : Nat
  /-- 64-bit value stored -/
  val : BitVec 64

/-- Preconditions for finishing one 8-byte stub store step onto `base` in `store1_step_out`. This
is proof-only evidence. -/
private structure Store1Post (b : StubBlockSite) (u : Store1Update) (base : MachState) : Prop where
  /-- instruction is classified as plain -/
  plain : ctlOf u.instr = .plain
  /-- `execPlain` stores `u.val` at `u.addr` onto `base` -/
  exec :
    execPlain b.state (b.ctx.pcAddr (b.pc + 1)) u.instr =
      some (withMeta b.state (base.stored 8 u.addr u.val) (b.ctx.pcAddr (b.pc + 1)) b.state.flags)
  /-- `base` memory matches `b.state` -/
  memEq : base.mem = b.state.mem
  /-- `base` undefinedness matches `b.state` -/
  undefEq : base.undef = b.state.undef
  /-- next stack offset stays within 128 -/
  spLe : stubNextSpOff b.spOff u.instr ≤ 128
  /-- `rsp` in `base` matches the updated offset -/
  rsp : base.regs .rsp = some (b.ctx.rsp0 - BitVec.ofNat 64 (stubNextSpOff b.spOff u.instr))
  /-- non-modified registers in `base` match `b.state` -/
  regs : ∀ r, ¬b.fp.modRegs r → base.regs r = b.state.regs r
  /-- stored 8-byte span lies in `b.fp.modMem` -/
  span : ∀ a, InSpan u.addr (u.addr + 8) a → b.fp.modMem a

/-- Builds `StubBlockOut` for a 1-step 8-byte store onto `base` matching `b.state`'s memory. -/
private theorem store1_step_out {b : StubBlockSite} {u : Store1Update} {base : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff [u.instr] b.state)
    (hpost : Store1Post b u base) :
    ∃ s',
      StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff u.instr) 1 b.state s'
        (base.stored 8 u.addr u.val) :=
  simStep_finish ready ⟨hpost.plain, b.state.flags, hpost.exec⟩
    ⟨hpost.spLe, by simpa [MachState.stored, markBytes] using hpost.rsp, fun r hr => by
      simpa [MachState.stored, markBytes] using hpost.regs r hr,
      (MemFrame.of_writeNat (m := b.ctx.model) (src := b.state) (val := u.val.toNat)
            (by simp [MachState.stored, hpost.memEq])
            (fun _ => by simp [MachState.stored_undef, hpost.undefEq])).weaken
        hpost.span,
      fun _ _ ha => by
      simp only [MachState.stored_undef, hpost.undefEq]
      split
      · rfl
      · exact ha⟩

/-- Soundness of one symbolic step for non-`rsp` pure register instructions. -/
private theorem simStep_pure_sound {b : StubBlockSite} {i : Instr} {sym sym' : MachState}
    (ready : SimStepReady b i sym) (hstep : simStep b.ctx.rsp0 b.spOff sym i = some sym')
    (hkind :
      match i with
      | .aluRI _ _ _ | .store64 _ _ | .push _ | .pop _ => False
      | _ => True) :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s' sym' := by
  have hfits := ready.block.fits.1
  cases i with
  | movRR d r =>
    simp only [simStep] at hstep
    split at hstep <;> try cases hstep
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact
      reg1_nonRsp_out (u := ⟨_, d, v⟩) ready
        ⟨‹_›, rfl, hfits, rfl, b.state.flags, by simp [execPlain, ready.equiv.regsEq, hv, setReg]⟩
  | movRI d n =>
    simp only [simStep] at hstep
    split at hstep <;> cases hstep
    exact
      reg1_nonRsp_out (u := ⟨_, d, BitVec.ofNat 64 n⟩) ready
        ⟨‹_›, rfl, hfits, rfl, b.state.flags, rfl⟩
  | aluRR op d r =>
    cases op <;> simp only [simStep] at hstep <;> try cases hstep
    split at hstep <;> try cases hstep
    obtain ⟨l, hl, hr⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact
      reg1_nonRsp_out (u := ⟨_, d, l - v⟩) ready
        ⟨‹_›, rfl, hfits, rfl, (AluOp.sub.eval l v).flags, by
          simp [execPlain, bind, ready.equiv.regsEq, hl, hv,
            show (AluOp.sub.eval l v).value = some (l - v) from rfl]⟩
  | lea d m =>
    rcases m with ⟨base, disp, idx⟩
    cases base <;> cases idx <;> simp only [simStep] at hstep <;> try cases hstep
    split at hstep <;> cases hstep
    rename_i hc
    exact
      reg1_nonRsp_out (u := ⟨_, d, BitVec.ofNat 64 (b.ctx.rsp0.toNat - (b.spOff - disp.toNat))⟩)
        ready
        ⟨hc.1, rfl, hfits, rfl, b.state.flags, by
          simp only [execPlain, bind]
          rw [show disp = (disp.toNat : Int) by omega,
            b.ctx.addr_rsp_sub ready.block.rsp ready.block.spLe hc.2.2]
          rfl⟩
  | load32 d m =>
    rcases m with ⟨base, disp, idx⟩
    cases base <;> cases idx <;> simp only [simStep] at hstep <;> try cases hstep
    split at hstep <;> try cases hstep
    rename_i hc
    obtain ⟨o, hld, ho⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact
      reg1_nonRsp_out (u := ⟨_, d, v⟩) ready
        ⟨hc.1, rfl, hfits, rfl, b.state.flags, by
          simp only [execPlain, MachState.load, bind]
          rw [show disp = (disp.toNat : Int) by omega,
            b.ctx.addr_rsp_sub ready.block.rsp ready.block.spLe hc.2.2, Option.bind_some,
            ready.equiv.loadAt, hld]
          rfl⟩
  | aluRI _ _ _
  | store64 _ _
  | push _
  | pop _ => cases hkind
  | _ => simp [simStep] at hstep

/-- Soundness of one symbolic step for `add/sub rsp, imm` and `pop`. -/
private theorem simStep_adjPop_sound {b : StubBlockSite} {i : Instr} {sym sym' : MachState}
    (ready : SimStepReady b i sym) (hstep : simStep b.ctx.rsp0 b.spOff sym i = some sym')
    (hkind :
      match i with
      | .aluRI _ _ _ | .pop _ => True
      | _ => False) :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s' sym' := by
  have hfits := ready.block.fits.1
  have hmin := b.ctx.minAddr
  have hspLe := ready.block.spLe
  cases i with
  | aluRI op dst
    imm =>
    cases op <;> cases dst <;> simp only [simStep] at hstep <;> try cases hstep
    · split at hstep <;> cases hstep
      rename_i hc
      exact
        reg1_step_out (u := ⟨_, .rsp, _⟩) ready
          ⟨rfl,
            ⟨_, by
              simp only [execPlain, bind, ready.block.rsp, Option.bind_some, AluOp.eval,
                ofInt_eq_ofNat_nonneg hc.1, bv_sub_add b.ctx.rsp0 b.spOff imm.toNat hc.2 (by omega)]
              rfl⟩,
            hfits, Nat.le_trans (Nat.sub_le ..) hspLe, by simp [stubNextSpOff, setReg]⟩
    · split at hstep <;> cases hstep
      rename_i hc
      exact
        reg1_step_out (u := ⟨_, .rsp, _⟩) ready
          ⟨rfl,
            ⟨_, by
              simp only [execPlain, bind, ready.block.rsp, Option.bind_some, AluOp.eval,
                ofInt_eq_ofNat_nonneg hc.1,
                bv_sub_sub b.ctx.rsp0 b.spOff imm.toNat (by omega) (by omega)]
              rfl⟩,
            hfits, hc.2, by simp [stubNextSpOff, setReg]⟩
  | pop d =>
    simp only [simStep] at hstep
    split at hstep <;> try cases hstep
    rename_i hc
    obtain ⟨o, hld, ho⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.mp ho
    have ha :
      b.ctx.rsp0 - BitVec.ofNat 64 b.spOff + 8 = b.ctx.rsp0 - BitVec.ofNat 64 (b.spOff - 8) := by
      simpa using bv_sub_add b.ctx.rsp0 b.spOff 8 hc.2 (by omega)
    exact
      simStep_finish ready.block
        ⟨rfl, b.state.flags, by
          simp only [execPlain, MachState.pop, bind, ready.block.rsp, Option.bind_some,
            sub_toNat b.ctx.rsp0 b.spOff (by omega), ready.equiv.loadAt, hld, ha, Option.pure_def,
            setRegOpt]
          exact
            congrArg some
              (machState_eq
                ⟨by simp [setReg, ready.equiv.regsEq], ready.equiv.memEq, ready.equiv.undefEq⟩
                ⟨rfl, rfl, rfl, rfl⟩)⟩
        ⟨Nat.le_trans (Nat.sub_le ..) hspLe, by simp [stubNextSpOff, setReg, hc.1.symm], fun q hq =>
          by
          have h1 : q ≠ .rsp := fun e => hq (Eq.substr e hfits.1)
          have h2 : q ≠ d := fun e => hq (Eq.substr e hfits.2)
          simp [setReg, h1, h2, ready.equiv.regsEq],
          ⟨by simp [setReg, ready.equiv.memEq], fun _ _ => by simp [setReg, ready.equiv.memEq],
            fun _ _ => by simp [setReg, ready.equiv.undefEq]⟩,
          fun _ _ h => by simpa [setReg, ← ready.equiv.undefEq] using h⟩
  | _ => cases hkind

/-- Soundness of one symbolic step for `store64` and `push`. -/
private theorem simStep_store_sound {b : StubBlockSite} {i : Instr} {sym sym' : MachState}
    (ready : SimStepReady b i sym) (hstep : simStep b.ctx.rsp0 b.spOff sym i = some sym')
    (hkind : (∃ m r, i = .store64 m r) ∨ ∃ r, i = .push r) :
    ∃ s', StubBlockOut b.ctx b.fp b.pc (stubNextSpOff b.spOff i) 1 b.state s' sym' := by
  have hfits := ready.block.fits.1
  have hmin := b.ctx.minAddr
  have hspLe := ready.block.spLe
  rcases hkind with ⟨m, r, rfl⟩ | ⟨r, rfl⟩
  · rcases m with ⟨base, disp, idx⟩
    cases base <;> cases idx <;> simp only [simStep] at hstep <;> try cases hstep
    split at hstep <;> try cases hstep
    rename_i hc
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    let addr := b.ctx.rsp0.toNat - (b.spOff - disp.toNat)
    have hw : b.state.mem.writable addr 8 = true :=
      b.ctx.writable_of ready.block.atPc.regions (by omega) (by omega)
    have ha : b.state.addr { base := .rsp, disp } = some addr := by
      rw [show disp = (disp.toNat : Int) by omega]
      exact b.ctx.addr_rsp_sub ready.block.rsp hspLe hc.2
    exact
      store1_step_out (u := ⟨_, addr, v⟩) (base := sym) ready.block
        ⟨rfl, by
          simp only [execPlain, MachState.store, ha, ready.equiv.regsEq, hv,
            MachState.storeAt_some _ hw, bind, Option.bind_some, Option.pure_def, addr]
          exact congrArg some (stored_withMeta ready.equiv ⟨rfl, rfl, rfl⟩), ready.equiv.memEq.symm,
          ready.equiv.undefEq.symm, hspLe,
          (congrFun ready.equiv.regsEq.symm .rsp).trans ready.block.rsp, fun _ _ =>
          congrFun ready.equiv.regsEq.symm _, hfits⟩
  · simp only [simStep] at hstep
    split at hstep <;> try cases hstep
    rename_i hoff
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    have hsub :
      b.ctx.rsp0 - BitVec.ofNat 64 b.spOff - 8 = b.ctx.rsp0 - BitVec.ofNat 64 (b.spOff + 8) := by
      simpa using bv_sub_sub b.ctx.rsp0 b.spOff 8 (by omega) (by omega)
    have hnat :
      (b.ctx.rsp0 - BitVec.ofNat 64 b.spOff - 8).toNat = b.ctx.rsp0.toNat - (b.spOff + 8) := by
      rw [hsub]
      exact sub_toNat b.ctx.rsp0 (b.spOff + 8) (by omega)
    have hw : b.state.mem.writable (b.ctx.rsp0 - BitVec.ofNat 64 b.spOff - 8).toNat 8 = true := by
      rw [hnat]
      exact b.ctx.writable_of ready.block.atPc.regions (by omega) (by omega)
    exact
      store1_step_out (u := ⟨_, b.ctx.rsp0.toNat - (b.spOff + 8), v⟩) (base :=
        sym.setReg .rsp (b.ctx.rsp0 - BitVec.ofNat 64 (b.spOff + 8))) ready.block
        ⟨rfl, by
          dsimp only [execPlain]
          rw [ready.equiv.regsEq, hv, show b.state.pushOpt (some v) = b.state.push v from rfl,
            push_eq v ready.block.rsp hw, hnat, hsub]
          exact
            congrArg some
              (stored_withMeta
                ⟨by simp [setReg, ready.equiv.regsEq], ready.equiv.memEq, ready.equiv.undefEq⟩
                ⟨rfl, rfl, rfl⟩),
          ready.equiv.memEq.symm, ready.equiv.undefEq.symm, hoff, by simp [stubNextSpOff, setReg],
          fun q hq => by
          have hne : q ≠ .rsp := fun e => by
            rw [e] at hq
            exact hq hfits.1
          simp [setReg, hne, ready.equiv.regsEq], fun a ha => by
          dsimp only [InSpan] at ha
          exact hfits.2 a ⟨ha.1, by omega⟩⟩

/-- Internal induction for `simExec_sound` threading a `MachEquiv` symbolic state `sym`. -/
private theorem simExec_sound_go (b : StubBlockSite) {sym sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff b.seg b.state) (heq : MachEquiv b.state sym)
    (hexec : simExec b.ctx.rsp0 b.spOff b.seg sym = some sym') :
    ∃ s',
      StubBlockOut b.ctx b.fp b.pc (b.seg.foldl stubNextSpOff b.spOff) b.seg.length b.state s'
        sym' := by
  cases b with
  | mk c fp pc spOff seg s =>
    dsimp only at ready heq hexec ⊢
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
          ready.atPc, ready.spLe, ready.rsp, heq⟩
    | cons i rest ih =>
      obtain ⟨sym1, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hexec
      have r1 : StubBlockReady c fp pc spOff [i] s :=
        ⟨ready.atPc, ready.spLe, ready.rsp, fun k hk => by
          cases Nat.lt_one_iff.mp hk
          simpa using ready.slice 0 (Nat.zero_lt_succ _), ⟨ready.fits.1, trivial⟩⟩
      obtain ⟨s1, out1⟩ : ∃ s1, StubBlockOut c fp pc (stubNextSpOff spOff i) 1 s s1 sym1 := by
        let b1 : StubBlockSite := ⟨c, fp, pc, spOff, [i], s⟩
        cases i with
        | aluRI _ _ _
        | pop _ => exact simStep_adjPop_sound (b := b1) ⟨r1, heq⟩ hstep trivial
        | store64 m r => exact simStep_store_sound (b := b1) ⟨r1, heq⟩ hstep (.inl ⟨m, r, rfl⟩)
        | push r => exact simStep_store_sound (b := b1) ⟨r1, heq⟩ hstep (.inr ⟨r, rfl⟩)
        | _ => exact simStep_pure_sound (b := b1) ⟨r1, heq⟩ hstep trivial
      obtain ⟨s', out2⟩ :=
        ih (pc + 1) (stubNextSpOff spOff i) s1 (sym := sym1)
          ⟨out1.atPc, out1.spLe, out1.rsp, fun k hk => by
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using ready.slice (k + 1) (Nat.succ_lt_succ hk),
            ready.fits.2⟩
          out1.equiv hrest
      exact
        ⟨s', by simpa [Nat.add_comm 1] using out1.pure.seqSame out2.pure, by
          simpa [Nat.add_assoc, Nat.add_comm 1] using out2.atPc, out2.spLe, out2.rsp, out2.equiv⟩

/-- Evaluating `simExec` over `b.seg` at `b.pc` yields a `b.seg.length`-step pure run under `b.fp`
ending in a live state matching `sym'` modulo `rip` and `flags`. The proof delegates to
`simExec_sound_go` with reflexive `MachEquiv`. -/
public theorem simExec_sound (b : StubBlockSite) {sym' : MachState}
    (ready : StubBlockReady b.ctx b.fp b.pc b.spOff b.seg b.state)
    (hexec : simExec b.ctx.rsp0 b.spOff b.seg b.state = some sym') :
    ∃ s',
      StubBlockOut b.ctx b.fp b.pc (b.seg.foldl stubNextSpOff b.spOff) b.seg.length b.state s'
        sym' :=
  simExec_sound_go b ready ⟨rfl, rfl, rfl⟩ hexec

/-! ## Symbolic frame-slot helpers -/

/-- Symbolic state after pushing `rbp`, linking `rbp := rsp`, and pushing `rbx` and `r12`. -/
@[expose]
public def push3State (rsp0 : BitVec 64) (s : MachState) (v1 v2 v3 : BitVec 64) : MachState :=
  ((((((s.setReg .rsp (rsp0 - 8)).stored 8 (rsp0.toNat - 8) v1).setReg .rbp (rsp0 - 8)).setReg .rsp
                (rsp0 - 16)).stored
            8 (rsp0.toNat - 16) v2).setReg
        .rsp (rsp0 - 24)).stored
    8 (rsp0.toNat - 24) v3

/-- Readback witness for the three callee-saved words at `rsp0 - 8`, `rsp0 - 16`, and `rsp0 - 24`
in state `s`. This is proof-only evidence. -/
public structure SavedCalleeLoads (c : StubCtx) (s : MachState) (v1 v2 v3 : BitVec 64) : Prop where
  /-- first pushed callee-saved word reads back at `rsp0 - 8` -/
  at8 : s.loadAt 8 (c.rsp0.toNat - 8) = some (some v1)
  /-- second pushed callee-saved word reads back at `rsp0 - 16` -/
  at16 : s.loadAt 8 (c.rsp0.toNat - 16) = some (some v2)
  /-- third pushed callee-saved word reads back at `rsp0 - 24` -/
  at24 : s.loadAt 8 (c.rsp0.toNat - 24) = some (some v3)

/-- Readback of the three callee-saved words pushed by `push3State`. The proof separates the three
8-byte slots with `loadAt_stored_apart` and reads each via `MachState.loadAt_stored_same8`. -/
public theorem push3_loads {c : StubCtx} (v1 v2 v3 : BitVec 64) :
    SavedCalleeLoads c (push3State c.rsp0 c.call.state v1 v2 v3) v1 v2 v3 := by
  have hmin := c.minAddr
  have hw (k : Nat) (hk : 8 ≤ k ∧ k ≤ 128) :=
    c.writable_of (s := c.call.state) rfl (a := c.rsp0.toNat - k) (k := 8) (by omega) (by omega)
  refine
    ⟨?_, ?_,
      MachState.loadAt_stored_same8 _ v3
        (by simpa [writable_stored, writable_setReg] using hw 24 ⟨by decide, by decide⟩)⟩
  · dsimp only [push3State]
    rw [loadAt_stored_apart _ (.inr (by omega)), loadAt_setReg,
      loadAt_stored_apart _ (.inr (by omega)), loadAt_setReg, loadAt_setReg]
    exact
      MachState.loadAt_stored_same8 _ v1
        (by simpa [writable_setReg] using hw 8 ⟨by decide, by decide⟩)
  · dsimp only [push3State]
    rw [loadAt_stored_apart _ (.inr (by omega)), loadAt_setReg]
    exact
      MachState.loadAt_stored_same8 _ v2
        (by simpa [writable_stored, writable_setReg] using hw 16 ⟨by decide, by decide⟩)

/-- Symbolic state after scrubbing the 32-byte Win64 shadow space `[rsp0 - 72, rsp0 - 40)` to zero
via `rcx`. -/
@[expose]
public def scrub4 (rsp0 : BitVec 64) (s : MachState) : MachState :=
  (((((s.setReg .rcx 0).stored 8 (rsp0.toNat - 72) 0).stored 8 (rsp0.toNat - 64) 0).stored 8
        (rsp0.toNat - 56) 0).stored
    8 (rsp0.toNat - 48) 0)

/-- Every byte inside the 32-byte shadow space is marked defined by `scrub4`. The proof splits on
the four 8-byte store intervals covering `[rsp0 - 72, rsp0 - 40)`. -/
public theorem scrub4_undef_shadow {c : StubCtx} (s : MachState) {x : Nat} (hx : c.shadowSpan x) :
    (scrub4 c.rsp0 s).undef x = false := by
  have hmin := c.minAddr
  simp only [scrub4, MachState.stored_undef]
  simp only [StubCtx.shadowSpan, InSpan] at hx
  repeat
    split
    · rfl
  omega

/-- Symbolic state after popping `r12`, `rbx`, and `rbp` from `rsp0 - 24`, `rsp0 - 16`, and
`rsp0 - 8`. -/
@[expose]
public def pop3State (rsp0 : BitVec 64) (s : MachState) (v1 v2 v3 : BitVec 64) : MachState :=
  ((((((s.setReg .rsp (rsp0 - 16)).setReg .r12 v1).setReg .rsp (rsp0 - 8)).setReg .rbx v2).setReg
        .rsp (rsp0 - 0)).setReg
    .rbp v3)

/-- Evaluates `simExec` across instructions 17..26 of `transferInstrs fnName` to load the 32-bit
count into `rax`, scrub the shadow space, release 48 bytes, and pop `r12`, `rbx`, and `rbp`. The
proof preserves the saved callee-saved loads across `scrub4` via `loadAt_stored_apart` and reduces
`simExec` by `simp`. -/
public theorem evalEpilogue10 {c : StubCtx} {fnName : String} {s : MachState}
    {cnt v1 v2 v3 : BitVec 64} (hcnt : s.loadAt 4 (c.rsp0.toNat - 32) = some (some cnt))
    (hsaved : SavedCalleeLoads c s v3 v2 v1) :
    simExec c.rsp0 72 (((transferInstrs fnName).drop 17).take 10) s =
      some
        (pop3State c.rsp0 ((scrub4 c.rsp0 (s.setReg .rax cnt)).setReg .rsp (c.rsp0 - 24)) v1 v2
          v3) := by
  have hmin := c.minAddr
  let sc := scrub4 c.rsp0 (s.setReg .rax cnt)
  have hld (a : Nat) (ha : c.rsp0.toNat - 24 ≤ a) : sc.loadAt 8 a = s.loadAt 8 a := by
    simp only [sc, scrub4]
    rw [loadAt_stored_apart _ (.inr (by omega)), loadAt_stored_apart _ (.inr (by omega)),
      loadAt_stored_apart _ (.inr (by omega)), loadAt_stored_apart _ (.inr (by omega)),
      loadAt_setReg, loadAt_setReg]
  simp [transferInstrs, simExec, simStep, stubNextSpOff, hcnt, setReg_regs, loadAt_setReg,
    show
        (((((s.setReg .rax cnt).setReg .rcx 0#64).stored 8 (c.rsp0.toNat - 72) 0#64).stored 8
                    (c.rsp0.toNat - 64) 0#64).stored
                8 (c.rsp0.toNat - 56) 0#64).stored
            8 (c.rsp0.toNat - 48) 0#64 =
          sc
        from rfl,
    (hld _ (by omega)).trans hsaved.at24, (hld _ (by omega)).trans hsaved.at16,
    (hld _ (by omega)).trans hsaved.at8, pop3State, sc]

/-! ## Win64 call-gate combinators -/

/-- Machine state returned by a Win64 kernel32 call with return value `rx`, restored `rs`, return
address `rp`, and clobbered shadow space `[sh + 8, sh + 40)`. -/
@[expose]
public def win64Return (s : MachState) (rx rs rp : BitVec 64) (sh : Nat) : MachState :=
  { ((s.forgetRegs win64Volatile).setReg .rax rx).setReg .rsp rs with
    rip := rp, flags := Flags.undefined, undef := (s.markBytes (sh + 8) 32 true).undef }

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
  exact
    BoundedRun.single atS.spOk (winStep_of_atPc atS ⟨hret.instrAt, by simp, hstep⟩)
      ⟨(c.rsp0 + 8 : BitVec 64), by
        change (s.setReg .rsp (c.rsp0 + 8)).regs .rsp = some (c.rsp0 + 8)
        simp [setReg], hlo, hhi⟩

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
    exact sub_toNat c.rsp0 _ (by omega)
  have hw : s.mem.writable r.toNat 8 = true := by
    rw [hnat]
    exact c.writable_of atS.regions (by omega) (by omega)
  obtain ⟨addr, haddr⟩ := Sel.call_symbol c.code ⟨c.assembled, c.patched⟩ hcall.instrAt
  have hstep :=
    call_step ⟨c.env, c.code, s, pc, sym, addr⟩
      ⟨c.assembled, c.patched, atS.placed, hcall.instrAt, haddr, atS.running, atS.rip⟩
  simp only [exec, atS.rip, callRel_target, c.noC sym addr haddr,
    push_eq (c.pcAddr (pc + 1)) hcall.rspEq hw, Option.pure_def, bind, Option.bind_some] at hstep
  let entry := calleeEntry s (c.rsp0 - BitVec.ofNat 64 off) (c.pcAddr (pc + 1)) addr
  have hrspE : entry.regs .rsp = some r := by simp [entry, calleeEntry, setReg, r]
  have hrspEq : entry.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 (off + 8)) :=
    hrspE.trans (congrArg some hsub)
  have hlE : entry.loadAt 8 r.toNat = some (some (c.pcAddr (pc + 1))) :=
    MachState.loadAt_stored_same8 _ (c.pcAddr (pc + 1)) hw
  refine
    ⟨entry,
      ⟨BoundedRun.single atS.spOk (winStep_of_atPc atS ⟨hcall.instrAt, by simp, hstep⟩)
          (c.spIn_sub (k := off + 8) hoff hrspEq),
        fun _ hr => by
        dsimp only at hr
        simp [entry, calleeEntry, setReg, hr],
        (MemFrame.of_writeNat (m := c.model) (src := s) (dst := entry) (addr := r.toNat) (count :=
              8) (val := (c.pcAddr (pc + 1)).toNat) rfl
              (MachState.stored_undef (s.setReg .rsp r) 8 r.toNat (c.pcAddr (pc + 1)))).weakenSpan
          (by omega) (by omega),
        fun _ _ ha => by
        simp only [entry, calleeEntry, MachState.stored, markBytes, setReg]
        split
        · rfl
        · exact ha, rfl, rfl⟩,
      by
      simp [StubCtx.step, windowsStep, entry, calleeEntry, setReg, atS.running,
        c.thunks sym addr haddr],
      codePlaced_of_kept atS.placed
        (MemKept.of_storeAt
            (MachState.storeAt_some (state := s.setReg .rsp r) (c.pcAddr (pc + 1)) hw)).1,
      hrspEq, by
      dsimp only [MachState.pop, bind]
      rw [hrspE, Option.bind_some, hlE]
      dsimp only [Option.bind, Option.pure_def, r]
      rw [BitVec.sub_add_cancel]⟩

/-- Call site for completing a Win64 kernel32 call via `win64Return` at stack offset `72`. This is
data. -/
public structure K32ReturnSite where
  /-- stub execution context -/
  ctx : StubCtx
  /-- index of the `call sym` instruction -/
  pc : Nat
  /-- kernel32 symbol called -/
  sym : String
  /-- return value placed in `rax` -/
  retVal : BitVec 64
  /-- state before `call sym` -/
  src : MachState
  /-- thunk entry state after `call sym` -/
  entry : MachState
  /-- post-body state before `win64Return` -/
  mid : MachState

/-- Post-call state produced by `K32ReturnSite`. -/
public abbrev K32ReturnSite.final (k : K32ReturnSite) : MachState :=
  win64Return k.mid k.retVal (k.ctx.rsp0 - 72) (k.ctx.pcAddr (k.pc + 1)) (k.ctx.rsp0 - 80).toNat

/-- Outcome of completing a Win64 kernel32 call from `k.src` via `win64Return` on `k.mid`. This is
proof-only evidence. -/
public structure K32ReturnOut (k : K32ReturnSite) : Prop where
  /-- 2-step bounded run keeping `rsp` in window -/
  run : BoundedRun k.ctx.model 2 k.src k.final
  /-- live invariants at instruction `k.pc + 1` -/
  atNext : AtPc k.ctx (k.pc + 1) k.final
  /-- `rsp` returns to `k.ctx.rsp0 - 72` -/
  rspEq : k.final.regs .rsp = some (k.ctx.rsp0 - 72)
  /-- non-volatile registers match `k.mid` -/
  otherRegs : ∀ r, ¬(r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp) → k.final.regs r = k.mid.regs r
  /-- memory and undefinedness outside `k.ctx.shadowSpan` match `k.mid` -/
  shadowFrame : MemFrame k.ctx.model k.mid k.final k.ctx.shadowSpan
  /-- definedness outside `k.ctx.shadowSpan` is preserved from `k.mid` -/
  undefOut : ∀ x, ¬k.ctx.shadowSpan x → k.mid.undef x = false → k.final.undef x = false

/-- Live-state invariants required on `k.mid` when completing a Win64 kernel32 call via
`evalKernel32Call`. This is proof-only evidence. -/
public structure K32MidLive (k : K32ReturnSite) : Prop where
  /-- process has not exited -/
  running : k.mid.exitStatus = none
  /-- stub bytes remain placed in `k.mid.mem` -/
  placed : CodePlaced k.ctx.env k.mid.mem k.ctx.call.placement k.ctx.bytes
  /-- memory regions match entry -/
  regions : k.mid.mem.regions = k.ctx.call.state.mem.regions

/-- Composes a `CallThunkOut` at offset `72` with a `win64Return` step from `k.entry` via `k.mid`,
producing `K32ReturnOut k`. The proof concatenates the call-thunk run with a single `BoundedRun`
step and verifies register and shadow-space framing directly from `win64Return`. -/
public theorem evalKernel32Call (k : K32ReturnSite)
    (ct : CallThunkOut k.ctx k.pc k.sym 72 k.src k.entry)
    (hstep : k.ctx.step k.entry = some k.final) (hmid : K32MidLive k) : K32ReturnOut k := by
  have hmin := k.ctx.minAddr
  have h80 : (k.ctx.rsp0 - 80).toNat = k.ctx.rsp0.toNat - 80 := sub_toNat k.ctx.rsp0 80 (by omega)
  have hrspF : k.final.regs .rsp = some (k.ctx.rsp0 - 72) := by
    simp [K32ReturnSite.final, win64Return, setReg]
  have hspF : k.ctx.spWin k.final := k.ctx.spIn_sub (k := 72) (by decide) hrspF
  have hmark (x : Nat) (hx : ¬k.ctx.shadowSpan x) : k.final.undef x = k.mid.undef x := by
    simp only [K32ReturnSite.final, win64Return, markBytes, StubCtx.shadowSpan, InSpan] at hx ⊢
    split
    · omega
    · rfl
  exact
    ⟨ct.pure.run.trans
        (BoundedRun.single (k.ctx.spIn_sub (k := 80) (by decide) (by simpa using ct.rspEq)) hstep
          hspF),
      ⟨hmid.running, hmid.placed, rfl, hspF, hmid.regions⟩, hrspF, fun r h => by
      simp only [not_or] at h
      simp [K32ReturnSite.final, win64Return, setReg, MachState.forgetRegs, h.1, h.2.1, h.2.2],
      ⟨rfl, fun _ _ => rfl, hmark⟩, fun x hx hdef => (hmark x hx).trans hdef⟩

/-- Preconditions for evaluating an `"ExitProcess"` kernel32 thunk call at offset `40`. This is
proof-only evidence. -/
public structure K32ExitReq (c : StubCtx) (rdi : BitVec 64) (s5 : MachState) : Prop where
  /-- memory regions match entry -/
  regions : s5.mem.regions = c.call.state.mem.regions
  /-- `rcx` holds the exit code `rdi` -/
  rcx : s5.regs .rcx = some rdi

/-- Reduces `c.step` at an `"ExitProcess"` thunk entry at offset `40` to
`systemCall c.env s5 60 [rdi]`. The proof unfolds `kernel32Call`, discharges the Win64 ABI guard
via `k32Guard_false`, and pops the thunk return address. -/
public theorem evalK32Exit {c : StubCtx} {pc : Nat} {rdi : BitVec 64} {s4 s5 : MachState}
    (ct : CallThunkOut c pc "ExitProcess" 40 s4 s5) (h : K32ExitReq c rdi s5) :
    c.step s5 = systemCall c.env s5 60 [rdi] := by
  have hrsp5 : s5.regs .rsp = some (c.rsp0 - 48) := by simpa using ct.rspEq
  rw [ct.stepKernel]
  unfold kernel32Call
  simp only [bind, hrsp5, Option.bind_some]
  rw [show
      (decide ((c.rsp0 - 48).toNat % 16 ≠ 8) || !s5.mem.writable ((c.rsp0 - 48).toNat + 8) 32) =
        false
      from c.k32Guard_false (off := 40) h.regions (.inl rfl)]
  simp only [Bool.false_eq_true, ↓reduceIte, ct.popEq, Option.bind_some, h.rcx]

/-- Preconditions for evaluating a `"GetStdHandle"` kernel32 thunk call at offset `72`. This is
proof-only evidence. -/
public structure K32GetStdReq (c : StubCtx) (fd hw : BitVec 64) (s10 : MachState) : Prop where
  /-- `rcx` holds the Win32 standard-handle selector `-10 - fd` -/
  rcx : s10.regs .rcx = some (BitVec.ofNat 64 (2 ^ 64 - 10) - fd)
  /-- `fd` selects stdin, stdout, or stderr -/
  fdLt : fd.toNat < 3
  /-- loaded standard-handle table maps `fd` to `hw` -/
  handleAt : c.call.loaded.stdHandles[fd.toNat]? = some hw.toNat
  /-- process has not exited -/
  running : s10.exitStatus = none
  /-- memory regions match entry -/
  regions : s10.mem.regions = c.call.state.mem.regions

/-- Evaluates `call GetStdHandle` at `pc` and offset `72` into a 2-step `PureRun` under the Win64
volatile and shadow footprint together with `AtPc c (pc + 1)`. The proof unfolds `kernel32Call` with
`stdStream_sub_ten`, delegates to `evalKernel32Call`, and weakens the resulting frame. -/
public theorem evalK32GetStd {c : StubCtx} {pc : Nat} {fd hw : BitVec 64} {s s10 : MachState}
    (ct : CallThunkOut c pc "GetStdHandle" 72 s s10) (h : K32GetStdReq c fd hw s10) :
    PureRun c.model
        ⟨fun r => r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp,
          InSpan (c.rsp0.toNat - 80) (c.rsp0.toNat - 32), c.shadowSpan⟩
        2 s (win64Return s10 hw (c.rsp0 - 72) (c.pcAddr (pc + 1)) (c.rsp0 - 80).toNat) ∧
      AtPc c (pc + 1)
        (win64Return s10 hw (c.rsp0 - 72) (c.pcAddr (pc + 1)) (c.rsp0 - 80).toNat) := by
  have hmin := c.minAddr
  have hrsp10 : s10.regs .rsp = some (c.rsp0 - 80) := by simpa using ct.rspEq
  let k : K32ReturnSite := ⟨c, pc, "GetStdHandle", hw, s, s10, s10⟩
  have hstep : c.step s10 = some k.final := by
    rw [ct.stepKernel]
    unfold kernel32Call
    simp only [bind, pure, hrsp10, Option.bind_some]
    rw [show
        (decide ((c.rsp0 - 80).toNat % 16 ≠ 8) || !s10.mem.writable ((c.rsp0 - 80).toNat + 8) 32) =
          false
        from c.k32Guard_false (off := 72) h.regions (.inr rfl)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ct.popEq, Option.bind_some, Option.bind_some, h.rcx, Option.bind_some,
      stdStream_sub_ten h.fdLt, Option.bind_some, h.handleAt, Option.bind_some,
      show BitVec.ofNat 64 hw.toNat = hw by simp,
      show c.rsp0 - 80 + 8 = c.rsp0 - 72 by
        simpa using bv_sub_add c.rsp0 80 8 (by omega) (by omega)]
    rfl
  have hk := evalKernel32Call k ct hstep ⟨h.running, ct.placed, h.regions⟩
  have hsh : MemFrame c.model s10 k.final c.shadowSpan := hk.shadowFrame
  exact
    ⟨⟨hk.run, fun r hr =>
        (hk.otherRegs r hr).trans (ct.pure.regs r fun heq => hr (.inr (.inr heq))),
        (ct.pure.mem.weakenSpan (by omega) (by omega)).trans (hsh.weakenSpan (by omega) (by omega)),
        fun a ha hdef => hk.undefOut a ha (ct.pure.undefPres a (by simp) hdef), ct.pure.world,
        ct.pure.exitStatus⟩,
      hk.atNext⟩

end Millipede.X64
