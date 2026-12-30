module

public import Millipede.Target.X64.Windows
public import Millipede.Target.X64.AsmRuns
public import Millipede.Target.X64.MachLemmas
public import Millipede.Target.X64.LinkFacts
import Millipede.Backend.MachRun

/-!
# Soundness of the x86-64 Windows runtime

`runtimeCall_realises` proves that calling `__mp_read`, `__mp_write`, or `__mp_exit` under
`X64.RuntimeCall.Entered` stops within 30 steps with `rsp` in `[rsp₀ - 128, rsp₀ + 8]`,
performs the Linux system call via kernel32, and preserves memory outside `[rsp₀ - 128, rsp₀)`.
`runtimeCall_holds` derives `X64.RuntimeCall.Statement` from `runtimeCall_realises`.
-/

namespace Millipede.X64

open Millipede.Backend
open MachState (setReg setRegOpt markBytes)
open SelTarget (writable_sub access_of_regions)

/-! ## Public specification of a runtime call -/

/-- Output witness data of a runtime function execution. This is data. -/
public structure RuntimeCall.RealisedOut where
  /-- number of Windows steps executed -/
  steps : Nat
  /-- final machine state reached -/
  final : MachState
  /-- Linux system call outcome -/
  outcome : CallOutcome 64
  /-- external event recorded in the world -/
  event : Event

/-- What a run of a runtime function achieves from an entry satisfying `RuntimeCall.Entered`. It
finishes within 30 steps while keeping `rsp` in `[rsp₀ - 128, rsp₀ + 8]`, performs the Linux
system call given by `SyscallSpec.linux.perform`, leaves memory outside `[rsp₀ - 128, rsp₀)` as
the system call leaves it, and either exits or returns with the result and preserved registers.
This is proof-only evidence. -/
public structure RuntimeCall.Realised (call : RuntimeCall) (steps : Nat) (final : MachState)
    (outcome : CallOutcome 64) (event : Event) : Prop where
  /-- the run finishes within 30 steps -/
  stepsBound : steps ≤ 30
  /-- every intermediate stack pointer stays within `[rsp₀ - 128, rsp₀ + 8]` -/
  spWithin :
    ∀ k mid,
      k ≤ steps →
        windowsRun call.env call.loaded k call.state = some mid →
        ∃ spMid,
          mid.regs .rsp = some spMid ∧
            ((call.state.regs .rsp).getD 0).toNat - 128 ≤ spMid.toNat ∧
            spMid.toNat ≤ ((call.state.regs .rsp).getD 0).toNat + 8
  /-- the system call matches `SyscallSpec.linux.perform` on entry memory and arguments -/
  syscall :
    SyscallSpec.linux.perform call.env.oracle call.state.world call.state.mem
        (BitVec.ofNat 64 call.number ::
          if call.number = 60 then [(call.state.regs .rdi).getD 0]
          else
            [(call.state.regs .rdi).getD 0, (call.state.regs .rsi).getD 0,
              (call.state.regs .rdx).getD 0]) =
      some outcome
  /-- `outcome.world` appends `[event]` to `call.state.world` -/
  outcomeWorld : outcome.world = call.state.world ++ [event]
  /-- `final.world` equals `outcome.world` -/
  finalWorld : final.world = outcome.world
  /-- `event` is a syscall event for `call.number` -/
  eventName : event.call.name = .syscall call.number
  /-- accessible memory regions are preserved -/
  regions : final.mem.regions = call.state.mem.regions
  /-- memory bytes outside `[rsp₀ - 128, rsp₀)` match the system call's output memory -/
  memOutside :
    ∀ addr,
      addr < ((call.state.regs .rsp).getD 0).toNat - 128 ∨
          ((call.state.regs .rsp).getD 0).toNat ≤ addr →
        final.mem.bytes addr = outcome.mem.bytes addr
  /-- definedness outside `[rsp₀ - 128, rsp₀)` is preserved apart from a newly read buffer -/
  undefOutside :
    ∀ addr,
      addr < ((call.state.regs .rsp).getD 0).toNat - 128 ∨
          ((call.state.regs .rsp).getD 0).toNat ≤ addr →
        final.undef addr =
          if
              call.number = 0 ∧
                ((call.state.regs .rsi).getD 0).toNat ≤ addr ∧
                addr <
                  ((call.state.regs .rsi).getD 0).toNat + ((call.state.regs .rdx).getD 0).toNat then
            false
          else call.state.undef addr
  /-- for read and write, every byte is defined at return if every byte was defined at entry -/
  undefAll : call.number ≠ 60 → (∀ a, call.state.undef a = false) → ∀ a, final.undef a = false
  /-- exit terminates; read or write returns with result and callee-saved registers -/
  finish :
    if call.number = 60 then final.exitStatus.isSome = true
    else
      final.exitStatus = none ∧
        call.state.loadAt 8 (((call.state.regs .rsp).getD 0).toNat) = some (some final.rip) ∧
        final.regs .rsp = (call.state.regs .rsp).map (· + 8) ∧
        (event.answer.result < 2 ^ 32 →
          final.regs .rax = some (BitVec.ofNat 64 event.answer.result)) ∧
        ∀ reg ∈ Reg.rbp :: calleeSaved, final.regs reg = call.state.regs reg

/-! ## Address arithmetic, stack context, and `MachRun` bridge -/

/-- The stack pointer stays inside `[r - 128, r + 8]`. -/
private abbrev SpWin (r : BitVec 64) (s : MachState) : Prop :=
  target.SpIn (r.toNat - 128) (r.toNat + 8) s

/-- Subtracting `k ≤ r.toNat` from a 64-bit word does not underflow. -/
private theorem sub_toNat (r : BitVec 64) (k : Nat) (hk : k ≤ r.toNat) :
    (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
  have hlt := r.isLt
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

/-- Two successive non-underflowing subtractions combine into one subtraction. -/
private theorem bv_sub_sub (r : BitVec 64) (j k : Nat) (hj : j ≤ r.toNat) (hk : k ≤ r.toNat - j) :
    r - BitVec.ofNat 64 j - BitVec.ofNat 64 k = r - BitVec.ofNat 64 (j + k) := by
  apply BitVec.eq_of_toNat_eq
  rw [sub_toNat _ k
      (by
        rw [sub_toNat r j hj]
        omega),
    sub_toNat r j hj, sub_toNat r (j + k) (by omega)]
  omega

/-- Adding `k ≤ j` after subtracting `j` yields subtraction by `j - k`. -/
private theorem bv_sub_add (r : BitVec 64) (j k : Nat) (hk : k ≤ j) (hj : j ≤ r.toNat) :
    r - BitVec.ofNat 64 j + BitVec.ofNat 64 k = r - BitVec.ofNat 64 (j - k) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := r.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j - k < 2 ^ 64)]
  omega

/-- Reading 4 bytes back immediately after a 4-byte `stored` yields the low 32 bits of `v`. -/
private theorem loadAt_stored_same4 (s : MachState) {a : Nat} (v : BitVec 64)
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

/-- Machine state returned by a Win64 kernel32 call with return value `rx`, restored `rs`, return
address `rp`, and clobbered shadow space `[sh + 8, sh + 40)`. -/
private def callS (s : MachState) (rx rs rp : BitVec 64) (sh : Nat) : MachState :=
  { ((s.forgetRegs win64Volatile).setReg .rax rx).setReg .rsp rs with
    rip := rp, flags := Flags.undefined, undef := (s.markBytes (sh + 8) 32 true).undef }

/-- Placed code survives any transition satisfying `MemKept`. -/
private theorem codePlaced_of_kept {env : MachEnv} {m m' : Memory} {pl : Placement}
    {bs : List UInt8} (hpl : CodePlaced env m pl bs) (hk : MemKept m m') :
    CodePlaced env m' pl bs :=
  ⟨(List.map_congr_left fun _ h => hk.bytes _ (hpl.readOnly _ (by simpa using h))).trans
      hpl.bytesAt,
    hpl.fetchable, fun i hi => by
    rw [(access_of_regions hk.regions _ _).2]
    exact hpl.readOnly i hi, hpl.noWrap⟩

/-- `systemCall` preserves read-only memory and regions. -/
private theorem memKept_of_sys {env : MachEnv} {s t : MachState} {n : Nat} {a : List (BitVec 64)}
    (h : systemCall env s n a = some t) : MemKept s.mem t.mem := by
  simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨_, he, h⟩ := h
  split at h <;> cases h
  exact MemKept.of_linuxSyscall (inp := ⟨env.syscalls, env.oracle, s.world, s.mem, _⟩) he

/-- Every encoded x86-64 instruction occupies at least one byte. -/
private theorem enc_pos {i : MachInstr} {e : List UInt8} (h : encode i = some e) :
    0 < e.length := by
  have hd := decode_encode i e [] h
  cases e with
  | nil => simp [decode, decodeParsed, readPrefixes, decodeOpcode] at hd
  | cons _ _ => exact Nat.zero_lt_succ _

/-- `windowsRun` agrees with `runSteps (windowsStep env ld)` for every step count. -/
private theorem windowsRun_eq_runSteps (env : MachEnv) (ld : Loader.Loaded) (steps : Nat)
    (state : MachState) :
    windowsRun env ld steps state = runSteps (windowsStep env ld) steps state := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
    simp only [windowsRun, runSteps, bind]
    cases windowsStep env ld state <;> simp [ih]

/-- Fixed execution context for stepping a placed Windows runtime stub. This is a mix: the
runtime call, C entries, assembled code, and entry stack pointer are data, and the remaining
fields are proofs. -/
private structure StubCtx where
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
private abbrev StubCtx.env (c : StubCtx) : MachEnv :=
  withC c.call.env c.cEntries

/-- Loaded PE executable image for `c`. -/
private abbrev StubCtx.loaded (c : StubCtx) : Loader.Loaded :=
  c.call.loaded

/-- Placement of the runtime stub for `c`. -/
private abbrev StubCtx.placement (c : StubCtx) : Placement :=
  c.call.placement

/-- Entry machine state for `c`. -/
private abbrev StubCtx.base (c : StubCtx) : MachState :=
  c.call.state

/-- Single-step execution under `c.env` and `c.loaded`. -/
private abbrev StubCtx.step (c : StubCtx) :=
  windowsStep c.env c.loaded

/-- Byte address of instruction `pc` in `c`. -/
private abbrev StubCtx.pcAddr (c : StubCtx) (pc : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (c.placement.codeBase + c.asm.offsets.getD pc 0)

/-- The `PatchedCode` view of `c`. -/
private abbrev StubCtx.code (c : StubCtx) : PatchedCode :=
  ⟨c.placement, c.instrs, c.asm, c.bytes⟩

/-- Validity of `c.code`. -/
private theorem StubCtx.valid (c : StubCtx) : c.code.Valid :=
  ⟨c.layout, c.patched⟩

/-- Stack window predicate for `c`. -/
private abbrev StubCtx.spWin (c : StubCtx) (s : MachState) : Prop :=
  SpWin c.rsp0 s

/-- The 128-byte runtime stack frame below `c.rsp0`. -/
private abbrev StubCtx.frameSpan (c : StubCtx) : Nat → Prop :=
  InSpan (c.rsp0.toNat - 128) c.rsp0.toNat

/-- The 32-byte Win64 shadow space `[rsp0 - 72, rsp0 - 40)`. -/
private abbrev StubCtx.shadowSpan (c : StubCtx) : Nat → Prop :=
  InSpan (c.rsp0.toNat - 72) (c.rsp0.toNat - 40)

/-- `MachModel` view of `c` for `Backend.MachRun`. -/
private abbrev StubCtx.model (c : StubCtx) : MachModel where
  Reg := Reg
  Val := BitVec 64
  State := MachState
  step := c.step
  safe := c.spWin
  regs := (·.regs)
  mem := (·.mem)
  undef := (·.undef)
  world := (·.world)
  exitStatus := (·.exitStatus)

/-- Any non-label instruction at `pc` starts strictly before `c.bytes.length`. -/
private theorem StubCtx.offset_lt (c : StubCtx) {pc : Nat} {instr : Instr}
    (hget : c.instrs[pc]? = some instr) (hnl : ∀ l, instr ≠ .label l) :
    c.asm.offsets.getD pc 0 < c.bytes.length := by
  have hok := c.layout.instrOk pc instr hget
  unfold AsmOut.instrOk at hok
  split at hok
  · exact absurd rfl (hnl _)
  (split at hok <;> try cases hok)
  (split at hok <;> try cases hok)
  rename_i enc henc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hpos := enc_pos henc
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hle := c.layout.le_length (pc + 1) (by omega)
  have hlen :=
    (patched_keeps c.valid c.asm.bytes.length fun _ hr => .inr (c.layout.reloc_fit _ hr)).1
  change c.bytes.length = c.asm.bytes.length at hlen
  omega

/-- Any sub-slice of `[rsp0 - 128, rsp0 + 8)` is writable in any state sharing entry regions. -/
private theorem StubCtx.writable_of (c : StubCtx) {s : MachState}
    (hreg : s.mem.regions = c.base.mem.regions) {a k : Nat} (hlo : c.rsp0.toNat - 128 ≤ a)
    (hhi : a + k ≤ c.rsp0.toNat + 8) : s.mem.writable a k = true := by
  rw [(access_of_regions hreg a k).2]
  have hmin := c.minAddr
  exact writable_sub c.stackWritable hlo (by omega)

/-- `rsp = some (c.rsp0 - k)` with `k ≤ 128` satisfies `c.spWin`. -/
private theorem StubCtx.spIn_sub (c : StubCtx) {s : MachState} {k : Nat} (hk : k ≤ 128)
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
private theorem memFrame_loadAt {c : StubCtx} {src dst : MachState} {modMem : Nat → Prop}
    (hf : MemFrame c.model src dst modMem) {count addr : Nat}
    (hapart : ∀ i, i < count → ¬modMem (addr + i)) :
    dst.loadAt count addr = src.loadAt count addr :=
  MachState.loadAt_congr hf.regions (fun i hi => hf.bytes _ (hapart i hi))
    (fun i hi => hf.undef _ (hapart i hi))

/-- `callS` only modifies undefinedness inside its 32-byte shadow space `[sh + 8, sh + 40)`. -/
private theorem callS_memFrame (c : StubCtx) (s : MachState) (rx rs rp : BitVec 64) (sh : Nat) :
    MemFrame c.model s (callS s rx rs rp sh) (InSpan (sh + 8) (sh + 40)) :=
  ⟨rfl, fun _ _ => rfl, fun _ ha => by
    simp only [callS, markBytes]
    simp [InSpan] at ha
    split <;>
      first
      | omega
      | rfl⟩

/-- `callS` preserves definedness outside its 32-byte shadow space `[sh + 8, sh + 40)`. -/
private theorem callS_undefPres {s : MachState} {rx rs rp : BitVec 64} {sh addr : Nat}
    (hapart : ¬InSpan (sh + 8) (sh + 40) addr) (hdef : s.undef addr = false) :
    (callS s rx rs rp sh).undef addr = false := by
  simp only [callS, markBytes]
  simp only [InSpan] at hapart
  split <;>
    first
    | omega
    | exact hdef

/-- `callS` preserves every register outside `win64Volatile ∪ {rax, rsp}`. -/
private theorem callS_regs_frame {s : MachState} {rx rs rp : BitVec 64} {sh : Nat} {r : Reg}
    (h : ¬(r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp)) : (callS s rx rs rp sh).regs r = s.regs r := by
  simp only [not_or] at h
  simp [callS, setReg, MachState.forgetRegs, h.1, h.2.1, h.2.2]

/-! ## Hoare instruction rules on `MachRun` -/

/-- Evidence that `state` is a live state at instruction `pc` of `c` with placed code, entry
memory regions, and `rsp` inside `c.spWin`. This is proof-only evidence. -/
private structure AtPc (c : StubCtx) (pc : Nat) (state : MachState) : Prop where
  /-- the process has not exited -/
  running : state.exitStatus = none
  /-- the stub bytes remain placed in `state.mem` -/
  placed : CodePlaced c.env state.mem c.placement c.bytes
  /-- `rip` points to instruction `pc` -/
  rip : state.rip = c.pcAddr pc
  /-- `rsp` lies inside `[c.rsp0 - 128, c.rsp0 + 8]` -/
  spOk : c.spWin state
  /-- accessible memory regions match entry -/
  regions : state.mem.regions = c.base.mem.regions

/-- Hoare triple for a placed stub segment moving control from `pc` to `pc'` in `steps` steps
under footprint `fp`. -/
private abbrev StubHoare (c : StubCtx) (fp : Footprint Reg) (pc pc' steps : Nat)
    (P Q : MachState → Prop) : Prop :=
  Hoare c.model fp steps (fun s => AtPc c pc s ∧ P s) (fun s => AtPc c pc' s ∧ Q s)

/-- Widens a `StubHoare` triple to `fp₂` and frames a preserved predicate `F` across it. -/
private theorem StubHoare.lift {c : StubCtx} {fp₁ fp₂ : Footprint Reg} {pc pc' n : Nat}
    {P Q F : MachState → Prop} (h : StubHoare c fp₁ pc pc' n P Q)
    (hlift : fp₁.Sub fp₂ ∧ ∀ s t, PureRun c.model fp₁ n s t → F s → F t) :
    StubHoare c fp₂ pc pc' n (fun s => P s ∧ F s) (fun s => Q s ∧ F s) :=
  (((h.frame hlift.2).widen hlift.1).pre fun _ ⟨a, p, f⟩ => ⟨⟨a, p⟩, f⟩).post fun _ ⟨⟨a, q⟩, f⟩ =>
    ⟨a, q, f⟩

/-- On a non-label stub instruction at `pc`, `c.step` agrees with `step c.env`. -/
private theorem winStep_of_atPc {c : StubCtx} {pc : Nat} {s t : MachState} {i : Instr}
    (atS : AtPc c pc s)
    (hstep : c.instrs[pc]? = some i ∧ (∀ l, i ≠ .label l) ∧ step c.env s = some t) :
    c.step s = some t := by
  simp [StubCtx.step, windowsStep, atS.running, atS.rip,
    c.noImport _ (c.offset_lt hstep.1 hstep.2.1), hstep.2.2]

/-- Preconditions for stepping one plain instruction at `pc` to `next`. This is proof-only
evidence. -/
private structure PlainStepOk (c : StubCtx) (pc : Nat) (s next : MachState) (i : Instr) : Prop where
  /-- instruction `i` sits at index `pc` -/
  instrAt : c.instrs[pc]? = some i
  /-- `i` is a plain non-control instruction -/
  isPlain : ctlOf i = .plain
  /-- `execPlain` produces `next` -/
  execEq : execPlain s (c.pcAddr (pc + 1)) i = some next
  /-- `next.rip` advances to instruction `pc + 1` -/
  ripNext : next.rip = c.pcAddr (pc + 1)
  /-- `next` keeps `rsp` inside `c.spWin` -/
  spNext : c.spWin next

/-- Executes one plain instruction from `AtPc c pc s`, producing a 1-step `BoundedRun` and
`AtPc c (pc + 1) next`. -/
private theorem step_plain {c : StubCtx} {pc : Nat} {s next : MachState} {i : Instr}
    (atS : AtPc c pc s) (hplain : PlainStepOk c pc s next i) :
    BoundedRun c.model 1 s next ∧ AtPc c (pc + 1) next := by
  have hctl := hplain.isPlain
  have hnl : ∀ l, i ≠ .label l := by cases i <;> simp_all [ctlOf]
  have hstep :=
    step_at { env := c.env, state := s, code := c.code, pc, instr := i, expected := .plain i }
      { valid := c.valid, placed := atS.placed, running := atS.running, rip := atS.rip
        instrAt := hplain.instrAt, notLabel := hnl
        noReloc := by cases i <;> simp_all [ctlOf, relocAt]
        expectedAt := by cases i <;> simp_all [ctlOf, expectedAt] }
  dsimp only at hstep
  have hex1 : exec c.env s (c.pcAddr (pc + 1)) (.plain i) = execPlain s (c.pcAddr (pc + 1)) i := by
    cases i <;>
      first
      | rfl
      | ( exfalso
          cases hctl)
  rw [hex1, hplain.execEq] at hstep
  have hk := MemKept.of_execPlain hplain.execEq
  exact
    ⟨BoundedRun.single atS.spOk (winStep_of_atPc atS ⟨hplain.instrAt, hnl, hstep⟩) hplain.spNext,
      ⟨hk.2.1.trans atS.running, codePlaced_of_kept atS.placed hk.1, hplain.ripNext, hplain.spNext,
        hk.1.regions.trans atS.regions⟩⟩

/-- Generic 1-step `StubHoare` rule for any plain instruction that writes only register `dst ≠ .rsp`
and flags. -/
private theorem hoare_reg {c : StubCtx} {pc : Nat} {dst : Reg} {val : BitVec 64}
    {P : MachState → Prop}
    (hspec :
      dst ≠ .rsp ∧
        ∀ s,
          P s →
            ∃ i fl,
              c.instrs[pc]? = some i ∧
                ctlOf i = .plain ∧
                execPlain s (c.pcAddr (pc + 1)) i =
                  some
                    { s.setReg dst val with
                      rip := c.pcAddr (pc + 1), flags := fl }) :
    StubHoare c (Footprint.reg dst) pc (pc + 1) 1 P (fun s => s.regs dst = some val) := by
  intro s ⟨atS, hp⟩
  obtain ⟨i, fl, hstep⟩ := hspec.2 s hp
  obtain ⟨r, hr, hbounds⟩ := atS.spOk
  let next : MachState :=
    { s.setReg dst val with
      rip := c.pcAddr (pc + 1), flags := fl }
  have hsp : c.spWin next :=
    ⟨r, by
      change (s.setReg dst val).regs .rsp = some r
      simp [setReg, hspec.1.symm]
      exact hr, hbounds.1, hbounds.2⟩
  obtain ⟨hrun, atN⟩ := step_plain atS ⟨hstep.1, hstep.2.1, hstep.2.2, rfl, hsp⟩
  exact
    ⟨next,
      ⟨hrun, fun reg hnot => by
        simp only [Footprint.reg] at hnot
        simp [next, setReg, hnot], ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ h => h, rfl, rfl⟩,
      atN, by simp [next, setReg]⟩

/-- 1-step `StubHoare` rule for `mov dst, src`. -/
private theorem hoare_movRR {c : StubCtx} {pc : Nat} {dst src : Reg} {val : BitVec 64}
    (hi : c.instrs[pc]? = some (.movRR dst src)) (hne : dst ≠ .rsp) :
    StubHoare c (Footprint.reg dst) pc (pc + 1) 1 (fun s => s.regs src = some val)
      (fun s => s.regs dst = some val) :=
  hoare_reg
    ⟨hne, fun s hs =>
      ⟨.movRR dst src, s.flags, hi, rfl, by
        simp only [execPlain, bind, hs]
        rfl⟩⟩

/-- 1-step `StubHoare` rule for `mov dst, imm`. -/
private theorem hoare_movRI {c : StubCtx} {pc : Nat} {dst : Reg} {imm : Nat}
    (hi : c.instrs[pc]? = some (.movRI dst imm)) (hne : dst ≠ .rsp) :
    StubHoare c (Footprint.reg dst) pc (pc + 1) 1 (fun _ => True)
      (fun s => s.regs dst = some (BitVec.ofNat 64 imm)) :=
  hoare_reg ⟨hne, fun s _ => ⟨.movRI dst imm, s.flags, hi, rfl, rfl⟩⟩

/-- 1-step `StubHoare` rule for `sub dst, src`. -/
private theorem hoare_subRR {c : StubCtx} {pc : Nat} {dst src : Reg} {lhs rhs : BitVec 64}
    (hi : c.instrs[pc]? = some (.aluRR .sub dst src)) (hne : dst ≠ .rsp) :
    StubHoare c (Footprint.reg dst) pc (pc + 1) 1
      (fun s => s.regs dst = some lhs ∧ s.regs src = some rhs)
      (fun s => s.regs dst = some (lhs - rhs)) :=
  hoare_reg
    ⟨hne, fun s ⟨hd, hs⟩ =>
      ⟨.aluRR .sub dst src, (AluOp.sub.eval lhs rhs).flags, hi, rfl, by
        have hev : (AluOp.sub.eval lhs rhs).value = some (lhs - rhs) := rfl
        simp only [execPlain, bind, hd, hs, Option.bind_some, hev]
        rfl⟩⟩

/-- 1-step `StubHoare` rule for `lea dst, [rsp + disp]`. -/
private theorem hoare_leaRsp {c : StubCtx} {pc k disp : Nat} {dst : Reg}
    (hi : c.instrs[pc]? = some (.lea dst { base := .rsp, disp := (disp : Int) }))
    (hcond : k ≤ 128 ∧ disp ≤ k ∧ dst ≠ .rsp) :
    StubHoare c (Footprint.reg dst) pc (pc + 1) 1
      (fun s => s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 k))
      (fun s => s.regs dst = some (BitVec.ofNat 64 (c.rsp0.toNat - (k - disp)))) :=
  hoare_reg
    ⟨hcond.2.2, fun s hs =>
      ⟨.lea dst { base := .rsp, disp := (disp : Int) }, s.flags, hi, rfl, by
        have ha := c.addr_rsp_sub hs hcond.1 hcond.2.1
        simp only [execPlain, bind, ha]
        rfl⟩⟩

/-- 1-step `StubHoare` rule for `load32 dst, [rsp + disp]`. -/
private theorem hoare_load32Rsp {c : StubCtx} {pc k disp : Nat} {dst : Reg} {val : BitVec 64}
    (hi : c.instrs[pc]? = some (.load32 dst { base := .rsp, disp := (disp : Int) }))
    (hcond : k ≤ 128 ∧ disp ≤ k ∧ dst ≠ .rsp) :
    StubHoare c (Footprint.reg dst) pc (pc + 1) 1
      (fun s =>
        s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 k) ∧
          s.loadAt 4 (c.rsp0.toNat - (k - disp)) = some (some val))
      (fun s => s.regs dst = some val) :=
  hoare_reg
    ⟨hcond.2.2, fun s ⟨hrsp, hload⟩ =>
      ⟨.load32 dst { base := .rsp, disp := (disp : Int) }, s.flags, hi, rfl, by
        have ha := c.addr_rsp_sub hrsp hcond.1 hcond.2.1
        simp only [execPlain, MachState.load, bind, ha, Option.bind_some, hload]
        rfl⟩⟩

/-- 1-step `StubHoare` rule for `aluRI op .rsp imm`. -/
private theorem hoare_adjRsp {c : StubCtx} {pc curOff nextOff : Nat} {op : AluOp} {imm : Int}
    (hspec :
      c.instrs[pc]? = some (.aluRI op .rsp imm) ∧
        (op.eval (c.rsp0 - BitVec.ofNat 64 curOff) (BitVec.ofInt 64 imm)).value =
          some (c.rsp0 - BitVec.ofNat 64 nextOff) ∧
        nextOff ≤ 128) :
    StubHoare c (Footprint.reg .rsp) pc (pc + 1) 1
      (fun s => s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 curOff))
      (fun s => s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 nextOff)) := by
  intro s ⟨atS, hrsp⟩
  let next : MachState :=
    { s.setReg .rsp (c.rsp0 -
          BitVec.ofNat 64 nextOff) with
      rip := c.pcAddr (pc + 1)
      flags := (op.eval (c.rsp0 - BitVec.ofNat 64 curOff) (BitVec.ofInt 64 imm)).flags }
  have hex : execPlain s (c.pcAddr (pc + 1)) (.aluRI op .rsp imm) = some next := by
    simp only [execPlain, bind, hrsp, Option.bind_some, hspec.2.1]
    rfl
  have hsp : c.spWin next := c.spIn_sub (k := nextOff) hspec.2.2 (by simp [next, setReg])
  obtain ⟨hrun, atN⟩ := step_plain atS ⟨hspec.1, rfl, hex, rfl, hsp⟩
  exact
    ⟨next,
      ⟨hrun, fun reg hnot => by
        simp only [Footprint.reg] at hnot
        simp [next, setReg, hnot], ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ h => h, rfl, rfl⟩,
      atN, by simp [next, setReg]⟩

/-- 1-step `StubHoare` rule for `store64 [rsp + disp], src`. -/
private theorem hoare_store64Rsp {c : StubCtx} {pc k disp : Nat} {src : Reg} {val : BitVec 64}
    (hi : c.instrs[pc]? = some (.store64 { base := .rsp, disp := (disp : Int) } src))
    (hbounds : k ≤ 128 ∧ disp ≤ k) :
    let addr := c.rsp0.toNat - (k - disp)
    StubHoare c (Footprint.mem (InSpan addr (addr + 8))) pc (pc + 1) 1
      (fun s => s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 k) ∧ s.regs src = some val)
      (fun s =>
        s.loadAt 8 addr = some (some val) ∧ ∀ x, InSpan addr (addr + 8) x → s.undef x = false) := by
  intro addr s ⟨atS, hrsp, hsrc⟩
  have hmin := c.minAddr
  have hw : s.mem.writable addr 8 = true := c.writable_of atS.regions (by omega) (by omega)
  let next : MachState := { s.stored 8 addr val with rip := c.pcAddr (pc + 1) }
  have hex :
    execPlain s (c.pcAddr (pc + 1)) (.store64 { base := .rsp, disp := (disp : Int) } src) =
      some next := by
    simp [execPlain, MachState.store, c.addr_rsp_sub hrsp hbounds.1 hbounds.2, hsrc,
      MachState.storeAt_some _ hw, addr, next]
  obtain ⟨r, hr, hspB⟩ := atS.spOk
  have hsp : c.spWin next := ⟨r, hr, hspB.1, hspB.2⟩
  obtain ⟨hrun, atN⟩ := step_plain atS ⟨hi, rfl, hex, rfl, hsp⟩
  exact
    ⟨next,
      ⟨hrun, fun _ _ => rfl,
        MemFrame.of_writeNat (m := c.model) rfl (fun a => MachState.stored_undef s 8 addr val a),
        fun a _ ha => by
        simp only [next, MachState.stored_undef]
        split <;>
          first
          | rfl
          | exact ha,
        rfl, rfl⟩,
      atN, MachState.loadAt_stored_same8 s val hw, fun x hx => by
      simp only [next, MachState.stored_undef]
      simp only [InSpan] at hx
      simp [hx]⟩

/-- 1-step `StubHoare` rule for `push src` at stack offset `off`. -/
private theorem hoare_push {c : StubCtx} {pc off : Nat} {src : Reg} {val : BitVec 64}
    (hi : c.instrs[pc]? = some (.push src)) (hoff : off + 8 ≤ 128) :
    let addr := c.rsp0.toNat - (off + 8)
    StubHoare c ⟨(· = .rsp), InSpan addr (addr + 8), fun _ => False⟩ pc (pc + 1) 1
      (fun s => s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 off) ∧ s.regs src = some val)
      (fun s =>
        s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 (off + 8)) ∧
          s.loadAt 8 addr = some (some val)) := by
  intro addr s ⟨atS, hrsp, hsrc⟩
  have hmin := c.minAddr
  have hsub : c.rsp0 - BitVec.ofNat 64 off - 8 = c.rsp0 - BitVec.ofNat 64 (off + 8) :=
    bv_sub_sub c.rsp0 off 8 (by omega) (by omega)
  have hnat : (c.rsp0 - BitVec.ofNat 64 off - 8).toNat = addr := by
    rw [hsub]
    exact sub_toNat c.rsp0 (off + 8) (by omega)
  have hwAddr : s.mem.writable addr 8 = true := c.writable_of atS.regions (by omega) (by omega)
  have hw : s.mem.writable (c.rsp0 - BitVec.ofNat 64 off - 8).toNat 8 = true := by
    rw [hnat]
    exact hwAddr
  let next : MachState :=
    { (s.setReg .rsp (c.rsp0 - BitVec.ofNat 64 (off + 8))).stored 8 addr val with
      rip := c.pcAddr (pc + 1) }
  have hex : execPlain s (c.pcAddr (pc + 1)) (.push src) = some next := by
    dsimp only [execPlain]
    rw [hsrc, show s.pushOpt (some val) = s.push val from rfl, push_eq val hrsp hw, hnat, hsub]
    rfl
  have hsp : c.spWin next := c.spIn_sub (k := off + 8) hoff (by simp [next, setReg])
  obtain ⟨hrun, atN⟩ := step_plain atS ⟨hi, rfl, hex, rfl, hsp⟩
  exact
    ⟨next,
      ⟨hrun, fun r hr => by
        dsimp only at hr
        simp [next, setReg, hr],
        MemFrame.of_writeNat (m := c.model) rfl (fun a => MachState.stored_undef _ 8 addr val a),
        fun a _ ha => by
        simp only [next, MachState.stored_undef]
        split <;>
          first
          | rfl
          | exact ha,
        rfl, rfl⟩,
      atN, by simp [next, setReg], MachState.loadAt_stored_same8 _ val hwAddr⟩

/-- 1-step `StubHoare` rule for `pop dst` at stack offset `k`. -/
private theorem hoare_pop {c : StubCtx} {pc k : Nat} {dst : Reg} {val : BitVec 64}
    (hi : c.instrs[pc]? = some (.pop dst)) (hcond : 8 ≤ k ∧ k ≤ 128 ∧ dst ≠ .rsp) :
    StubHoare c ⟨fun r => r = .rsp ∨ r = dst, fun _ => False, fun _ => False⟩ pc (pc + 1) 1
      (fun s =>
        s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 k) ∧
          s.loadAt 8 (c.rsp0.toNat - k) = some (some val))
      (fun s => s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 (k - 8)) ∧ s.regs dst = some val) := by
  intro s ⟨atS, hrsp, hload⟩
  have hmin := c.minAddr
  have hkLo := hcond.1
  have hkHi := hcond.2.1
  have hne := hcond.2.2
  have ha : c.rsp0 - BitVec.ofNat 64 k + 8 = c.rsp0 - BitVec.ofNat 64 (k - 8) :=
    bv_sub_add c.rsp0 k 8 hkLo (by omega)
  let next : MachState :=
    { (s.setReg .rsp (c.rsp0 - BitVec.ofNat 64 (k - 8))).setReg dst val with
      rip := c.pcAddr (pc + 1) }
  have hex : execPlain s (c.pcAddr (pc + 1)) (.pop dst) = some next := by
    simp only [execPlain, MachState.pop, bind, hrsp, Option.bind_some,
      sub_toNat c.rsp0 k (by omega), hload, ha, Option.pure_def, setRegOpt]
    rfl
  have hsp : c.spWin next := c.spIn_sub (k := k - 8) (by omega) (by simp [next, setReg, hne.symm])
  obtain ⟨hrun, atN⟩ := step_plain atS ⟨hi, rfl, hex, rfl, hsp⟩
  exact
    ⟨next,
      ⟨hrun, fun r hr => by
        simp only [not_or] at hr
        simp [next, setReg, hr.1, hr.2], ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ h => h, rfl,
        rfl⟩,
      atN, by simp [next, setReg, hne.symm], by simp [next, setReg]⟩

/-- Steps a final `ret` instruction when `rsp = c.rsp0` and `[c.rsp0]` holds `retAddr`. -/
private theorem step_ret {c : StubCtx} {pc : Nat} {s : MachState} {retAddr : BitVec 64}
    (atS : AtPc c pc s)
    (hret :
      c.instrs[pc]? = some .ret ∧
        s.regs .rsp = some c.rsp0 ∧
        s.loadAt 8 c.rsp0.toNat = some (some retAddr) ∧ c.rsp0.toNat + 8 < 2 ^ 64) :
    BoundedRun c.model 1 s { s.setReg .rsp (c.rsp0 + 8) with rip := retAddr } := by
  have hstep :=
    step_at { env := c.env, state := s, code := c.code, pc, instr := .ret, expected := .plain .ret }
      { valid := c.valid, placed := atS.placed, running := atS.running, rip := atS.rip
        instrAt := hret.1, notLabel := by simp, noReloc := rfl, expectedAt := rfl }
  simp only [exec, execPlain, MachState.pop, bind, hret.2.1, Option.bind_some, hret.2.2.1,
    Option.pure_def] at hstep
  have hadd : (c.rsp0 + 8).toNat = c.rsp0.toNat + 8 := by
    rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hret.2.2.2]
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
  exact BoundedRun.single atS.spOk (winStep_of_atPc atS ⟨hret.1, by simp, hstep⟩) hsp

/-- Outcome of stepping `call sym` to its kernel32 thunk entry state. This is proof-only
evidence. -/
private structure CallThunkOut (c : StubCtx) (pc : Nat) (sym : String) (off : Nat)
    (src entry : MachState) : Prop where
  /-- one-step pure run pushing the return address into `[rsp0 - (off + 8), rsp0 - off)` -/
  pure :
    PureRun c.model
      ⟨(· = .rsp), InSpan (c.rsp0.toNat - (off + 8)) (c.rsp0.toNat - off), fun _ => False⟩ 1 src
      entry
  /-- the next Windows step invokes `kernel32Call` for `sym` -/
  stepKernel : c.step entry = kernel32Call c.env c.loaded.stdHandles sym entry
  /-- the stub bytes remain placed in `entry.mem` -/
  placed : CodePlaced c.env entry.mem c.placement c.bytes
  /-- `rsp` drops by 8 to `c.rsp0 - (off + 8)` -/
  rspEq : entry.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 (off + 8))
  /-- `entry.pop` pops return address `pc + 1` and restores `c.rsp0 - off` -/
  popEq :
    entry.pop = some ⟨some (c.pcAddr (pc + 1)), entry.setReg .rsp (c.rsp0 - BitVec.ofNat 64 off)⟩

/-- Steps `call sym` at `pc` into the kernel32 thunk entry state. -/
private theorem step_callThunk {c : StubCtx} {pc off : Nat} {sym : String} {s : MachState}
    (atS : AtPc c pc s)
    (hcall :
      c.instrs[pc]? = some (.call sym) ∧
        s.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 off) ∧ off + 8 ≤ 128) :
    ∃ entry, CallThunkOut c pc sym off s entry := by
  have hmin := c.minAddr
  have hoff := hcall.2.2
  let r := c.rsp0 - BitVec.ofNat 64 off - 8
  have hsub : r = c.rsp0 - BitVec.ofNat 64 (off + 8) :=
    bv_sub_sub c.rsp0 off 8 (by omega) (by omega)
  have hnat : r.toNat = c.rsp0.toNat - (off + 8) := by
    rw [hsub]
    exact sub_toNat c.rsp0 (off + 8) (by omega)
  have hw : s.mem.writable r.toNat 8 = true := by
    rw [hnat]
    exact c.writable_of atS.regions (by omega) (by omega)
  obtain ⟨addr, haddr⟩ := Sel.call_symbol c.code ⟨c.assembled, c.patched⟩ hcall.1
  have hstep :=
    call_step { env := c.env, code := c.code, state := s, index := pc, sym, addr }
      { assembled := c.assembled, patched := c.patched, placed := atS.placed, instrAt := hcall.1
        symAddr := haddr, running := atS.running, rip := atS.rip }
  simp only [exec, atS.rip, callRel_target, c.noC sym addr haddr,
    push_eq (c.pcAddr (pc + 1)) hcall.2.1 hw, Option.pure_def, bind, Option.bind_some] at hstep
  let entry := calleeEntry s (c.rsp0 - BitVec.ofNat 64 off) (c.pcAddr (pc + 1)) addr
  have hrspE : entry.regs .rsp = some r := by simp [entry, calleeEntry, setReg, r]
  have hrspEq : entry.regs .rsp = some (c.rsp0 - BitVec.ofNat 64 (off + 8)) :=
    hrspE.trans (congrArg some hsub)
  have hmemF : MemFrame c.model s entry (InSpan (c.rsp0.toNat - (off + 8)) (c.rsp0.toNat - off)) :=
    (MemFrame.of_writeNat (m := c.model) (src := s) (dst := entry) (addr := r.toNat) (count := 8)
          (val := (c.pcAddr (pc + 1)).toNat) rfl
          (fun a =>
            MachState.stored_undef (s.setReg .rsp r) 8 r.toNat (c.pcAddr (pc + 1)) a)).weakenSpan
      (by omega) (by omega)
  have hlE : entry.loadAt 8 r.toNat = some (some (c.pcAddr (pc + 1))) :=
    MachState.loadAt_stored_same8 _ (c.pcAddr (pc + 1)) hw
  refine
    ⟨entry,
      ⟨BoundedRun.single atS.spOk (winStep_of_atPc atS ⟨hcall.1, by simp, hstep⟩)
          (c.spIn_sub (k := off + 8) hoff hrspEq),
        fun reg hr => by
        dsimp only at hr
        simp [entry, calleeEntry, setReg, hr], hmemF, fun a _ ha => by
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

/-! ## Kernel32 thunks and Linux system calls -/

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

/-- Looking up `xs[i]` in a duplicate-free list returns `some i`. -/
private theorem list_idxOf?_getElem :
    ∀ (xs : List Nat) (i : Nat), xs.Nodup → (hi : i < xs.length) → xs.idxOf? xs[i] = some i
  | [], _, _, hi => by cases hi
  | _ :: _, 0, _, _ => by simp [List.idxOf?, List.findIdx?_cons]
  | x :: xs, i + 1, hnd, hi => by
    obtain ⟨hne, hnd'⟩ := List.nodup_cons.mp hnd
    have hi' : i < xs.length := by simpa using hi
    have hne' : x ≠ xs[i] := fun h => by
      rw [h] at hne
      exact hne (List.getElem_mem hi')
    have ih : List.findIdx? (· == xs[i]) xs = some i := list_idxOf?_getElem xs i hnd' hi'
    simp [List.idxOf?, List.findIdx?_cons, beq_false_of_ne hne', ih]

/-- Classifies a Windows service-call lookup into `read`, `write`, or `exit`. -/
private theorem runtimeFns_spec {n : Nat} {sym : String} {instrs : List Instr}
    (hsvc : (Os.windows.serviceCalls.getD []).lookup n = some sym)
    (hfn : runtimeFns.lookup sym = some instrs) :
    (n = 0 ∧ sym = "__mp_read" ∧ instrs = transferInstrs "ReadFile") ∨
      (n = 1 ∧ sym = "__mp_write" ∧ instrs = transferInstrs "WriteFile") ∨
      (n = 60 ∧ sym = "__mp_exit" ∧ instrs = exitInstrs) := by
  simp only [Os.windows, Option.getD_some, List.lookup] at hsvc
  repeat'
    ( split at hsvc
      · cases hsvc
        simp [runtimeFns] at hfn
        cases hfn
        simp_all)
  cases hsvc

/-- Thunk entry preconditions for evaluating `kernel32Call` on `"GetStdHandle"`. This is
proof-only evidence. -/
private structure K32GetStdReady (hs : List Nat) (s s1 : MachState)
    (rsp nextRsp ret arg h : BitVec 64) (idx : Nat) : Prop where
  /-- `rsp` holds `rsp` at thunk entry -/
  rspEq : s.regs .rsp = some rsp
  /-- `rsp` is 8 bytes above a 16-byte boundary -/
  aligned : rsp.toNat % 16 = 8
  /-- 32-byte Win64 shadow space above the return address is writable -/
  shadowWritable : s.mem.writable (rsp.toNat + 8) 32 = true
  /-- popping the return address produces `ret` and `s1` -/
  popEq : s.pop = some ⟨some ret, s1⟩
  /-- `rcx` holds the standard-stream selector `arg` -/
  rcxEq : s.regs .rcx = some arg
  /-- `stdStream` maps `arg` to descriptor index `idx` -/
  streamEq : stdStream arg = some idx
  /-- `hs[idx]?` yields `h.toNat` -/
  handleEq : hs[idx]? = some h.toNat
  /-- popping advances `rsp` to `nextRsp` -/
  nextRspEq : rsp + 8 = nextRsp

/-- Evaluates `kernel32Call` on `"GetStdHandle"` from a ready thunk state. -/
private theorem k32_getStd {env : MachEnv} {hs : List Nat} {s s1 : MachState}
    {rsp nextRsp ret arg h : BitVec 64} {idx : Nat}
    (hready : K32GetStdReady hs s s1 rsp nextRsp ret arg h idx) :
    kernel32Call env hs "GetStdHandle" s = some (callS s h nextRsp ret rsp.toNat) := by
  have hguard : (decide (rsp.toNat % 16 ≠ 8) || !s.mem.writable (rsp.toNat + 8) 32) = false := by
    simp [hready.aligned, hready.shadowWritable]
  simp only [kernel32Call, bind, pure, hready.rspEq, hguard, Bool.false_eq_true, ↓reduceIte,
    hready.popEq, Option.bind_some, hready.rcxEq, hready.streamEq, hready.handleEq,
    (by simp : BitVec.ofNat 64 h.toNat = h), hready.nextRspEq, callS]

/-- Thunk entry preconditions for evaluating `kernel32Call` on `"ReadFile"` or `"WriteFile"`. This
is proof-only evidence. -/
private structure K32XferReady (env : MachEnv) (hs : List Nat) (isRead : Bool)
    (s s1 called counted : MachState) (rsp nextRsp ret h buf len ptr fd : BitVec 64) : Prop where
  /-- `rsp` holds `rsp` at thunk entry -/
  rspEq : s.regs .rsp = some rsp
  /-- `rsp` is 8 bytes above a 16-byte boundary -/
  aligned : rsp.toNat % 16 = 8
  /-- 32-byte Win64 shadow space above the return address is writable -/
  shadowWritable : s.mem.writable (rsp.toNat + 8) 32 = true
  /-- popping the return address produces `ret` and `s1` -/
  popEq : s.pop = some ⟨some ret, s1⟩
  /-- `rcx` holds the standard handle word `h` -/
  rcxEq : s.regs .rcx = some h
  /-- `hs.idxOf? h.toNat` recovers stream descriptor `fd.toNat` -/
  idxEq : hs.idxOf? h.toNat = some fd.toNat
  /-- `rdx` holds the buffer address `buf` -/
  rdxEq : s.regs .rdx = some buf
  /-- `r8` holds the transfer length `len` -/
  r8Eq : s.regs .r8 = some len
  /-- `len` fits in 32 bits -/
  lenLt : len.toNat < 2 ^ 32
  /-- `r9` holds the byte-count output pointer `ptr` -/
  r9Eq : s.regs .r9 = some ptr
  /-- fifth stack argument `lpOverlapped` is zero -/
  overlappedZero : s.loadAt 8 (rsp.toNat + 40) = some (some 0)
  /-- `systemCall` produces `called` for `read` when `isRead` is true and `write` otherwise -/
  sysEq : systemCall env s (if isRead then 0 else 1) [fd, buf, len] = some called
  /-- storing the low 32 bits of `called.regs .rax` at `ptr` produces `counted` -/
  storeCountEq : called.storeAt 4 ptr.toNat (called.regs .rax) = some counted
  /-- popping advances `rsp` to `nextRsp` -/
  nextRspEq : rsp + 8 = nextRsp

/-- Evaluates `kernel32Call` on `"ReadFile"` or `"WriteFile"` from a ready thunk state, selected by
`isRead`. -/
private theorem k32_transfer {env : MachEnv} {hs : List Nat} {isRead : Bool}
    {s s1 called counted : MachState} {rsp nextRsp ret h buf len ptr fd : BitVec 64}
    (hready : K32XferReady env hs isRead s s1 called counted rsp nextRsp ret h buf len ptr fd) :
    kernel32Call env hs (if isRead then "ReadFile" else "WriteFile") s =
      some (callS counted 1 nextRsp ret rsp.toNat) := by
  have hguard : (decide (rsp.toNat % 16 ≠ 8) || !s.mem.writable (rsp.toNat + 8) 32) = false := by
    simp [hready.aligned, hready.shadowWritable]
  have hlen : BitVec.ofNat 64 (len.toNat % 2 ^ 32) = len :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hready.lenLt])
  cases isRead <;>
    ( have hsys := hready.sysEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hsys
      simp only [Bool.false_eq_true, ↓reduceIte, kernel32Call, bind, pure, hready.rspEq, hguard,
        hready.popEq, Option.bind_some, hready.rcxEq, hready.idxEq, hready.r8Eq,
        hready.overlappedZero, ne_eq, not_true_eq_false, hready.rdxEq, hlen,
        (by simp : BitVec.ofNat 64 fd.toNat = fd),
        show (if "WriteFile" = "ReadFile" then 0 else 1) = 1 from rfl, hsys, hready.r9Eq,
        hready.storeCountEq, hready.nextRspEq, callS])

/-! ## Shared entry construction and `__mp_exit` soundness -/

/-- Entry and C-table preconditions shared by `exit_realises` and `transfer_realises`. This is
proof-only evidence. -/
private structure RuntimeRealiseReq (call : RuntimeCall) (cEntries : List CEntry) : Prop where
  /-- the runtime call entry preconditions hold with empty C entries -/
  entered : call.Entered
  /-- no C entry sits at any symbol resolved by `call.placement` -/
  noC :
    ∀ sym addr,
      call.placement.symbolAddr sym = some addr →
        cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none

/-- Entry `StubCtx` and initial `AtPc` built from a `RuntimeRealiseReq`. This is a mix: `ctx` and
`retAddr` are data, and the remaining fields are proofs. -/
private structure EntryBundle where
  /-- constructed stub execution context -/
  ctx : StubCtx
  /-- return address on top of the stack at entry -/
  retAddr : BitVec 64
  /-- live invariants at instruction 0 -/
  at0 : AtPc ctx 0 ctx.base
  /-- `rsp` holds `ctx.rsp0` at entry -/
  rspEq : ctx.base.regs .rsp = some ctx.rsp0
  /-- `ctx.rsp0 + 8` fits in 64 bits -/
  maxAddr : ctx.rsp0.toNat + 8 < 2 ^ 64
  /-- `[ctx.rsp0]` holds `retAddr` at entry -/
  retLoaded : ctx.base.loadAt 8 ctx.rsp0.toNat = some (some retAddr)
  /-- `ctx.instrs` matches `runtimeFns` for `ctx.call.number` -/
  instrsSpec :
    (ctx.call.number = 0 ∧ ctx.instrs = transferInstrs "ReadFile") ∨
      (ctx.call.number = 1 ∧ ctx.instrs = transferInstrs "WriteFile") ∨
      (ctx.call.number = 60 ∧ ctx.instrs = exitInstrs)

/-- Constructs an `EntryBundle` from `RuntimeRealiseReq`. -/
private theorem EntryBundle.ofReq {call : RuntimeCall} {cEntries : List CEntry}
    (req : RuntimeRealiseReq call cEntries) :
    Nonempty { eb : EntryBundle // eb.ctx.call = call ∧ eb.ctx.cEntries = cEntries } := by
  obtain ⟨cw, code⟩ := req.entered.code
  obtain ⟨rsp, ra, stk⟩ := req.entered.stack
  let ctx : StubCtx :=
    { call, cEntries, instrs := cw.instrs, asm := cw.asm, bytes := cw.bytes, rsp0 := rsp
      assembled := code.assembled
      layout := cw.asm.layout_of_holds cw.instrs (assemble_holds _ cw.asm code.assembled)
      patched := (patchedBytes_eq call.placement code.assembled).trans code.patched
      noWrap := code.noWrap, noImport := code.noImport, noC := req.noC
      syscalls := req.entered.machine.syscalls, minAddr := stk.minAddr, aligned := stk.aligned
      stackWritable := stk.writable, thunks := req.entered.thunks }
  have at0 : AtPc ctx 0 ctx.base :=
    ⟨req.entered.machine.running, ⟨code.bytesAt, code.executable, code.readOnly, code.noWrap⟩, by
      dsimp [StubCtx.pcAddr]
      rw [Sel.offset_zero cw.instrs cw.asm code.assembled]
      exact code.rip, ⟨rsp, stk.rspEq, Nat.sub_le _ _, Nat.le_add_right _ _⟩, rfl⟩
  have hspec :
    (call.number = 0 ∧ ctx.instrs = transferInstrs "ReadFile") ∨
      (call.number = 1 ∧ ctx.instrs = transferInstrs "WriteFile") ∨
      (call.number = 60 ∧ ctx.instrs = exitInstrs) := by
    rcases runtimeFns_spec code.service code.runtimeFn with ⟨h0, _, hi⟩ | ⟨h1, _, hi⟩ | ⟨h60, _, hi⟩
    · exact Or.inl ⟨h0, hi⟩
    · exact Or.inr (Or.inl ⟨h1, hi⟩)
    · exact Or.inr (Or.inr ⟨h60, hi⟩)
  exact ⟨⟨⟨ctx, ra, at0, stk.rspEq, stk.maxAddr, stk.retLoaded, hspec⟩, rfl, rfl⟩⟩

/-- Footprint of the 4 prologue instructions of `__mp_exit`. -/
private abbrev exitFp (c : StubCtx) : Footprint Reg :=
  ⟨fun r => r = .rsp ∨ r = .rbp ∨ r = .rcx, c.frameSpan, fun _ => False⟩

/-- Hoare triple for the 4 prologue instructions of `__mp_exit`: `push rbp`, `mov rbp, rsp`,
`sub rsp, 32`, and `mov rcx, rdi`. -/
private theorem exit_prologue {c : StubCtx} {rdi rbp0 : BitVec 64}
    (hinstrs : c.instrs = exitInstrs) :
    StubHoare c (exitFp c) 0 4 4
      (fun s => s.regs .rsp = some c.rsp0 ∧ s.regs .rdi = some rdi ∧ s.regs .rbp = some rbp0)
      (fun s => s.regs .rsp = some (c.rsp0 - 40) ∧ s.regs .rcx = some rdi) := by
  have hmin := c.minAddr
  have hi : ∀ (k : Nat) {ins : Instr}, exitInstrs[k]? = some ins → c.instrs[k]? = some ins := by
    intro k ins h
    rw [hinstrs]
    exact h
  have s01 :=
    (hoare_push (c := c) (off := 0) (val := rbp0) (hi 0 rfl) (by decide)).lift (fp₂ := exitFp c)
      (F := fun s => s.regs .rdi = some rdi)
      ⟨⟨fun _ h => Or.inl h, fun _ h => by
          simp only [InSpan] at h ⊢
          omega, fun _ h => h⟩,
        fun _ _ r h => (r.regs .rdi (by simp)).trans h⟩
  have s12 :=
    (hoare_movRR (c := c) (val := c.rsp0 - 8) (hi 1 rfl) (by decide)).lift (fp₂ := exitFp c) (F :=
      fun s => s.regs .rsp = some (c.rsp0 - 8) ∧ s.regs .rdi = some rdi)
      ⟨Footprint.sub_reg (by simp), fun _ _ r ⟨h1, h2⟩ =>
        ⟨(r.regs .rsp (by simp [Footprint.reg])).trans h1,
          (r.regs .rdi (by simp [Footprint.reg])).trans h2⟩⟩
  have s23 :=
    (hoare_adjRsp (c := c) (curOff := 8) (nextOff := 40)
          ⟨hi 2 rfl, congrArg some (bv_sub_sub c.rsp0 8 32 (by omega) (by omega)), by decide⟩).lift
      (fp₂ := exitFp c) (F := fun s => s.regs .rdi = some rdi)
      ⟨Footprint.sub_reg (by simp), fun _ _ r h => (r.regs .rdi (by simp [Footprint.reg])).trans h⟩
  have s34 :=
    (hoare_movRR (c := c) (val := rdi) (hi 3 rfl) (by decide)).lift (fp₂ := exitFp c) (F := fun s =>
      s.regs .rsp = some (c.rsp0 - 40))
      ⟨Footprint.sub_reg (by simp), fun _ _ r h => (r.regs .rsp (by simp [Footprint.reg])).trans h⟩
  exact
    ((((s01.pre fun _ h => ⟨h.1, ⟨by simpa using h.2.1, h.2.2.2⟩, h.2.2.1⟩).post fun _ h =>
                  ⟨h.1, h.2.1.1, h.2.1.1, h.2.2⟩).seq
              (s12.post fun _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩)).seq
          (s23.post fun _ h => ⟨h.1, h.2.2, h.2.1⟩)).seq
      (s34.post fun _ h => ⟨h.1, h.2.2, h.2.1⟩)

/-- Outcome of executing `__mp_exit` through the `ExitProcess` kernel32 thunk. This is proof-only
evidence. -/
private structure ExitDone (c : StubCtx) (rdi : BitVec 64) (ev : Event) (final : MachState) :
    Prop where
  /-- 6 Windows steps reach `final` while keeping `rsp` in window -/
  run : BoundedRun c.model 6 c.base final
  /-- `ev` is the Linux exit syscall event -/
  evEq :
    ev = ⟨⟨.syscall 60, [rdi.toNat], []⟩, c.env.oracle c.base.world ⟨.syscall 60, [rdi.toNat], []⟩⟩
  /-- `final.world` appends `[ev]` -/
  world : final.world = c.base.world ++ [ev]
  /-- memory and undefinedness outside `[rsp0 - 128, rsp0)` match entry -/
  memFrame : MemFrame c.model c.base final c.frameSpan
  /-- `final` has exited -/
  exited : final.exitStatus.isSome = true

/-- Runs `__mp_exit` from instruction 0 through the `ExitProcess` kernel32 thunk. -/
private theorem exit_run {c : StubCtx} {rdi rbp0 : BitVec 64} (at0 : AtPc c 0 c.base)
    (hinstrs : c.instrs = exitInstrs)
    (hregs :
      c.base.regs .rsp = some c.rsp0 ∧ c.base.regs .rdi = some rdi ∧ c.base.regs .rbp = some rbp0) :
    ∃ ev final, ExitDone c rdi ev final := by
  have hmin := c.minAddr
  have halign := c.aligned
  obtain ⟨s4, r04, h4⟩ := exit_prologue hinstrs c.base ⟨at0, hregs⟩
  have hi4 : c.instrs[4]? = some (.call "ExitProcess") := by
    rw [hinstrs]
    rfl
  obtain ⟨s5, c5⟩ := step_callThunk (off := 40) h4.1 ⟨hi4, h4.2.1, by decide⟩
  have h48 : (c.rsp0 - 48).toNat = c.rsp0.toNat - 48 := sub_toNat c.rsp0 48 (by omega)
  let c60 : ExternCall := ⟨.syscall 60, [rdi.toNat], []⟩
  let ev : Event := ⟨c60, c.env.oracle c.base.world c60⟩
  let final : MachState :=
    { s5.setReg .rax (BitVec.ofNat 64 ev.answer.result) with
      mem := s5.mem, world := c.base.world ++ [ev], exitStatus := some (rdi.toNat % 256) }
  have hmem05 : MemFrame c.model c.base s5 c.frameSpan :=
    r04.mem.trans (c5.pure.mem.weakenSpan (by omega) (by omega))
  have hrsp5 : s5.regs .rsp = some (c.rsp0 - 48) := by simpa using c5.rspEq
  have hwin6 : c.step s5 = some final := by
    rw [c5.stepKernel]
    have hp5 :
      SyscallSpec.linux.perform c.env.oracle c.base.world s5.mem [60#64, rdi] =
        some ⟨[BitVec.ofNat 64 ev.answer.result], s5.mem, c.base.world ++ [ev]⟩ := by
      simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, keepWords, World.callExtern,
        SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes, c60, ev]
    have hm :
      (syscallArgRegs.take 1).mapM
          (fun r => if r = .rax then some 60#64 else (syscallArgRegs.zip [rdi]).lookup r) =
        some [rdi] := by
      simp [syscallArgRegs]
    have hw5 : s5.mem.writable ((c.rsp0 - 48).toNat + 8) 32 = true := by
      rw [h48]
      exact c.writable_of hmem05.regions (by omega) (by omega)
    have hrcx5 : s5.regs .rcx = some rdi := (c5.pure.regs .rcx (by simp)).trans h4.2.2
    have hwld5 : s5.world = c.base.world := c5.pure.world.trans r04.world
    have hmod : (c.rsp0 - 48).toNat % 16 = 8 := by
      rw [h48]
      omega
    simp only [kernel32Call, bind, pure, hrsp5, hmod, hw5, c5.popEq, hrcx5, systemCall,
      linuxSyscall, c.syscalls, hwld5, linuxSyscallArity, linuxBufferSlots, Option.map_some,
      linuxSyscallExits, show (60#64).toNat = 60 from rfl, hm, hp5, List.head?, Option.bind_some,
      ne_eq, not_true_eq_false, decide_false, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]
    simp [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn, setReg, final]
  have hrun6 : BoundedRun c.model 6 c.base final :=
    (r04.run.trans c5.pure.run).trans
      (BoundedRun.single (c.spIn_sub (k := 48) (by decide) hrsp5) hwin6
        (c.spIn_sub (k := 48) (by decide) (by simp [final, setReg, hrsp5])))
  exact ⟨ev, final, hrun6, rfl, rfl, ⟨hmem05.regions, hmem05.bytes, hmem05.undef⟩, by simp [final]⟩

/-- `__mp_exit` satisfies `RuntimeCall.Realised` when `call.number = 60`. -/
private theorem exit_realises (call : RuntimeCall) (cEntries : List CEntry)
    (req : RuntimeRealiseReq call cEntries) (hnum : call.number = 60) :
    ∃ out : RuntimeCall.RealisedOut,
      windowsRun (withC call.env cEntries) call.loaded out.steps call.state = some out.final ∧
        RuntimeCall.Realised
          ⟨call.number, withC call.env cEntries, call.loaded, call.placement, call.state⟩ out.steps
          out.final out.outcome out.event := by
  obtain ⟨⟨eb, rfl, rfl⟩⟩ := EntryBundle.ofReq req
  have hinstrs : eb.ctx.instrs = exitInstrs := by
    rcases eb.instrsSpec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hi⟩ <;>
      first
      | omega
      | exact hi
  obtain ⟨rdi, hrdi⟩ := Option.isSome_iff_exists.mp req.entered.args.rdiSome
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (req.entered.saved .rbp (by simp))
  obtain ⟨ev, final, ex⟩ := exit_run eb.at0 hinstrs ⟨eb.rspEq, hrdi, hrbp0⟩
  have hrun : windowsRun eb.ctx.env eb.ctx.loaded 6 eb.ctx.base = some final := by
    rw [windowsRun_eq_runSteps]
    exact ex.run.ran
  have hrG : ((eb.ctx.base.regs .rsp).getD 0).toNat = eb.ctx.rsp0.toNat := by simp [eb.rspEq]
  let res : RuntimeCall.RealisedOut :=
    ⟨6, final, ⟨[BitVec.ofNat 64 ev.answer.result], eb.ctx.base.mem, eb.ctx.base.world ++ [ev]⟩, ev⟩
  refine
    ⟨res, hrun, show 6 ≤ 30 by decide, fun k mid hk hr' => ?_, ?_, rfl, ex.world, ?_,
      ex.memFrame.regions, fun a ha => ?_, fun a ha => ?_, fun hne => absurd hnum hne, by
      simp [res, hnum, ex.exited]⟩
  · rw [hrG]
    rw [windowsRun_eq_runSteps] at hr'
    exact ex.run.safeAt k mid hk hr'
  · rw [hnum, show (eb.ctx.base.regs .rdi).getD 0 = rdi by simp [hrdi]]
    have hev := ex.evEq
    simp [res, hev, StubCtx.env, withC, SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots,
      keepWords, World.callExtern, SyscallBuffers.accessible, SyscallBuffers.addrArgs,
      SyscallBuffers.writes]
  · rw [hnum]
    exact congrArg (·.call.name) ex.evEq
  · rw [hrG] at ha
    exact
      ex.memFrame.bytes a
        (by
          simp only [StubCtx.frameSpan, InSpan]
          omega)
  · rw [hrG] at ha
    simpa [res, hnum] using
      ex.memFrame.undef a
        (by
          simp only [StubCtx.frameSpan, InSpan]
          omega)

/-! ## Concrete `transferInstrs` proof on `MachRun` -/

/-- Bundled setup for a `__mp_read` or `__mp_write` runtime stub call. This is a mix: the stub
context, call parameters, and saved register values are data, and the remaining fields are
proofs. -/
private structure TransferCtx where
  /-- fixed stub execution context -/
  ctx : StubCtx
  /-- kernel32 function name, `"ReadFile"` or `"WriteFile"` -/
  fnName : String
  /-- stream descriptor index from `rdi` -/
  fd : BitVec 64
  /-- buffer address from `rsi` -/
  buf : BitVec 64
  /-- transfer length from `rdx` -/
  len : BitVec 64
  /-- entry `rbp` value -/
  rbp0 : BitVec 64
  /-- entry `rbx` value -/
  rbx0 : BitVec 64
  /-- entry `r12` value -/
  r120 : BitVec 64
  /-- return address at `[rsp0]` -/
  retAddr : BitVec 64
  /-- Win32 standard handle word for stream `fd` -/
  handleWord : BitVec 64
  /-- `ctx.call.number` and `fnName` match `0/"ReadFile"` or `1/"WriteFile"` -/
  fnMatches :
    (ctx.call.number = 0 ∧ fnName = "ReadFile") ∨ (ctx.call.number = 1 ∧ fnName = "WriteFile")
  /-- `ctx.instrs` equals `transferInstrs fnName` -/
  instrsEq : ctx.instrs = transferInstrs fnName
  /-- entry live invariants, `rsp`, `maxAddr`, and `retLoaded` -/
  entryOk :
    AtPc ctx 0 ctx.base ∧
      ctx.base.regs .rsp = some ctx.rsp0 ∧
      ctx.rsp0.toNat + 8 < 2 ^ 64 ∧ ctx.base.loadAt 8 ctx.rsp0.toNat = some (some retAddr)
  /-- entry argument registers `rdi`, `rsi`, `rdx` and bounds `fd < 3`, `len < 2^32` -/
  argsOk :
    ctx.base.regs .rdi = some fd ∧
      fd.toNat < 3 ∧
      ctx.base.regs .rsi = some buf ∧ ctx.base.regs .rdx = some len ∧ len.toNat < 2 ^ 32
  /-- entry buffer accessibility and disjointness from `[rsp0 - 128, rsp0 + 8)` -/
  bufOk :
    (ctx.call.number = 0 → ctx.base.mem.writable buf.toNat len.toNat = true) ∧
      (ctx.call.number = 1 →
        ctx.base.mem.readable buf.toNat len.toNat = true ∧ !ctx.base.anyUndef buf.toNat len.toNat) ∧
      (len.toNat = 0 ∨
        buf.toNat + len.toNat ≤ ctx.rsp0.toNat - 128 ∨ ctx.rsp0.toNat + 8 ≤ buf.toNat)
  /-- entry callee-saved registers `rbp`, `rbx`, `r12` -/
  savedOk :
    ctx.base.regs .rbp = some rbp0 ∧ ctx.base.regs .rbx = some rbx0 ∧ ctx.base.regs .r12 = some r120
  /-- `stdHandles` lookup and reverse index for `fd` and `handleWord` -/
  handleOk :
    ctx.loaded.stdHandles[fd.toNat]? = some handleWord.toNat ∧
      ctx.loaded.stdHandles.idxOf? handleWord.toNat = some fd.toNat

/-- Instruction `k` of `t.ctx.instrs` matches `transferInstrs t.fnName`. -/
private theorem TransferCtx.instrAt (t : TransferCtx) (k : Nat) {i : Instr}
    (h : (transferInstrs t.fnName)[k]? = some i) : t.ctx.instrs[k]? = some i := by
  rw [t.instrsEq]
  exact h

/-- Post-transfer state outside the runtime stack frame updates memory to `m` and clears
undefinedness on `[buf, buf + len)` when `n = 0`. -/
private def tTgt (b : MachState) (m : Memory) (n : Nat) (buf len : BitVec 64) : MachState :=
  { b with
    mem := m
    undef := fun a =>
      if n = 0 ∧ buf.toNat ≤ a ∧ a < buf.toNat + len.toNat then false else b.undef a }

/-- Witness data produced by `transfer_systemCall`. This is data. -/
private structure TransferSysRes where
  /-- Linux system call outcome -/
  outcome : CallOutcome 64
  /-- external event appended to the world -/
  event : Event
  /-- post-syscall machine state -/
  called : MachState

/-- Outcome of executing `systemCall` for `read` or `write` at `s17` and matching it to
`SyscallSpec.linux.perform` at `t.ctx.base`. This is proof-only evidence. -/
private structure TransferSysOut (t : TransferCtx) (s17 : MachState) (res : TransferSysRes) :
    Prop where
  /-- `SyscallSpec.linux.perform` at entry yields `res.outcome` -/
  perform :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.base.world t.ctx.base.mem
        [BitVec.ofNat 64 t.ctx.call.number, t.fd, t.buf, t.len] =
      some res.outcome
  /-- `systemCall` at `s17` yields `res.called` -/
  sysEq : systemCall t.ctx.env s17 t.ctx.call.number [t.fd, t.buf, t.len] = some res.called
  /-- `res.outcome.world` appends `[res.event]` to entry world -/
  worldOut : res.outcome.world = t.ctx.base.world ++ [res.event]
  /-- `res.called.world` equals `res.outcome.world` -/
  worldCalled : res.called.world = res.outcome.world
  /-- `res.event` is a syscall event for `t.ctx.call.number` -/
  evName : res.event.call.name = .syscall t.ctx.call.number
  /-- `rax` holds the syscall result word -/
  raxEq : res.called.regs .rax = some (BitVec.ofNat 64 res.event.answer.result)
  /-- every register other than `rax` is preserved -/
  otherRegs : ∀ r, r ≠ .rax → res.called.regs r = s17.regs r
  /-- the machine remains running -/
  exitNone : res.called.exitStatus = none
  /-- outside `[rsp0 - 128, rsp0)`, `res.called` matches `tTgt` -/
  keptTgt :
    MemFrame t.ctx.model (tTgt t.ctx.base res.outcome.mem t.ctx.call.number t.buf t.len) res.called
      t.ctx.frameSpan
  /-- memory and undefinedness outside `[buf, buf + len)` match `s17` -/
  bufFrame : MemFrame t.ctx.model s17 res.called (InSpan t.buf.toNat (t.buf.toNat + t.len.toNat))

/-- Evaluates `linuxSyscall` for `read` or `write` under `systemCall`'s register map. -/
private theorem sysCall_rw (t : TransferCtx) {s17 : MachState} {res : BitVec 64} {mem : Memory}
    {world : World}
    (hperf :
      SyscallSpec.linux.perform t.ctx.env.oracle s17.world s17.mem
          [BitVec.ofNat 64 t.ctx.call.number, t.fd, t.buf, t.len] =
        some ⟨[res], mem, world⟩) :
    linuxSyscall t.ctx.env.syscalls t.ctx.env.oracle s17.world s17.mem
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 t.ctx.call.number)
          else (syscallArgRegs.zip [t.fd, t.buf, t.len]).lookup r) =
      some
        ⟨res, mem, world, none, [t.fd.toNat, t.buf.toNat, t.len.toNat],
          SyscallSpec.linux.buffers t.ctx.call.number [t.fd.toNat, t.buf.toNat, t.len.toNat]⟩ := by
  have hm :
    (syscallArgRegs.take 3).mapM
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 t.ctx.call.number)
          else (syscallArgRegs.zip [t.fd, t.buf, t.len]).lookup r) =
      some [t.fd, t.buf, t.len] := by
    simp [syscallArgRegs, List.lookup, (by decide : (Reg.rsi == Reg.rdi) = false),
      (by decide : (Reg.rdx == Reg.rdi) = false), (by decide : (Reg.rdx == Reg.rsi) = false)]
  rw [t.ctx.syscalls]
  rcases t.fnMatches with ⟨h0, _⟩ | ⟨h1, _⟩
  · rw [h0] at hm hperf ⊢
    simp [linuxSyscall, show (BitVec.ofNat 64 0).toNat = 0 from rfl, linuxSyscallArity,
      linuxBufferSlots, linuxSyscallExits, hm, hperf]
  · rw [h1] at hm hperf ⊢
    simp [linuxSyscall, show (BitVec.ofNat 64 1).toNat = 1 from rfl, linuxSyscallArity,
      linuxBufferSlots, linuxSyscallExits, hm, hperf]

/-- Memory frames for the post-`read` state produced by `transfer_systemCall_read`. -/
private theorem transfer_read_frames (t : TransferCtx) {s17 : MachState} (e0 : Event)
    (hf : MemFrame t.ctx.model t.ctx.base s17 t.ctx.frameSpan) :
    let s0 : MachState :=
      { s17.setReg .rax
          (BitVec.ofNat 64
            e0.answer.result) with
        mem := s17.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat)
        world := t.ctx.base.world ++ [e0]
        exitStatus := none
        undef := (s17.markBytes t.buf.toNat t.len.toNat false).undef }
    MemFrame t.ctx.model
        (tTgt t.ctx.base
          (t.ctx.base.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat)) 0 t.buf
          t.len)
        s0 t.ctx.frameSpan ∧
      MemFrame t.ctx.model s17 s0 (InSpan t.buf.toNat (t.buf.toNat + t.len.toNat)) := by
  intro s0
  refine
    ⟨⟨hf.regions, fun a ha => by
        simp only [s0, tTgt, Memory.writeBytes, List.length_take, List.getD_eq_getElem?_getD]
        split <;>
          first
          | rfl
          | exact hf.bytes a ha,
        fun a ha => by
        have hu := hf.undef a ha
        dsimp only at hu
        simp only [s0, markBytes, tTgt, true_and]
        by_cases h : t.buf.toNat ≤ a ∧ a < t.buf.toNat + t.len.toNat <;> simp [h, hu]⟩,
      ⟨rfl, fun a hap => by
        simp only [s0, Memory.writeBytes]
        split
        · rename_i h
          have hmin := Nat.min_le_left e0.answer.bytesOut.length t.len.toNat
          simp only [List.length_take] at h
          exact absurd ⟨h.1, by omega⟩ hap
        · rfl, fun a hap => by
        simp only [s0, markBytes]
        simp only [InSpan] at hap
        split
        · rename_i h
          exact absurd h hap
        · rfl⟩⟩

/-- `systemCall` for `read` at `s17` matches the Linux syscall on `t.ctx.base`. -/
private theorem transfer_systemCall_read (t : TransferCtx) {s17 : MachState}
    (h17 : s17.world = t.ctx.base.world ∧ MemFrame t.ctx.model t.ctx.base s17 t.ctx.frameSpan)
    (h0 : t.ctx.call.number = 0) : ∃ res : TransferSysRes, TransferSysOut t s17 res := by
  have hwB := t.bufOk.1 h0
  let c0 : ExternCall := ⟨.syscall 0, [t.fd.toNat, t.len.toNat], []⟩
  let e0 : Event := ⟨c0, t.ctx.env.oracle t.ctx.base.world c0⟩
  let s0 : MachState :=
    { s17.setReg .rax
        (BitVec.ofNat 64
          e0.answer.result) with
      mem := s17.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat)
      world := t.ctx.base.world ++ [e0]
      exitStatus := none
      undef := (s17.markBytes t.buf.toNat t.len.toNat false).undef }
  have hperf (m : Memory) (hm : m.writable t.buf.toNat t.len.toNat = true) :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.base.world m [0#64, t.fd, t.buf, t.len] =
      some
        ⟨[BitVec.ofNat 64 e0.answer.result],
          m.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat),
          t.ctx.base.world ++ [e0]⟩ := by
    simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, Buffer.ofSlot, keepWords,
      SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes, Buffer.addr, hm,
      World.callExtern, c0, e0]
  have hl :=
    sysCall_rw t (s17 := s17)
      (by
        rw [h0, h17.1]
        exact hperf s17.mem (h17.2.writable hwB))
  have hfr := transfer_read_frames t e0 h17.2
  exact
    ⟨⟨⟨[BitVec.ofNat 64 e0.answer.result],
          t.ctx.base.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat),
          t.ctx.base.world ++ [e0]⟩,
        e0, s0⟩,
      { perform := by
          rw [h0]
          exact hperf t.ctx.base.mem hwB
        sysEq := by
          rw [h0] at hl ⊢
          simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
            Buffer.ofSlot, Buffer.addr, setReg, markBytes, s0]
        worldOut := rfl, worldCalled := rfl, evName := by rw [h0]
        raxEq := by simp [s0, setReg], otherRegs := fun _ h => by simp [s0, setReg, h]
        exitNone := rfl
        keptTgt := by
          rw [h0]
          exact hfr.1
        bufFrame := hfr.2 }⟩

/-- `systemCall` for `write` at `s17` matches the Linux syscall on `t.ctx.base`. -/
private theorem transfer_systemCall_write (t : TransferCtx) {s17 : MachState}
    (h17 : s17.world = t.ctx.base.world ∧ MemFrame t.ctx.model t.ctx.base s17 t.ctx.frameSpan)
    (h1 : t.ctx.call.number = 1) : ∃ res : TransferSysRes, TransferSysOut t s17 res := by
  obtain ⟨hrB, huB⟩ := t.bufOk.2.1 h1
  have hbufAgree :
    s17.mem.readBytes t.buf.toNat t.len.toNat = t.ctx.base.mem.readBytes t.buf.toNat t.len.toNat ∧
      s17.anyUndef t.buf.toNat t.len.toNat = false := by
    rcases t.bufOk.2.2 with hz | ha
    · simp [Memory.readBytes, MachState.anyUndef, hz]
    · have hap : ∀ i, i < t.len.toNat → ¬t.ctx.frameSpan (t.buf.toNat + i) := fun i hi hf => by
        simp only [StubCtx.frameSpan, InSpan] at hf
        omega
      have heq :
        s17.anyUndef t.buf.toNat t.len.toNat = t.ctx.base.anyUndef t.buf.toNat t.len.toNat :=
        Bool.eq_iff_iff.mpr <| by
          simp only [MachState.anyUndef, List.any_eq_true, List.mem_range]
          exact
            exists_congr fun i =>
              and_congr_right fun hi => by
                have hu := h17.2.undef (t.buf.toNat + i) (hap i hi)
                dsimp only at hu
                rw [hu]
      refine ⟨h17.2.readBytes_apart hap, ?_⟩
      rw [heq]
      simpa using huB
  let c1 : ExternCall :=
    ⟨.syscall 1, [t.fd.toNat, t.len.toNat], t.ctx.base.mem.readBytes t.buf.toNat t.len.toNat⟩
  let e1 : Event := ⟨c1, t.ctx.env.oracle t.ctx.base.world c1⟩
  let s1 : MachState :=
    { s17.setReg .rax (BitVec.ofNat 64 e1.answer.result) with
      world := t.ctx.base.world ++ [e1], exitStatus := none }
  have hperf (m : Memory) (hrm : m.readable t.buf.toNat t.len.toNat = true)
    (hrbm :
      m.readBytes t.buf.toNat t.len.toNat = t.ctx.base.mem.readBytes t.buf.toNat t.len.toNat) :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.base.world m [1#64, t.fd, t.buf, t.len] =
      some ⟨[BitVec.ofNat 64 e1.answer.result], m, t.ctx.base.world ++ [e1]⟩ := by
    simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible,
      SyscallBuffers.addrArgs, SyscallBuffers.writes, Buffer.ofSlot, Buffer.addr, keepWords, hrm,
      hrbm, World.callExtern, c1, e1]
  have hl :=
    sysCall_rw t (s17 := s17)
      (by
        rw [h1, h17.1]
        exact hperf s17.mem (h17.2.readable hrB) hbufAgree.1)
  exact
    ⟨⟨⟨[BitVec.ofNat 64 e1.answer.result], t.ctx.base.mem, t.ctx.base.world ++ [e1]⟩, e1, s1⟩,
      { perform := by
          rw [h1]
          exact hperf t.ctx.base.mem hrB rfl
        sysEq := by
          rw [h1] at hl ⊢
          simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
            Buffer.ofSlot, Buffer.addr, hbufAgree.2, setReg, s1]
        worldOut := rfl, worldCalled := rfl, evName := by rw [h1]
        raxEq := by simp [s1, setReg], otherRegs := fun _ h => by simp [s1, setReg, h]
        exitNone := rfl
        keptTgt :=
          ⟨h17.2.regions, h17.2.bytes, fun a ha => by
            simpa [s1, setReg, tTgt, h1] using h17.2.undef a ha⟩
        bufFrame := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩ }⟩

/-- `systemCall` for `read` or `write` at `s17` matches the Linux syscall on `t.ctx.base`. -/
private theorem transfer_systemCall (t : TransferCtx) {s17 : MachState}
    (h17 : s17.world = t.ctx.base.world ∧ MemFrame t.ctx.model t.ctx.base s17 t.ctx.frameSpan) :
    ∃ res : TransferSysRes, TransferSysOut t s17 res :=
  t.fnMatches.elim (fun h => transfer_systemCall_read t h17 h.1)
    (fun h => transfer_systemCall_write t h17 h.1)

/-- Footprint of the 9-instruction prologue of `transferInstrs`. -/
private abbrev prologueFp (c : StubCtx) : Footprint Reg :=
  ⟨fun r => r = .rsp ∨ r = .rbp ∨ r = .rbx ∨ r = .r12 ∨ r = .rcx,
    InSpan (c.rsp0.toNat - 24) c.rsp0.toNat, fun _ => False⟩

/-- Postcondition of instructions 0..3 saving `rbp`, `rbx`, and `r12` onto the stack. This is
proof-only evidence. -/
private structure PushesPost (t : TransferCtx) (s4 : MachState) : Prop where
  /-- live invariants at instruction 4 -/
  at4 : AtPc t.ctx 4 s4
  /-- `rsp` holds `rsp0 - 24` -/
  rspEq : s4.regs .rsp = some (t.ctx.rsp0 - 24)
  /-- saved `rbp`, `rbx`, `r12` read back from `rsp0 - 8`, `rsp0 - 16`, `rsp0 - 24` -/
  saved :
    s4.loadAt 8 (t.ctx.rsp0.toNat - 8) = some (some t.rbp0) ∧
      s4.loadAt 8 (t.ctx.rsp0.toNat - 16) = some (some t.rbx0) ∧
      s4.loadAt 8 (t.ctx.rsp0.toNat - 24) = some (some t.r120)

/-- Runs instructions 0..3 of `transferInstrs` via `hoare_push` and `hoare_movRR`. -/
private theorem transfer_prologue_pushes (t : TransferCtx) :
    ∃ s4, PureRun t.ctx.model (prologueFp t.ctx) 4 t.ctx.base s4 ∧ PushesPost t s4 := by
  have hmin := t.ctx.minAddr
  obtain ⟨s1, r01, h1⟩ :=
    hoare_push (off := 0) (t.instrAt 0 rfl) (by decide) t.ctx.base
      ⟨t.entryOk.1, by simpa using t.entryOk.2.1, t.savedOk.1⟩
  obtain ⟨s2, r12, h2⟩ := hoare_movRR (t.instrAt 1 rfl) (by decide) s1 ⟨h1.1, h1.2.1⟩
  have hrsp2 : s2.regs .rsp = some (t.ctx.rsp0 - 8) :=
    (r12.regs .rsp (by simp [Footprint.reg])).trans h1.2.1
  have hrbx2 : s2.regs .rbx = some t.rbx0 :=
    (r12.regs .rbx (by simp [Footprint.reg])).trans ((r01.regs .rbx (by simp)).trans t.savedOk.2.1)
  obtain ⟨s3, r23, h3⟩ :=
    hoare_push (off := 8) (t.instrAt 2 rfl) (by decide) s2 ⟨h2.1, hrsp2, hrbx2⟩
  have hr123 : s3.regs .r12 = some t.r120 :=
    (r23.regs .r12 (by simp)).trans <|
      (r12.regs .r12 (by simp [Footprint.reg])).trans
        ((r01.regs .r12 (by simp)).trans t.savedOk.2.2)
  obtain ⟨s4, r34, h4⟩ :=
    hoare_push (off := 16) (t.instrAt 3 rfl) (by decide) s3 ⟨h3.1, h3.2.1, hr123⟩
  have r04 : PureRun t.ctx.model (prologueFp t.ctx) 4 t.ctx.base s4 :=
    (((r01.weaken (fp₂ := prologueFp t.ctx)
                  ⟨fun _ h => Or.inl h, fun _ h => by
                    simp only [InSpan] at h ⊢
                    omega, fun _ h => h⟩).seqSame
              (r12.weaken (Footprint.sub_reg (by simp)))).seqSame
          (r23.weaken
            ⟨fun _ h => Or.inl h, fun _ h => by
              simp only [InSpan] at h ⊢
              omega, fun _ h => h⟩)).seqSame
      (r34.weaken
        ⟨fun _ h => Or.inl h, fun _ h => by
          simp only [InSpan] at h ⊢
          omega, fun _ h => h⟩)
  have hrbp4 : s4.loadAt 8 (t.ctx.rsp0.toNat - 8) = some (some t.rbp0) :=
    (memFrame_loadAt r34.mem fun i hi h => by
          simp only [InSpan] at h
          omega).trans <|
      (memFrame_loadAt r23.mem fun i hi h => by
          simp only [InSpan] at h
          omega).trans <|
      (memFrame_loadAt r12.mem fun _ _ h => h).trans h1.2.2
  have hrbx4 : s4.loadAt 8 (t.ctx.rsp0.toNat - 16) = some (some t.rbx0) :=
    (memFrame_loadAt r34.mem fun i hi h => by
          simp only [InSpan] at h
          omega).trans
      h3.2.2
  exact ⟨s4, r04, h4.1, h4.2.1, hrbp4, hrbx4, h4.2.2⟩

/-- Postcondition of the 9-instruction prologue of `transferInstrs`. This is proof-only
evidence. -/
private structure ProloguePost (t : TransferCtx) (s9 : MachState) : Prop where
  /-- live invariants at instruction 9 -/
  at9 : AtPc t.ctx 9 s9
  /-- `rsp`, `rbx`, `r12`, `rcx` hold `rsp0 - 72`, `buf`, `len`, `(-10) - fd` -/
  regs :
    s9.regs .rsp = some (t.ctx.rsp0 - 72) ∧
      s9.regs .rbx = some t.buf ∧
      s9.regs .r12 = some t.len ∧ s9.regs .rcx = some (BitVec.ofNat 64 (2 ^ 64 - 10) - t.fd)
  /-- saved `rbp`, `rbx`, `r12` read back from `rsp0 - 8`, `rsp0 - 16`, `rsp0 - 24` -/
  saved :
    s9.loadAt 8 (t.ctx.rsp0.toNat - 8) = some (some t.rbp0) ∧
      s9.loadAt 8 (t.ctx.rsp0.toNat - 16) = some (some t.rbx0) ∧
      s9.loadAt 8 (t.ctx.rsp0.toNat - 24) = some (some t.r120)

/-- Runs instructions 0..8 of `transferInstrs` under `prologueFp`. -/
private theorem transfer_prologue (t : TransferCtx) :
    ∃ s9, PureRun t.ctx.model (prologueFp t.ctx) 9 t.ctx.base s9 ∧ ProloguePost t s9 := by
  have hmin := t.ctx.minAddr
  obtain ⟨s4, r04, p4⟩ := transfer_prologue_pushes t
  obtain ⟨s5, r45, h5⟩ :=
    hoare_adjRsp (curOff := 24) (nextOff := 72)
      ⟨t.instrAt 4 rfl, congrArg some (bv_sub_sub t.ctx.rsp0 24 48 (by omega) (by omega)), by
        decide⟩
      s4 ⟨p4.at4, p4.rspEq⟩
  have hrsi5 : s5.regs .rsi = some t.buf :=
    (r45.regs .rsi (by simp [Footprint.reg])).trans ((r04.regs .rsi (by simp)).trans t.argsOk.2.2.1)
  obtain ⟨s6, r56, h6⟩ := hoare_movRR (t.instrAt 5 rfl) (by decide) s5 ⟨h5.1, hrsi5⟩
  have hrdx6 : s6.regs .rdx = some t.len :=
    (r56.regs .rdx (by simp [Footprint.reg])).trans <|
      (r45.regs .rdx (by simp [Footprint.reg])).trans
        ((r04.regs .rdx (by simp)).trans t.argsOk.2.2.2.1)
  obtain ⟨s7, r67, h7⟩ := hoare_movRR (t.instrAt 6 rfl) (by decide) s6 ⟨h6.1, hrdx6⟩
  obtain ⟨s8, r78, h8⟩ := hoare_movRI (t.instrAt 7 rfl) (by decide) s7 ⟨h7.1, trivial⟩
  have r08 : PureRun t.ctx.model (prologueFp t.ctx) 8 t.ctx.base s8 :=
    (((r04.seqSame (r45.weaken (Footprint.sub_reg (by simp)))).seqSame
              (r56.weaken (Footprint.sub_reg (by simp)))).seqSame
          (r67.weaken (Footprint.sub_reg (by simp)))).seqSame
      (r78.weaken (Footprint.sub_reg (by simp)))
  have hrdi8 : s8.regs .rdi = some t.fd := (r08.regs .rdi (by simp)).trans t.argsOk.1
  obtain ⟨s9, r89, h9⟩ := hoare_subRR (t.instrAt 8 rfl) (by decide) s8 ⟨h8.1, h8.2, hrdi8⟩
  have r09 : PureRun t.ctx.model (prologueFp t.ctx) 9 t.ctx.base s9 :=
    r08.seqSame (r89.weaken (Footprint.sub_reg (by simp)))
  have hm49 : MemFrame t.ctx.model s4 s9 (fun _ => False) :=
    r45.mem.trans (r56.mem.trans (r67.mem.trans (r78.mem.trans r89.mem)))
  have hrsp9 : s9.regs .rsp = some (t.ctx.rsp0 - 72) :=
    (r89.regs .rsp (by simp [Footprint.reg])).trans <|
      (r78.regs .rsp (by simp [Footprint.reg])).trans <|
      (r67.regs .rsp (by simp [Footprint.reg])).trans <|
      (r56.regs .rsp (by simp [Footprint.reg])).trans h5.2
  have hrbx9 : s9.regs .rbx = some t.buf :=
    (r89.regs .rbx (by simp [Footprint.reg])).trans <|
      (r78.regs .rbx (by simp [Footprint.reg])).trans <|
      (r67.regs .rbx (by simp [Footprint.reg])).trans h6.2
  have hr129 : s9.regs .r12 = some t.len :=
    (r89.regs .r12 (by simp [Footprint.reg])).trans <|
      (r78.regs .r12 (by simp [Footprint.reg])).trans h7.2
  exact
    ⟨s9, r09, h9.1, ⟨hrsp9, hrbx9, hr129, h9.2⟩,
      ⟨(memFrame_loadAt hm49 fun _ _ h => h).trans p4.saved.1,
        (memFrame_loadAt hm49 fun _ _ h => h).trans p4.saved.2.1,
        (memFrame_loadAt hm49 fun _ _ h => h).trans p4.saved.2.2⟩⟩

/-- Footprint of instructions 9..15, calling `GetStdHandle` and preparing all 5 transfer arguments,
disjoint from `[rsp0 - 24, rsp0 + 8)` and from callee-saved registers. -/
private abbrev argsFp (c : StubCtx) : Footprint Reg :=
  ⟨fun r => r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp, InSpan (c.rsp0.toNat - 80) (c.rsp0.toNat - 32),
    c.shadowSpan⟩

/-- Postcondition of instructions 9..15 after calling `GetStdHandle` and setting up arguments. This
is proof-only evidence. -/
private structure ArgsPost (t : TransferCtx) (s16 : MachState) : Prop where
  /-- live invariants at instruction 16 -/
  at16 : AtPc t.ctx 16 s16
  /-- `rsp`, `rcx`, `rdx`, `r8`, `r9` hold the Win64 arguments -/
  regs :
    s16.regs .rsp = some (t.ctx.rsp0 - 72) ∧
      s16.regs .rcx = some t.handleWord ∧
      s16.regs .rdx = some t.buf ∧
      s16.regs .r8 = some t.len ∧ s16.regs .r9 = some (BitVec.ofNat 64 (t.ctx.rsp0.toNat - 32))
  /-- fifth stack argument `lpOverlapped` at `rsp0 - 40` is zero -/
  savedZero : s16.loadAt 8 (t.ctx.rsp0.toNat - 40) = some (some 0)

/-- Executes instruction 9, `call GetStdHandle`, in 2 Windows steps under `argsFp`. -/
private theorem transfer_call_getStd (t : TransferCtx) {s9 : MachState} (p9 : ProloguePost t s9) :
    ∃ s11,
      PureRun t.ctx.model (argsFp t.ctx) 2 s9 s11 ∧
        (AtPc t.ctx 10 s11 ∧
          s11.regs .rax = some t.handleWord ∧ s11.regs .rsp = some (t.ctx.rsp0 - 72)) := by
  have hmin := t.ctx.minAddr
  have halign := t.ctx.aligned
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  obtain ⟨s10, c10⟩ := step_callThunk (off := 72) p9.at9 ⟨t.instrAt 9 rfl, p9.regs.1, by decide⟩
  let s11 := callS s10 t.handleWord (t.ctx.rsp0 - 72) (t.ctx.pcAddr 10) (t.ctx.rsp0 - 80).toNat
  have hrsp10 : s10.regs .rsp = some (t.ctx.rsp0 - 80) := by simpa using c10.rspEq
  have hwSh : s10.mem.writable ((t.ctx.rsp0 - 80).toNat + 8) 32 = true := by
    rw [h80]
    exact t.ctx.writable_of (c10.pure.mem.regions.trans p9.at9.regions) (by omega) (by omega)
  have hwin11 : t.ctx.step s10 = some s11 :=
    c10.stepKernel.trans
      (k32_getStd
        ⟨hrsp10, by
          rw [h80]
          omega, hwSh, c10.popEq, (c10.pure.regs .rcx (by simp)).trans p9.regs.2.2.2,
          stdStream_sub_ten t.argsOk.2.1, t.handleOk.1,
          bv_sub_add t.ctx.rsp0 80 8 (by omega) (by omega)⟩)
  have hrsp11 : s11.regs .rsp = some (t.ctx.rsp0 - 72) := by simp [s11, callS, setReg]
  have hsp11 : t.ctx.spWin s11 := t.ctx.spIn_sub (k := 72) (by decide) hrsp11
  have hmem911 : MemFrame t.ctx.model s9 s11 (argsFp t.ctx).modMem :=
    (c10.pure.mem.weakenSpan (by omega) (by omega)).trans
      ((callS_memFrame t.ctx s10 t.handleWord (t.ctx.rsp0 - 72) (t.ctx.pcAddr 10)
            (t.ctx.rsp0 - 80).toNat).weakenSpan
        (by omega) (by omega))
  refine
    ⟨s11,
      ⟨c10.pure.run.trans
          (BoundedRun.single (t.ctx.spIn_sub (k := 80) (by decide) hrsp10) hwin11 hsp11),
        fun r hr => ?_, hmem911, fun a ha hdef => ?_, c10.pure.world, c10.pure.exitStatus⟩,
      ⟨c10.pure.exitStatus.trans p9.at9.running, c10.placed, rfl, hsp11,
        hmem911.regions.trans p9.at9.regions⟩,
      by simp [s11, callS, setReg], hrsp11⟩
  · dsimp only [s11]
    have hneRsp : r ≠ .rsp := by
      simp at hr
      exact hr.2.2
    exact (callS_regs_frame hr).trans (c10.pure.regs r hneRsp)
  · dsimp only [s11]
    have hnot : ¬InSpan ((t.ctx.rsp0 - 80).toNat + 8) ((t.ctx.rsp0 - 80).toNat + 40) a := by
      simp only [StubCtx.shadowSpan, InSpan] at ha ⊢
      omega
    exact callS_undefPres hnot (c10.pure.undefPres a (by simp) hdef)

/-- Runs instructions 9..15 for `call GetStdHandle` and the 6 argument-setup instructions. -/
private theorem transfer_getStd_and_args (t : TransferCtx) {s9 : MachState}
    (p9 : ProloguePost t s9) :
    ∃ s16, PureRun t.ctx.model (argsFp t.ctx) 8 s9 s16 ∧ ArgsPost t s16 := by
  have hmin := t.ctx.minAddr
  obtain ⟨s11, r911, h11⟩ := transfer_call_getStd t p9
  obtain ⟨s12, r10, h12⟩ := hoare_movRR (t.instrAt 10 rfl) (by decide) s11 ⟨h11.1, h11.2.1⟩
  have hrbx12 : s12.regs .rbx = some t.buf :=
    (r10.regs .rbx (by simp [Footprint.reg])).trans
      ((r911.regs .rbx (by simp [win64Volatile])).trans p9.regs.2.1)
  obtain ⟨s13, r11, h13⟩ := hoare_movRR (t.instrAt 11 rfl) (by decide) s12 ⟨h12.1, hrbx12⟩
  have hr1213 : s13.regs .r12 = some t.len :=
    (r11.regs .r12 (by simp [Footprint.reg])).trans <|
      (r10.regs .r12 (by simp [Footprint.reg])).trans
        ((r911.regs .r12 (by simp [win64Volatile])).trans p9.regs.2.2.1)
  obtain ⟨s14, r12, h14⟩ := hoare_movRR (t.instrAt 12 rfl) (by decide) s13 ⟨h13.1, hr1213⟩
  have hrsp14 : s14.regs .rsp = some (t.ctx.rsp0 - 72) :=
    (r12.regs .rsp (by simp [Footprint.reg])).trans <|
      (r11.regs .rsp (by simp [Footprint.reg])).trans <|
      (r10.regs .rsp (by simp [Footprint.reg])).trans h11.2.2
  obtain ⟨s15, r13, h15⟩ :=
    hoare_leaRsp (k := 72) (disp := 40) (t.instrAt 13 rfl) ⟨by decide, by decide, by decide⟩ s14
      ⟨h14.1, hrsp14⟩
  obtain ⟨s16a, r14, h16a⟩ := hoare_movRI (t.instrAt 14 rfl) (by decide) s15 ⟨h15.1, trivial⟩
  have hrsp16a : s16a.regs .rsp = some (t.ctx.rsp0 - 72) :=
    (r14.regs .rsp (by simp [Footprint.reg])).trans <|
      (r13.regs .rsp (by simp [Footprint.reg])).trans hrsp14
  obtain ⟨s16, r15, h16⟩ :=
    hoare_store64Rsp (k := 72) (disp := 32) (t.instrAt 15 rfl) ⟨by decide, by decide⟩ s16a
      ⟨h16a.1, hrsp16a, h16a.2⟩
  have r916 : PureRun t.ctx.model (argsFp t.ctx) 8 s9 s16 :=
    (((((r911.seqSame (r10.weaken (Footprint.sub_reg (by simp [win64Volatile])))).seqSame
                      (r11.weaken (Footprint.sub_reg (by simp [win64Volatile])))).seqSame
                  (r12.weaken (Footprint.sub_reg (by simp [win64Volatile])))).seqSame
              (r13.weaken (Footprint.sub_reg (by simp [win64Volatile])))).seqSame
          (r14.weaken (Footprint.sub_reg (by simp)))).seqSame
      (r15.weaken
        (Footprint.sub_mem fun _ h => by
          simp only [InSpan] at h ⊢
          omega))
  have hr15reg : ∀ r, s16.regs r = s16a.regs r := fun r => r15.regs r (by simp [Footprint.mem])
  have hrcx16 : s16.regs .rcx = some t.handleWord :=
    (hr15reg .rcx).trans <|
      (r14.regs .rcx (by simp [Footprint.reg])).trans <|
      (r13.regs .rcx (by simp [Footprint.reg])).trans <|
      (r12.regs .rcx (by simp [Footprint.reg])).trans <|
      (r11.regs .rcx (by simp [Footprint.reg])).trans h12.2
  have hrdx16 : s16.regs .rdx = some t.buf :=
    (hr15reg .rdx).trans <|
      (r14.regs .rdx (by simp [Footprint.reg])).trans <|
      (r13.regs .rdx (by simp [Footprint.reg])).trans <|
      (r12.regs .rdx (by simp [Footprint.reg])).trans h13.2
  have hr816 : s16.regs .r8 = some t.len :=
    (hr15reg .r8).trans <|
      (r14.regs .r8 (by simp [Footprint.reg])).trans <|
      (r13.regs .r8 (by simp [Footprint.reg])).trans h14.2
  have hr916 : s16.regs .r9 = some (BitVec.ofNat 64 (t.ctx.rsp0.toNat - 32)) :=
    (hr15reg .r9).trans <| (r14.regs .r9 (by simp [Footprint.reg])).trans h15.2
  exact ⟨s16, r916, h16.1, ⟨(hr15reg .rsp).trans hrsp16a, hrcx16, hrdx16, hr816, hr916⟩, h16.2.1⟩

/-- Witness data returned by `transfer_ioCall`. This is data. -/
private structure TransferIoOut where
  /-- machine state after returning from `ReadFile` or `WriteFile` -/
  final : MachState
  /-- Linux system call outcome -/
  outcome : CallOutcome 64
  /-- external event recorded in the world -/
  event : Event

/-- Outcome of executing instruction 16, `call ReadFile` or `call WriteFile`, in 2 Windows steps.
This is proof-only evidence. -/
private structure IoOut (t : TransferCtx) (s16 : MachState) (res : TransferIoOut) : Prop where
  /-- 2-step bounded run keeping `rsp` in window -/
  run : BoundedRun t.ctx.model 2 s16 res.final
  /-- live state at instruction 17 -/
  at17 : AtPc t.ctx 17 res.final
  /-- `SyscallSpec.linux.perform` at entry yields `res.outcome` -/
  perform :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.base.world t.ctx.base.mem
        [BitVec.ofNat 64 t.ctx.call.number, t.fd, t.buf, t.len] =
      some res.outcome
  /-- `res.outcome.world` appends `[res.event]` to entry world -/
  worldOut : res.outcome.world = t.ctx.base.world ++ [res.event]
  /-- `res.final.world` equals `res.outcome.world` -/
  worldFinal : res.final.world = res.outcome.world
  /-- `res.event` is a syscall event for `t.ctx.call.number` -/
  evName : res.event.call.name = .syscall t.ctx.call.number
  /-- outside `[rsp0 - 128, rsp0)`, `res.final` matches `tTgt` -/
  keptTgt :
    MemFrame t.ctx.model (tTgt t.ctx.base res.outcome.mem t.ctx.call.number t.buf t.len) res.final
      t.ctx.frameSpan
  /-- outside `[rsp0 - 80, rsp0 - 28) ∪ [buf, buf + len)`, `res.final` agrees with `s16` -/
  ioFrame :
    MemFrame t.ctx.model s16 res.final
      (fun a =>
        InSpan (t.ctx.rsp0.toNat - 80) (t.ctx.rsp0.toNat - 28) a ∨
          InSpan t.buf.toNat (t.buf.toNat + t.len.toNat) a)
  /-- 32-bit byte count reads back from `rsp0 - 32` -/
  loadCount :
    res.final.loadAt 4 (t.ctx.rsp0.toNat - 32) =
      some (some (BitVec.ofNat 64 (res.event.answer.result % 2 ^ 32)))
  /-- `rsp` holds `rsp0 - 72` -/
  rspEq : res.final.regs .rsp = some (t.ctx.rsp0 - 72)
  /-- registers outside `win64Volatile ∪ {rax, rsp}` match `s16` -/
  otherRegs : ∀ r, ¬(r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp) → res.final.regs r = s16.regs r
  /-- defined bytes outside `[rsp0 - 72, rsp0 - 40)` stay defined when entry is all-defined -/
  undefOutside :
    ∀ x, ¬t.ctx.shadowSpan x → (∀ a, t.ctx.base.undef a = false) → res.final.undef x = false

/-- Post-syscall state after writing the 32-bit byte count to `[rsp0 - 32]`. -/
private abbrev ioCounted (t : TransferCtx) (sysRes : TransferSysRes) : MachState :=
  sysRes.called.stored 4 (t.ctx.rsp0 - 32).toNat (BitVec.ofNat 64 sysRes.event.answer.result)

/-- Post-call state returned from `ReadFile` or `WriteFile` to instruction 17. -/
private abbrev ioRetState (t : TransferCtx) (sysRes : TransferSysRes) : MachState :=
  callS (ioCounted t sysRes) 1 (t.ctx.rsp0 - 72) (t.ctx.pcAddr 17) (t.ctx.rsp0 - 80).toNat

/-- Evaluates `kernel32Call` on `"ReadFile"` or `"WriteFile"` from thunk entry `s17`. -/
private theorem transfer_io_k32 (t : TransferCtx) {s16 s17 : MachState} (p16 : ArgsPost t s16)
    (c17 : CallThunkOut t.ctx 16 t.fnName 72 s16 s17) {sysRes : TransferSysRes}
    (sys : TransferSysOut t s17 sysRes) :
    sysRes.called.storeAt 4 (t.ctx.rsp0 - 32).toNat (sysRes.called.regs .rax) =
        some (ioCounted t sysRes) ∧
      t.ctx.step s17 = some (ioRetState t sysRes) := by
  have hmin := t.ctx.minAddr
  have halign := t.ctx.aligned
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  have h32 : (t.ctx.rsp0 - 32).toNat = t.ctx.rsp0.toNat - 32 := sub_toNat t.ctx.rsp0 32 (by omega)
  have hwc : sysRes.called.mem.writable (t.ctx.rsp0 - 32).toNat 4 = true := by
    rw [h32]
    exact
      t.ctx.writable_of (sys.bufFrame.regions.trans (c17.pure.mem.regions.trans p16.at16.regions))
        (by omega) (by omega)
  have hst :
    sysRes.called.storeAt 4 (t.ctx.rsp0 - 32).toNat (sysRes.called.regs .rax) =
      some (ioCounted t sysRes) := by
    rw [sys.raxEq]
    exact MachState.storeAt_some _ hwc
  have hbv32 : BitVec.ofNat 64 (t.ctx.rsp0.toNat - 32) = t.ctx.rsp0 - 32 :=
    BitVec.eq_of_toNat_eq
      (by
        have := t.ctx.rsp0.isLt
        simp [BitVec.toNat_sub]
        omega)
  have hwSh : s17.mem.writable ((t.ctx.rsp0 - 80).toNat + 8) 32 = true := by
    rw [h80]
    exact t.ctx.writable_of (c17.pure.mem.regions.trans p16.at16.regions) (by omega) (by omega)
  have hz17 : s17.loadAt 8 ((t.ctx.rsp0 - 80).toNat + 40) = some (some 0) := by
    rw [h80, show t.ctx.rsp0.toNat - 80 + 40 = t.ctx.rsp0.toNat - 40 by omega]
    exact
      (memFrame_loadAt c17.pure.mem fun i hi h => by
            simp only [InSpan] at h
            omega).trans
        p16.savedZero
  have hr917 : s17.regs .r9 = some (t.ctx.rsp0 - 32) :=
    (c17.pure.regs .r9 (by simp)).trans
      (by
        rw [← hbv32]
        exact p16.regs.2.2.2.2)
  have hmod : (t.ctx.rsp0 - 80).toNat % 16 = 8 := by
    rw [h80]
    omega
  let mkReady (isRead : Bool)
    (hsys :
      systemCall t.ctx.env s17 (if isRead then 0 else 1) [t.fd, t.buf, t.len] =
        some sysRes.called) :
    K32XferReady t.ctx.env t.ctx.loaded.stdHandles isRead s17 (s17.setReg .rsp (t.ctx.rsp0 - 72))
      sysRes.called (ioCounted t sysRes) (t.ctx.rsp0 - 80) (t.ctx.rsp0 - 72) (t.ctx.pcAddr 17)
      t.handleWord t.buf t.len (t.ctx.rsp0 - 32) t.fd :=
    { rspEq := by simpa using c17.rspEq, aligned := hmod, shadowWritable := hwSh, popEq := c17.popEq
      rcxEq := (c17.pure.regs .rcx (by simp)).trans p16.regs.2.1, idxEq := t.handleOk.2
      rdxEq := (c17.pure.regs .rdx (by simp)).trans p16.regs.2.2.1
      r8Eq := (c17.pure.regs .r8 (by simp)).trans p16.regs.2.2.2.1, lenLt := t.argsOk.2.2.2.2
      r9Eq := hr917, overlappedZero := hz17, sysEq := hsys, storeCountEq := hst
      nextRspEq := bv_sub_add t.ctx.rsp0 80 8 (by omega) (by omega) }
  refine ⟨hst, c17.stepKernel.trans ?_⟩
  rcases t.fnMatches with ⟨h0, hfn⟩ | ⟨h1, hfn⟩
  · rw [hfn]
    exact k32_transfer (mkReady true (by simpa [h0] using sys.sysEq))
  · rw [hfn]
    exact k32_transfer (mkReady false (by simpa [h1] using sys.sysEq))

/-- Definedness outside `[rsp0 - 72, rsp0 - 40)` holds after the I/O kernel32 call when every
entry byte is defined. -/
private theorem transfer_io_undef {t : TransferCtx} {s9 s16 s17 : MachState}
    {sysRes : TransferSysRes}
    (r016 :
      PureRun t.ctx.model (prologueFp t.ctx) 9 t.ctx.base s9 ∧
        PureRun t.ctx.model (argsFp t.ctx) 8 s9 s16)
    (c17 : CallThunkOut t.ctx 16 t.fnName 72 s16 s17) (sys : TransferSysOut t s17 sysRes) :
    ∀ x,
      ¬t.ctx.shadowSpan x →
        (∀ a, t.ctx.base.undef a = false) → (ioRetState t sysRes).undef x = false := by
  intro x hx hdef
  have hmin := t.ctx.minAddr
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  have hcalledDef : sysRes.called.undef x = false := by
    by_cases hb : InSpan t.buf.toNat (t.buf.toNat + t.len.toNat) x
    · have hnot : ¬t.ctx.frameSpan x := by
        simp only [StubCtx.frameSpan, InSpan] at hb ⊢
        rcases t.bufOk.2.2 with hz | hlo | hhi <;> omega
      have hu := sys.keptTgt.undef x hnot
      dsimp only at hu
      rw [hu]
      simp only [tTgt]
      split <;>
        first
        | rfl
        | exact hdef x
    · have hu := sys.bufFrame.undef x hb
      dsimp only at hu
      rw [hu]
      exact
        c17.pure.undefPres x (by simp)
          (r016.2.undefPres x hx (r016.1.undefPres x (by simp) (hdef x)))
  have hnotSh : ¬InSpan ((t.ctx.rsp0 - 80).toNat + 8) ((t.ctx.rsp0 - 80).toNat + 40) x := by
    simp only [StubCtx.shadowSpan, InSpan] at hx ⊢
    omega
  refine callS_undefPres hnotSh ?_
  simp only [ioCounted, MachState.stored_undef]
  split <;>
    first
    | rfl
    | exact hcalledDef

/-- Post-syscall frame and byte-count readback properties for the return state `ioRetState t sysRes`
of `ReadFile` or `WriteFile`. -/
private theorem transfer_io_retFrame (t : TransferCtx) {s16 s17 : MachState} (p16 : ArgsPost t s16)
    (c17 : CallThunkOut t.ctx 16 t.fnName 72 s16 s17) {sysRes : TransferSysRes}
    (sys : TransferSysOut t s17 sysRes) :
    MemFrame t.ctx.model (tTgt t.ctx.base sysRes.outcome.mem t.ctx.call.number t.buf t.len)
        (ioRetState t sysRes) t.ctx.frameSpan ∧
      MemFrame t.ctx.model s16 (ioRetState t sysRes)
        (fun a =>
          InSpan (t.ctx.rsp0.toNat - 80) (t.ctx.rsp0.toNat - 28) a ∨
            InSpan t.buf.toNat (t.buf.toNat + t.len.toNat) a) ∧
      (ioRetState t sysRes).loadAt 4 (t.ctx.rsp0.toNat - 32) =
        some (some (BitVec.ofNat 64 (sysRes.event.answer.result % 2 ^ 32))) := by
  have hmin := t.ctx.minAddr
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  have h32 : (t.ctx.rsp0 - 32).toNat = t.ctx.rsp0.toNat - 32 := sub_toNat t.ctx.rsp0 32 (by omega)
  have hfCount :
    MemFrame t.ctx.model sysRes.called (ioCounted t sysRes)
      (InSpan (t.ctx.rsp0.toNat - 32) (t.ctx.rsp0.toNat - 28)) :=
    (MemFrame.of_writeNat (m := t.ctx.model) (src := sysRes.called) (dst := ioCounted t sysRes)
          (addr := (t.ctx.rsp0 - 32).toNat) (count := 4) (val :=
          (BitVec.ofNat 64 sysRes.event.answer.result).toNat) rfl
          (fun a =>
            MachState.stored_undef sysRes.called 4 (t.ctx.rsp0 - 32).toNat
              (BitVec.ofNat 64 sysRes.event.answer.result) a)).weakenSpan
      (by omega) (by omega)
  have hfRet : MemFrame t.ctx.model (ioCounted t sysRes) (ioRetState t sysRes) t.ctx.shadowSpan :=
    (callS_memFrame t.ctx (ioCounted t sysRes) 1 (t.ctx.rsp0 - 72) (t.ctx.pcAddr 17)
          (t.ctx.rsp0 - 80).toNat).weakenSpan
      (by omega) (by omega)
  have hloadCount :
    (ioRetState t sysRes).loadAt 4 (t.ctx.rsp0.toNat - 32) =
      some (some (BitVec.ofNat 64 (sysRes.event.answer.result % 2 ^ 32))) := by
    rw [memFrame_loadAt hfRet fun i hi h => by
        simp only [StubCtx.shadowSpan, InSpan] at h
        omega,
      ← h32]
    have hwc : sysRes.called.mem.writable (t.ctx.rsp0 - 32).toNat 4 = true := by
      rw [h32]
      exact
        t.ctx.writable_of (sys.bufFrame.regions.trans (c17.pure.mem.regions.trans p16.at16.regions))
          (by omega) (by omega)
    simpa [ioCounted, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)] using
      loadAt_stored_same4 sysRes.called (BitVec.ofNat 64 sysRes.event.answer.result) hwc
  refine
    ⟨sys.keptTgt.trans
        ((hfCount.weakenSpan (by omega) (by omega)).trans (hfRet.weakenSpan (by omega) (by omega))),
      ((c17.pure.mem.weakenSpan (lo₂ := t.ctx.rsp0.toNat - 80) (hi₂ := t.ctx.rsp0.toNat - 28)
                (by omega) (by omega)).weaken
            fun _ => Or.inl).trans <|
        (sys.bufFrame.weaken fun _ => Or.inr).trans <|
        ((hfCount.weakenSpan (lo₂ := t.ctx.rsp0.toNat - 80) (hi₂ := t.ctx.rsp0.toNat - 28)
                  (by omega) (by omega)).weaken
              fun _ => Or.inl).trans
          ((hfRet.weakenSpan (lo₂ := t.ctx.rsp0.toNat - 80) (hi₂ := t.ctx.rsp0.toNat - 28)
                (by omega) (by omega)).weaken
            fun _ => Or.inl),
      hloadCount⟩

/-- Executes `call ReadFile` or `call WriteFile` from `s16` to `s18`. -/
private theorem transfer_ioCall (t : TransferCtx) {s9 s16 : MachState}
    (r016 :
      PureRun t.ctx.model (prologueFp t.ctx) 9 t.ctx.base s9 ∧
        PureRun t.ctx.model (argsFp t.ctx) 8 s9 s16)
    (p16 : ArgsPost t s16) : ∃ res : TransferIoOut, IoOut t s16 res := by
  have hmin := t.ctx.minAddr
  obtain ⟨s17, c17⟩ := step_callThunk (off := 72) p16.at16 ⟨t.instrAt 16 rfl, p16.regs.1, by decide⟩
  have hmem017 : MemFrame t.ctx.model t.ctx.base s17 t.ctx.frameSpan :=
    (r016.1.mem.weakenSpan (by omega) (by omega)).trans <|
      (r016.2.mem.weakenSpan (by omega) (by omega)).trans
        (c17.pure.mem.weakenSpan (by omega) (by omega))
  obtain ⟨sysRes, sys⟩ :=
    transfer_systemCall t ⟨c17.pure.world.trans (r016.2.world.trans r016.1.world), hmem017⟩
  obtain ⟨hst, hwin18⟩ := transfer_io_k32 t p16 c17 sys
  obtain ⟨hkeptTgt, hioFrame, hloadCount⟩ := transfer_io_retFrame t p16 c17 sys
  have hrsp18 : (ioRetState t sysRes).regs .rsp = some (t.ctx.rsp0 - 72) := by
    simp [ioRetState, callS, setReg]
  have hsp18 : t.ctx.spWin (ioRetState t sysRes) := t.ctx.spIn_sub (k := 72) (by decide) hrsp18
  refine
    ⟨⟨ioRetState t sysRes, sysRes.outcome, sysRes.event⟩,
      c17.pure.run.trans
        (BoundedRun.single (t.ctx.spIn_sub (k := 80) (by decide) (by simpa using c17.rspEq)) hwin18
          hsp18),
      ⟨sys.exitNone,
        codePlaced_of_kept c17.placed ((memKept_of_sys sys.sysEq).trans (MemKept.of_storeAt hst).1),
        rfl, hsp18, hioFrame.regions.trans p16.at16.regions⟩,
      sys.perform, sys.worldOut, sys.worldCalled, sys.evName, hkeptTgt, hioFrame, hloadCount,
      hrsp18, fun r hr => ?_, transfer_io_undef r016 c17 sys⟩
  dsimp only [ioRetState]
  have hneRax : r ≠ .rax := by
    simp at hr
    exact hr.2.1
  have hneRsp : r ≠ .rsp := by
    simp at hr
    exact hr.2.2
  exact (callS_regs_frame hr).trans ((sys.otherRegs r hneRax).trans (c17.pure.regs r hneRsp))

/-- Runs instructions 19..22, the 4 shadow-space zero stores, via `Hoare.forRange`. -/
private theorem transfer_scrub_loop (t : TransferCtx) :
    StubHoare t.ctx (Footprint.mem t.ctx.shadowSpan) 19 23 4
      (fun s => s.regs .rsp = some (t.ctx.rsp0 - 72) ∧ s.regs .rcx = some 0#64)
      (fun s => ∀ x, t.ctx.shadowSpan x → s.undef x = false) := by
  have hmin := t.ctx.minAddr
  let inv (i : Nat) (s : MachState) : Prop :=
    AtPc t.ctx (19 + i) s ∧
      s.regs .rsp = some (t.ctx.rsp0 - 72) ∧
      s.regs .rcx = some 0#64 ∧
      ∀ x, t.ctx.rsp0.toNat - 72 ≤ x ∧ x < t.ctx.rsp0.toNat - 72 + 8 * i → s.undef x = false
  have hloop :
    Hoare t.ctx.model (Footprint.mem t.ctx.shadowSpan) 4 (fun s => t.ctx.spWin s ∧ inv 0 s)
      (inv 4) :=
    Hoare.forRange (stepLen := 1) 4 fun i hi s hinv => by
      have hiAt :
        t.ctx.instrs[19 + i]? =
          some (.store64 { base := .rsp, disp := ((8 * i : Nat) : Int) } .rcx) := by
        have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl <;> exact t.instrAt _ rfl
      obtain ⟨next, rStep, hnext⟩ :=
        hoare_store64Rsp (k := 72) (disp := 8 * i) hiAt ⟨by decide, by omega⟩ s
          ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩
      have rWeak : PureRun t.ctx.model (Footprint.mem t.ctx.shadowSpan) 1 s next :=
        rStep.weaken
          (Footprint.sub_mem fun _ ha => by
            simp only [Footprint.mem, StubCtx.shadowSpan, InSpan] at ha ⊢
            omega)
      refine
        ⟨next, rWeak, by simpa [Nat.add_assoc] using hnext.1,
          (rWeak.regs .rsp (by simp [Footprint.mem])).trans hinv.2.1,
          (rWeak.regs .rcx (by simp [Footprint.mem])).trans hinv.2.2.1, fun x hx => ?_⟩
      by_cases hcur :
        InSpan (t.ctx.rsp0.toNat - (72 - 8 * i)) (t.ctx.rsp0.toNat - (72 - 8 * i) + 8) x
      · exact hnext.2.2 x hcur
      · exact
          rWeak.undefPres x (by simp [Footprint.mem])
            (hinv.2.2.2 x
              (by
                simp only [InSpan] at hcur
                omega))
  exact
    (hloop.pre fun s ⟨at19, hrsp, hrcx⟩ => ⟨at19.spOk, at19, hrsp, hrcx, fun _ h => by omega⟩).post
      fun s hs =>
      ⟨hs.1, fun x hx =>
        hs.2.2.2 x
          (by
            simp only [StubCtx.shadowSpan, InSpan] at hx
            omega)⟩

/-- Outcome of the 11-step epilogue of `transferInstrs` across instructions 17..27. This is
proof-only evidence. -/
private structure EpilogueOut (t : TransferCtx) (s18 final : MachState) (ev : Event) : Prop where
  /-- 11-step bounded run reaching `final` -/
  run : BoundedRun t.ctx.model 11 s18 final
  /-- memory and undefinedness outside `[rsp0 - 72, rsp0 - 40)` match `s18` -/
  memFrame : MemFrame t.ctx.model s18 final t.ctx.shadowSpan
  /-- world state matches `s18` -/
  world : final.world = s18.world
  /-- exit status matches `s18` -/
  exitStatus : final.exitStatus = s18.exitStatus
  /-- `rip` jumps to `t.retAddr` -/
  rip : final.rip = t.retAddr
  /-- `rsp` advances to `rsp0 + 8` -/
  rspEq : final.regs .rsp = some (t.ctx.rsp0 + 8)
  /-- `rax` holds the low 32 bits of `ev.answer.result` -/
  raxEq : final.regs .rax = some (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32))
  /-- `rbp`, `rbx`, and `r12` regain their entry values -/
  restored :
    final.regs .rbp = some t.rbp0 ∧ final.regs .rbx = some t.rbx0 ∧ final.regs .r12 = some t.r120
  /-- `r13`, `r14`, and `r15` match `s18` -/
  highCallee : ∀ r, r = .r13 ∨ r = .r14 ∨ r = .r15 → final.regs r = s18.regs r
  /-- bytes in the scrubbed shadow space `[rsp0 - 72, rsp0 - 40)` are defined -/
  scrubbed : ∀ x, t.ctx.shadowSpan x → final.undef x = false
  /-- bytes defined in `s18` stay defined in `final` -/
  undefPres : ∀ x, s18.undef x = false → final.undef x = false

/-- Footprint of instructions 23..26 restoring `rsp`, `r12`, `rbx`, and `rbp`. -/
private abbrev popFp : Footprint Reg :=
  ⟨fun r => r = .rsp ∨ r = .r12 ∨ r = .rbx ∨ r = .rbp, fun _ => False, fun _ => False⟩

/-- Precondition of instructions 23..26 restoring saved callee-saved registers. This is proof-only
evidence. -/
private structure PopsPre (t : TransferCtx) (s : MachState) : Prop where
  /-- `rsp` sits at `rsp0 - 72` -/
  rspEq : s.regs .rsp = some (t.ctx.rsp0 - 72)
  /-- saved `r12` reads back from `rsp0 - 24` -/
  savedR12 : s.loadAt 8 (t.ctx.rsp0.toNat - 24) = some (some t.r120)
  /-- saved `rbx` reads back from `rsp0 - 16` -/
  savedRbx : s.loadAt 8 (t.ctx.rsp0.toNat - 16) = some (some t.rbx0)
  /-- saved `rbp` reads back from `rsp0 - 8` -/
  savedRbp : s.loadAt 8 (t.ctx.rsp0.toNat - 8) = some (some t.rbp0)

/-- Runs instructions 23..26 restoring `rsp`, `r12`, `rbx`, and `rbp` under `popFp`. -/
private theorem transfer_epilogue_pops (t : TransferCtx) :
    StubHoare t.ctx popFp 23 27 4 (PopsPre t)
      (fun s =>
        s.regs .rsp = some t.ctx.rsp0 ∧
          s.regs .rbp = some t.rbp0 ∧ s.regs .rbx = some t.rbx0 ∧ s.regs .r12 = some t.r120) := by
  intro s23 ⟨at23, pre⟩
  have hmin := t.ctx.minAddr
  obtain ⟨s24, r23, h24⟩ :=
    hoare_adjRsp (curOff := 72) (nextOff := 24)
      ⟨t.instrAt 23 rfl, congrArg some (bv_sub_add t.ctx.rsp0 72 48 (by decide) (by omega)), by
        decide⟩
      s23 ⟨at23, pre.rspEq⟩
  obtain ⟨s25, r24, h25⟩ :=
    hoare_pop (k := 24) (t.instrAt 24 rfl) ⟨by decide, by decide, by decide⟩ s24
      ⟨h24.1, h24.2, (memFrame_loadAt r23.mem fun _ _ h => h).trans pre.savedR12⟩
  have hm2325 : MemFrame t.ctx.model s23 s25 (fun _ => False) := r23.mem.trans r24.mem
  obtain ⟨s26, r25, h26⟩ :=
    hoare_pop (k := 16) (t.instrAt 25 rfl) ⟨by decide, by decide, by decide⟩ s25
      ⟨h25.1, h25.2.1, (memFrame_loadAt hm2325 fun _ _ h => h).trans pre.savedRbx⟩
  have hm2326 : MemFrame t.ctx.model s23 s26 (fun _ => False) := hm2325.trans r25.mem
  obtain ⟨s27, r26, h27⟩ :=
    hoare_pop (k := 8) (t.instrAt 26 rfl) ⟨by decide, by decide, by decide⟩ s26
      ⟨h26.1, h26.2.1, (memFrame_loadAt hm2326 fun _ _ h => h).trans pre.savedRbp⟩
  have r2327 : PureRun t.ctx.model popFp 4 s23 s27 :=
    (((r23.weaken (fp₂ := popFp) (Footprint.sub_reg (by simp))).seqSame
              (r24.weaken
                ⟨fun _ h => by rcases h with rfl | rfl <;> simp, fun _ h => h, fun _ h =>
                  h⟩)).seqSame
          (r25.weaken
            ⟨fun _ h => by rcases h with rfl | rfl <;> simp, fun _ h => h, fun _ h => h⟩)).seqSame
      (r26.weaken ⟨fun _ h => by rcases h with rfl | rfl <;> simp, fun _ h => h, fun _ h => h⟩)
  exact
    ⟨s27, r2327, h27.1, by simpa [BitVec.sub_zero] using h27.2.1, h27.2.2,
      (r26.regs .rbx (by simp)).trans h26.2.2,
      (r26.regs .r12 (by simp)).trans ((r25.regs .r12 (by simp)).trans h25.2.2)⟩

/-- Footprint of instructions 17..22 loading the byte count and zeroing the shadow space. -/
private abbrev scrubFp (c : StubCtx) : Footprint Reg :=
  ⟨fun r => r = .rax ∨ r = .rcx, c.shadowSpan, fun _ => False⟩

/-- Runs instructions 17..22 loading the byte count and zeroing the shadow space. -/
private theorem transfer_epilogue_scrub (t : TransferCtx) {cnt : BitVec 64} :
    StubHoare t.ctx (scrubFp t.ctx) 17 23 6
      (fun s =>
        s.regs .rsp = some (t.ctx.rsp0 - 72) ∧ s.loadAt 4 (t.ctx.rsp0.toNat - 32) = some (some cnt))
      (fun s =>
        s.regs .rsp = some (t.ctx.rsp0 - 72) ∧
          s.regs .rax = some cnt ∧ ∀ x, t.ctx.shadowSpan x → s.undef x = false) := by
  have s17 :=
    (hoare_load32Rsp (c := t.ctx) (k := 72) (disp := 40) (val := cnt) (t.instrAt 17 rfl)
          ⟨by decide, by decide, by decide⟩).lift
      (fp₂ := scrubFp t.ctx) (F := fun s => s.regs .rsp = some (t.ctx.rsp0 - 72))
      ⟨Footprint.sub_reg (by simp), fun _ _ r h => (r.regs .rsp (by simp [Footprint.reg])).trans h⟩
  have s18 :=
    (hoare_movRI (c := t.ctx) (t.instrAt 18 rfl) (by decide)).lift (fp₂ := scrubFp t.ctx) (F :=
      fun s => s.regs .rsp = some (t.ctx.rsp0 - 72) ∧ s.regs .rax = some cnt)
      ⟨Footprint.sub_reg (by simp), fun _ _ r ⟨h1, h2⟩ =>
        ⟨(r.regs .rsp (by simp [Footprint.reg])).trans h1,
          (r.regs .rax (by simp [Footprint.reg])).trans h2⟩⟩
  have s19 :=
    (transfer_scrub_loop t).lift (fp₂ := scrubFp t.ctx) (F := fun s =>
      s.regs .rsp = some (t.ctx.rsp0 - 72) ∧ s.regs .rax = some cnt)
      ⟨Footprint.sub_mem fun _ h => h, fun _ _ r ⟨h1, h2⟩ =>
        ⟨(r.regs .rsp (by simp [Footprint.mem])).trans h1,
          (r.regs .rax (by simp [Footprint.mem])).trans h2⟩⟩
  exact
    (((s17.pre fun _ h => ⟨h.1, ⟨h.2.1, h.2.2⟩, h.2.1⟩).post fun _ h =>
              ⟨h.1, trivial, h.2.2, h.2.1⟩).seq
          (s18.post fun _ h => ⟨h.1, ⟨h.2.2.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩)).seq
      (s19.post fun _ h => ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩)

/-- Runs the 11-step epilogue of `transferInstrs` across instructions 17..27. -/
private theorem transfer_epilogue (t : TransferCtx) {s9 s16 : MachState} {ioRes : TransferIoOut}
    (hprev :
      PureRun t.ctx.model (prologueFp t.ctx) 9 t.ctx.base s9 ∧
        ProloguePost t s9 ∧ PureRun t.ctx.model (argsFp t.ctx) 8 s9 s16)
    (hio : IoOut t s16 ioRes) : ∃ final, EpilogueOut t ioRes.final final ioRes.event := by
  have hmin := t.ctx.minAddr
  let cnt := BitVec.ofNat 64 (ioRes.event.answer.result % 2 ^ 32)
  obtain ⟨s23, r1723, h23⟩ :=
    transfer_epilogue_scrub t (cnt := cnt) ioRes.final ⟨hio.at17, hio.rspEq, hio.loadCount⟩
  have hload9 :
    ∀ a,
      t.ctx.rsp0.toNat - 24 ≤ a → a + 8 ≤ t.ctx.rsp0.toNat + 8 → s23.loadAt 8 a = s9.loadAt 8 a :=
    fun a hlo hhi =>
    (memFrame_loadAt r1723.mem fun i hi h => by
          simp only [StubCtx.shadowSpan, InSpan] at h
          omega).trans <|
      (memFrame_loadAt hio.ioFrame fun i hi h => by
            rcases h with h | h <;> simp only [InSpan] at h
            · omega
            · rcases t.bufOk.2.2 with hz | h1 | h2 <;> omega).trans
        (memFrame_loadAt hprev.2.2.mem fun i hi h => by
          simp only [InSpan] at h
          omega)
  obtain ⟨s27, r2327, h27⟩ :=
    transfer_epilogue_pops t s23
      ⟨h23.1,
        { rspEq := h23.2.1
          savedR12 :=
            (hload9 (t.ctx.rsp0.toNat - 24) (by omega) (by omega)).trans hprev.2.1.saved.2.2
          savedRbx :=
            (hload9 (t.ctx.rsp0.toNat - 16) (by omega) (by omega)).trans hprev.2.1.saved.2.1
          savedRbp :=
            (hload9 (t.ctx.rsp0.toNat - 8) (by omega) (by omega)).trans hprev.2.1.saved.1 }⟩
  have hret27 : s27.loadAt 8 t.ctx.rsp0.toNat = some (some t.retAddr) :=
    (memFrame_loadAt r2327.mem fun _ _ h => h).trans <|
      (hload9 t.ctx.rsp0.toNat (by omega) (by omega)).trans <|
      (memFrame_loadAt hprev.1.mem fun i hi h => by
            simp only [InSpan] at h
            omega).trans
        t.entryOk.2.2.2
  have hret := step_ret h27.1 ⟨t.instrAt 27 rfl, h27.2.1, hret27, t.entryOk.2.2.1⟩
  let final : MachState := { s27.setReg .rsp (t.ctx.rsp0 + 8) with rip := t.retAddr }
  have hfAll : MemFrame t.ctx.model ioRes.final final t.ctx.shadowSpan :=
    r1723.mem.trans
      ⟨r2327.mem.regions, fun a _ => r2327.mem.bytes a id, fun a _ => r2327.mem.undef a id⟩
  have hrax27 : s27.regs .rax = some cnt := (r2327.regs .rax (by simp)).trans h23.2.2.1
  refine
    ⟨final, (r1723.run.trans r2327.run).trans hret, hfAll, r2327.world.trans r1723.world,
      r2327.exitStatus.trans r1723.exitStatus, rfl, by simp [final, setReg], by
      simp [final, setReg, hrax27, cnt],
      ⟨by simp [final, setReg, h27.2.2.1], by simp [final, setReg, h27.2.2.2.1], by
        simp [final, setReg, h27.2.2.2.2]⟩,
      fun r hr => ?_, fun x hx => (r2327.mem.undef x fun h => h).trans (h23.2.2.2 x hx), fun x hx =>
      (r2327.mem.undef x fun h => h).trans (r1723.undefPres x (by simp) hx)⟩
  rcases hr with rfl | rfl | rfl <;>
    exact
      (by simp [final, setReg] : final.regs _ = s27.regs _).trans
        ((r2327.regs _ (by simp)).trans (r1723.regs _ (by simp)))

/-- Builds a `TransferCtx` from `RuntimeRealiseReq` for `ReadFile` or `WriteFile`. -/
private theorem TransferCtx.ofReq {call : RuntimeCall} {cEntries : List CEntry} {tf : String}
    (req : RuntimeRealiseReq call cEntries)
    (htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")) :
    Nonempty { t : TransferCtx // t.ctx.call = call ∧ t.ctx.cEntries = cEntries } := by
  have hne60 : call.number ≠ 60 := by rcases htf with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨⟨eb, rfl, rfl⟩⟩ := EntryBundle.ofReq req
  have hinstrs : eb.ctx.instrs = transferInstrs tf := by
    rcases eb.instrsSpec with ⟨h0, hi⟩ | ⟨h1, hi⟩ | ⟨h60, _⟩ <;>
      rcases htf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      first
      | exact hi
      | omega
  obtain ⟨tw, targs⟩ := req.entered.args.transfer hne60
  have hap :
    tw.length.toNat = 0 ∨
      tw.buf.toNat + tw.length.toNat ≤ eb.ctx.rsp0.toNat - 128 ∨
      eb.ctx.rsp0.toNat + 8 ≤ tw.buf.toNat :=
    if hz : tw.length.toNat = 0 then Or.inl hz
    else Or.inr (targs.disjoint eb.ctx.rsp0 eb.rspEq (Nat.pos_of_ne_zero hz))
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (req.entered.saved .rbp (by simp))
  obtain ⟨rbx0, hrbx0⟩ :=
    Option.isSome_iff_exists.mp (req.entered.saved .rbx (by simp [calleeSaved]))
  obtain ⟨r120, hr120⟩ :=
    Option.isSome_iff_exists.mp (req.entered.saved .r12 (by simp [calleeSaved]))
  have hlen3 : eb.ctx.loaded.stdHandles.length = 3 := req.entered.handles.lengthEq
  have hfdLt := targs.fdLt
  let h := BitVec.ofNat 64 eb.ctx.loaded.stdHandles[tw.fd.toNat]
  have hhN : h.toNat = eb.ctx.loaded.stdHandles[tw.fd.toNat] := by
    have hlt : eb.ctx.loaded.stdHandles[tw.fd.toNat] < 2 ^ 64 :=
      req.entered.handles.lt64 _
        (List.getElem_mem (l := eb.ctx.loaded.stdHandles) (n := tw.fd.toNat) (by omega))
    simp [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨⟨{
          ctx := eb.ctx, fnName := tf, fd := tw.fd, buf := tw.buf, len := tw.length
          rbp0, rbx0, r120, retAddr := eb.retAddr, handleWord := h, fnMatches := htf
          instrsEq := hinstrs
          entryOk := ⟨eb.at0, eb.rspEq, eb.maxAddr, eb.retLoaded⟩
          argsOk := ⟨targs.fdEq, hfdLt, targs.bufEq, targs.lenEq, targs.lenLt⟩
          bufOk := ⟨targs.readWritable, targs.writeReadable, hap⟩
          savedOk := ⟨hrbp0, hrbx0, hr120⟩
          handleOk :=
            ⟨by
              rw [hhN]
              exact List.getElem?_eq_getElem (by omega), by
              rw [hhN]
              exact
                list_idxOf?_getElem eb.ctx.loaded.stdHandles tw.fd.toNat req.entered.handles.nodup
                  (by omega)⟩ },
        rfl, rfl⟩⟩

/-- Return-state and callee-saved register postconditions for `__mp_read` and `__mp_write`. -/
private theorem transfer_finish (t : TransferCtx) {s9 s16 final : MachState} {ioRes : TransferIoOut}
    (hprev :
      PureRun t.ctx.model (prologueFp t.ctx) 9 t.ctx.base s9 ∧
        PureRun t.ctx.model (argsFp t.ctx) 8 s9 s16 ∧ IoOut t s16 ioRes)
    (hep : EpilogueOut t ioRes.final final ioRes.event) :
    final.exitStatus = none ∧
      t.ctx.base.loadAt 8 ((t.ctx.base.regs .rsp).getD 0).toNat = some (some final.rip) ∧
      final.regs .rsp = (t.ctx.base.regs .rsp).map (· + 8) ∧
      (ioRes.event.answer.result < 2 ^ 32 →
        final.regs .rax = some (BitVec.ofNat 64 ioRes.event.answer.result)) ∧
      ∀ reg ∈ Reg.rbp :: calleeSaved, final.regs reg = t.ctx.base.regs reg := by
  have hrG : ((t.ctx.base.regs .rsp).getD 0).toNat = t.ctx.rsp0.toNat := by simp [t.entryOk.2.1]
  refine ⟨hep.exitStatus.trans hprev.2.2.at17.running, ?_, ?_, ?_, fun reg hreg => ?_⟩
  · rw [hrG, hep.rip]
    exact t.entryOk.2.2.2
  · simp [t.entryOk.2.1, hep.rspEq]
  · intro hsmall
    rw [hep.raxEq]
    simp [Nat.mod_eq_of_lt hsmall]
  · rcases
      (by
        revert reg hreg
        decide : reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ (reg = .r13 ∨ reg = .r14 ∨ reg = .r15)) with
      rfl | rfl | rfl | hr
    · rw [hep.restored.1, t.savedOk.1]
    · rw [hep.restored.2.1, t.savedOk.2.1]
    · rw [hep.restored.2.2, t.savedOk.2.2]
    · rw [hep.highCallee reg hr]
      rcases hr with rfl | rfl | rfl <;>
        exact
          (hprev.2.2.otherRegs _ (by decide)).trans
            ((hprev.2.1.regs _ (by simp [win64Volatile])).trans (hprev.1.regs _ (by simp)))

/-- `__mp_read` and `__mp_write` satisfy `RuntimeCall.Realised`. -/
private theorem transfer_realises {call : RuntimeCall} {cEntries : List CEntry} {tf : String}
    (req : RuntimeRealiseReq call cEntries)
    (htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")) :
    ∃ res : RuntimeCall.RealisedOut,
      windowsRun (withC call.env cEntries) call.loaded res.steps call.state = some res.final ∧
        RuntimeCall.Realised
          ⟨call.number, withC call.env cEntries, call.loaded, call.placement, call.state⟩ res.steps
          res.final res.outcome res.event := by
  obtain ⟨⟨t, rfl, rfl⟩⟩ := TransferCtx.ofReq req htf
  obtain ⟨s9, r09, p9⟩ := transfer_prologue t
  obtain ⟨s16, r916, p16⟩ := transfer_getStd_and_args t p9
  obtain ⟨ioRes, hio⟩ := transfer_ioCall t ⟨r09, r916⟩ p16
  obtain ⟨final, hep⟩ := transfer_epilogue t ⟨r09, p9, r916⟩ hio
  have hmin := t.ctx.minAddr
  have hne60 : t.ctx.call.number ≠ 60 := by rcases t.fnMatches with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
  have hrun30 : BoundedRun t.ctx.model 30 t.ctx.base final :=
    ((r09.run.trans r916.run).trans hio.run).trans hep.run
  have hrunW : windowsRun t.ctx.env t.ctx.loaded 30 t.ctx.base = some final := by
    rw [windowsRun_eq_runSteps]
    exact hrun30.ran
  have hrG : ((t.ctx.base.regs .rsp).getD 0).toNat = t.ctx.rsp0.toNat := by simp [t.entryOk.2.1]
  have hfinalFrame :
    MemFrame t.ctx.model (tTgt t.ctx.base ioRes.outcome.mem t.ctx.call.number t.buf t.len) final
      t.ctx.frameSpan :=
    hio.keptTgt.trans (hep.memFrame.weakenSpan (by omega) (by omega))
  refine
    ⟨⟨30, final, ioRes.outcome, ioRes.event⟩, hrunW, Nat.le_refl _, fun k mid hk hr' => ?_, ?_,
      hio.worldOut, hep.world.trans hio.worldFinal, hio.evName,
      hep.memFrame.regions.trans hio.at17.regions, fun a ha' => ?_, fun a ha' => ?_, fun _ hdef a =>
      ?_, ?_⟩
  · rw [hrG]
    rw [windowsRun_eq_runSteps] at hr'
    exact hrun30.safeAt k mid hk hr'
  · simpa [hne60, t.argsOk.1, t.argsOk.2.2.1, t.argsOk.2.2.2.1] using hio.perform
  · rw [hrG] at ha'
    simpa [tTgt] using
      hfinalFrame.bytes a
        (by
          simp only [StubCtx.frameSpan, InSpan]
          omega)
  · rw [hrG] at ha'
    simpa [tTgt, t.argsOk.2.2.1, t.argsOk.2.2.2.1] using
      hfinalFrame.undef a
        (by
          simp only [StubCtx.frameSpan, InSpan]
          omega)
  · by_cases hsh : t.ctx.shadowSpan a
    · exact hep.scrubbed a hsh
    · exact hep.undefPres a (hio.undefOutside a hsh hdef)
  · simp only [hne60, ↓reduceIte]
    exact transfer_finish t ⟨r09, r916, hio⟩ hep

/-! ## Public runtime soundness theorems -/

/-- Every runtime call realises its system call within 30 steps even when `env.cEntries` is
non-empty, provided no C entry sits at any kernel32 thunk address the runtime stub calls. -/
public theorem runtimeCall_realises_c (call : RuntimeCall)
    (entered : RuntimeCall.Entered { call with env := { call.env with cEntries := [] } })
    (hnoC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          call.env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none) :
    ∃ res : RuntimeCall.RealisedOut,
      windowsRun call.env call.loaded res.steps call.state = some res.final ∧
        RuntimeCall.Realised call res.steps res.final res.outcome res.event := by
  let call0 : RuntimeCall := { call with env := { call.env with cEntries := [] } }
  have hwithC : withC call0.env call.env.cEntries = call.env := rfl
  have hcallEq :
    RuntimeCall.mk call0.number (withC call0.env call.env.cEntries) call0.loaded call0.placement
        call0.state =
      call :=
    rfl
  obtain ⟨_, hcode⟩ := entered.code
  have hspec := runtimeFns_spec hcode.service hcode.runtimeFn
  rcases hspec with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h60, _, _⟩
  · simpa [hwithC, hcallEq, call0] using
      transfer_realises (call := call0) (cEntries := call.env.cEntries) (tf := "ReadFile")
        ⟨entered, hnoC⟩ (Or.inl ⟨h0, rfl⟩)
  · simpa [hwithC, hcallEq, call0] using
      transfer_realises (call := call0) (cEntries := call.env.cEntries) (tf := "WriteFile")
        ⟨entered, hnoC⟩ (Or.inr ⟨h1, rfl⟩)
  · simpa [hwithC, hcallEq, call0] using exit_realises call0 call.env.cEntries ⟨entered, hnoC⟩ h60

/-- Every runtime call realises its system call within 30 steps, keeping `rsp` within the frame
and preserving memory outside `[rsp₀ - 128, rsp₀)`. -/
public theorem runtimeCall_realises (call : RuntimeCall) (entered : call.Entered) :
    ∃ res : RuntimeCall.RealisedOut,
      windowsRun call.env call.loaded res.steps call.state = some res.final ∧
        RuntimeCall.Realised call res.steps res.final res.outcome res.event := by
  have hno : call.env.cEntries = [] := entered.machine.noC
  have henvEq : { call.env with cEntries := [] } = call.env := by rw [← hno]
  have hcallEq : { call with env := { call.env with cEntries := [] } } = call := by rw [henvEq]
  exact runtimeCall_realises_c call (by rwa [hcallEq]) (fun _ _ _ => by simp [hno])

/-- Every entry into `__mp_read`, `__mp_write`, or `__mp_exit` satisfies
`RuntimeCall.Statement`. -/
public theorem runtimeCall_holds : RuntimeCall.Statement := by
  intro call entered
  obtain ⟨res, hrun, hr⟩ := runtimeCall_realises call entered
  refine
    ⟨res.steps, res.final, hrun, res.event, hr.finalWorld.trans hr.outcomeWorld, hr.eventName, ?_⟩
  by_cases h60 : call.number = 60
  · exact Or.inl (by simpa [h60] using hr.finish)
  · exact Or.inr (by simpa [h60] using hr.finish)

end Millipede.X64
