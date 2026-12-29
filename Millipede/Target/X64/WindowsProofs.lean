module

public import Millipede.Target.X64.Windows
public import Millipede.Target.X64.AsmRuns
public import Millipede.Target.X64.MachLemmas
public import Millipede.Target.X64.LinkFacts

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

/-! ## Memory, register, and address helpers -/

/-- The stack pointer stays inside `[r - 128, r + 8]`. -/
private abbrev SpWin (r : BitVec 64) (s : MachState) : Prop :=
  target.SpIn (r.toNat - 128) (r.toNat + 8) s

/-- Evidence that memory regions, bytes outside `[lo, hi)`, and undefinedness outside `[lo, hi)`
agree between `b` and `m`. This is proof-only evidence. -/
private structure Kept (b m : MachState) (lo hi : Nat) : Prop where
  /-- memory regions are identical -/
  regions : m.mem.regions = b.mem.regions
  /-- memory bytes outside `[lo, hi)` are identical -/
  bytes : ∀ a, a < lo ∨ hi ≤ a → m.mem.bytes a = b.mem.bytes a
  /-- undefinedness marks outside `[lo, hi)` are identical -/
  undef : ∀ a, a < lo ∨ hi ≤ a → m.undef a = b.undef a

/-- Every state agrees with itself outside any interval. -/
private theorem Kept.refl (s : MachState) (lo hi : Nat) : Kept s s lo hi :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `Kept` is transitive across sequential state transitions on the same interval. -/
private theorem Kept.trans {a b c : MachState} {lo hi : Nat} (h1 : Kept a b lo hi)
    (h2 : Kept b c lo hi) : Kept a c lo hi :=
  ⟨h2.regions.trans h1.regions, fun _ h => (h2.bytes _ h).trans (h1.bytes _ h), fun _ h =>
    (h2.undef _ h).trans (h1.undef _ h)⟩

/-- `Kept` widens to any enclosing modified interval `[lo', hi']`. -/
private theorem Kept.widen {b m : MachState} {lo hi lo' hi' : Nat} (h : Kept b m lo hi)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : Kept b m lo' hi' :=
  ⟨h.regions, fun _ _ => h.bytes _ (by omega), fun _ _ => h.undef _ (by omega)⟩

/-- `Kept` widens its upper bound from `hi` to `hi'`. -/
private theorem Kept.widenHi {b m : MachState} {lo hi hi' : Nat} (h : Kept b m lo hi)
    (hhi : hi ≤ hi') : Kept b m lo hi' :=
  h.widen (Nat.le_refl _) hhi

/-- Writability is preserved by `Kept`. -/
private theorem Kept.writable {b m : MachState} {lo hi a c : Nat} (h : Kept b m lo hi)
    (hw : b.mem.writable a c = true) : m.mem.writable a c = true := by
  rw [(access_of_regions h.regions a c).2]
  exact hw

/-- A `loadAt` disjoint from `[lo, hi)` returns the same word across `Kept`. -/
private theorem Kept.loadAt_apart {b m : MachState} {lo hi c a : Nat} (h : Kept b m lo hi)
    (ha : a + c ≤ lo ∨ hi ≤ a) : m.loadAt c a = b.loadAt c a :=
  MachState.loadAt_congr h.regions (fun _ _ => h.bytes _ (by omega))
    (fun _ _ => h.undef _ (by omega))

/-- Equality of memory and undefinedness lifts a `loadAt` result from `s` to `t`. -/
private theorem loadAt_eq_of {s t : MachState} {k a : Nat} {v : BitVec 64} (hm : t.mem = s.mem)
    (hu : t.undef = s.undef) (h : s.loadAt k a = some (some v)) : t.loadAt k a = some (some v) :=
  (MachState.loadAt_congr (by rw [hm]) (fun _ _ => by rw [hm]) (fun _ _ => by rw [hu])).trans h

/-- Evidence that `t` updates `b` by storing `c` bytes of `v` inside `[lo, hi)`. This is
proof-only evidence. -/
private structure StoredInRange (b t : MachState) (c a lo hi : Nat) (v : BitVec 64) : Prop where
  /-- memory equals `b.mem.writeNat a c v.toNat` -/
  memEq : t.mem = b.mem.writeNat a c v.toNat
  /-- undefinedness equals `(b.stored c a v).undef` -/
  undefEq : t.undef = (b.stored c a v).undef
  /-- the written range starts at or above `lo` -/
  loLe : lo ≤ a
  /-- the written range ends at or below `hi` -/
  hiLe : a + c ≤ hi

/-- A store of `c` bytes inside `[lo, hi)` satisfies `Kept b t lo hi`. -/
private theorem Kept.of_stored {b t : MachState} {c a lo hi : Nat} {v : BitVec 64}
    (h : StoredInRange b t c a lo hi v) : Kept b t lo hi :=
  ⟨by
    rw [h.memEq]
    rfl, fun _ _ => by
    rw [h.memEq]
    exact
      SelTarget.writeNat_bytes_apart _ _
        (by
          have := h.loLe
          have := h.hiLe
          omega),
    fun x _ => by
    rw [h.undefEq, MachState.stored_undef]
    have := h.loLe
    have := h.hiLe
    simp [show ¬(a ≤ x ∧ x < a + c) by omega]⟩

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

/-- Subtracting 8 from `rsp0 - off` matches `rsp0 - (off + 8)` and preserves writability. -/
private theorem sub8_facts {s : MachState} {rsp0 : BitVec 64} {off : Nat} (hm : 128 ≤ rsp0.toNat)
    (ho : off + 8 ≤ 128) (hw : s.mem.writable (rsp0.toNat - (off + 8)) 8 = true) :
    rsp0 - BitVec.ofNat 64 off - 8 = rsp0 - BitVec.ofNat 64 (off + 8) ∧
      (rsp0 - BitVec.ofNat 64 off - 8).toNat = rsp0.toNat - (off + 8) ∧
      s.mem.writable (rsp0 - BitVec.ofNat 64 off - 8).toNat 8 = true := by
  have hs : rsp0 - BitVec.ofNat 64 off - 8 = rsp0 - BitVec.ofNat 64 (off + 8) :=
    bv_sub_sub rsp0 off 8 (by omega) (by omega)
  have hn : (rsp0 - BitVec.ofNat 64 off - 8).toNat = rsp0.toNat - (off + 8) := by
    rw [hs]
    exact sub_toNat rsp0 (off + 8) (by omega)
  exact
    ⟨hs, hn, by
      rw [hn]
      exact hw⟩

/-- Machine state returned by a Win64 kernel32 call with return value `rx`, restored `rs`, return
address `rp`, and clobbered shadow space `[sh + 8, sh + 40)`. -/
private def callS (s : MachState) (rx rs rp : BitVec 64) (sh : Nat) : MachState :=
  { ((s.forgetRegs win64Volatile).setReg .rax rx).setReg .rsp rs with
    rip := rp, flags := Flags.undefined, undef := (s.markBytes (sh + 8) 32 true).undef }

/-- Evidence that register `r` is non-volatile and neither `rax` nor `rsp`. This is proof-only
evidence. -/
private structure CallSKeptReg (r : Reg) : Prop where
  /-- `r` is not a Win64 volatile register -/
  nonVol : r ∉ win64Volatile
  /-- `r` is not `rax` -/
  neRax : r ≠ .rax
  /-- `r` is not `rsp` -/
  neRsp : r ≠ .rsp

/-- A non-volatile register other than `rax` and `rsp` is preserved by `callS`. -/
private theorem callS_regs_ne {s : MachState} {rx rs rp : BitVec 64} {sh : Nat} {r : Reg}
    (h : CallSKeptReg r) : (callS s rx rs rp sh).regs r = s.regs r := by
  simp [callS, setReg, MachState.forgetRegs, h.nonVol, h.neRax, h.neRsp]

/-- Evidence that the 32-byte Win64 shadow space `[sh + 8, sh + 40)` lies inside `[lo, hi)`. This
is proof-only evidence. -/
private structure ShadowInRange (sh lo hi : Nat) : Prop where
  /-- shadow space starts at or above `lo` -/
  loLe : lo ≤ sh + 8
  /-- shadow space ends at or below `hi` -/
  hiLe : sh + 40 ≤ hi

/-- Definedness outside `[lo, hi)` is preserved by `callS` when the shadow space lies inside
`[lo, hi)`. -/
private theorem callS_undef {s : MachState} {rx rs rp : BitVec 64} {sh lo hi : Nat}
    (hbounds : ShadowInRange sh lo hi) (h : ∀ x, x < lo ∨ hi ≤ x → s.undef x = false) :
    ∀ x, x < lo ∨ hi ≤ x → (callS s rx rs rp sh).undef x = false := by
  intro x hx
  have hlo := hbounds.loLe
  have hhi := hbounds.hiLe
  simp only [callS, markBytes]
  split <;>
    first
    | omega
    | exact h x hx

/-- Storing bytes never marks a previously defined byte as undefined. -/
private theorem stored_undef {s : MachState} {k a : Nat} {v : BitVec 64} {P : Nat → Prop}
    (h : ∀ x, P x → s.undef x = false) : ∀ x, P x → (s.stored k a v).undef x = false := by
  intro x hx
  simp only [MachState.stored, markBytes]
  split <;>
    first
    | rfl
    | exact h x hx

/-- `callS` only modifies undefinedness inside its 32-byte shadow space `[sh + 8, sh + 40)`. -/
private theorem Kept.of_callS {s : MachState} {rx rs rp : BitVec 64} {sh lo hi : Nat}
    (hlo : lo ≤ sh + 8) (hhi : sh + 40 ≤ hi) : Kept s (callS s rx rs rp sh) lo hi :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => by
    simp [callS, markBytes]
    omega⟩

/-! ## Execution on `windowsStep` and `windowsRun` -/

/-- Bundled execution context for stepping a placed Windows runtime stub. This is a mix: the
environment, loaded program, placement, entry state, and assembled code are data, and the
remaining fields are proofs. -/
private structure RunCtx where
  /-- x86-64 machine environment -/
  env : MachEnv
  /-- loaded PE executable state -/
  loaded : Loader.Loaded
  /-- placement of the runtime stub -/
  placement : Placement
  /-- entry machine state at the stub start -/
  base : MachState
  /-- stub instructions before assembly -/
  instrs : List Instr
  /-- assembled stub output -/
  asm : AsmOut
  /-- patched stub bytes -/
  bytes : List UInt8
  /-- `assemble` produced `asm` from `instrs` -/
  assembled : assemble instrs = .ok asm
  /-- `asm` satisfies `AsmOut.Layout` for `instrs` -/
  layout : asm.Layout instrs
  /-- `patchedBytes` produced `bytes` from `asm` -/
  patched : patchedBytes placement asm = some bytes
  /-- the placed stub bytes do not wrap 64-bit addresses -/
  noWrap : placement.codeBase + bytes.length < 2 ^ 64
  /-- no loaded PE import thunk overlaps the stub bytes -/
  noImport :
    ∀ off < bytes.length,
      loaded.imports.find?
          (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 (placement.codeBase + off)) =
        none
  /-- no C entry sits at any symbol resolved by `placement` -/
  noC :
    ∀ sym addr,
      placement.symbolAddr sym = some addr →
        env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none
  /-- the environment runs `SyscallSpec.linux` -/
  syscalls : env.syscalls = SyscallSpec.linux

/-- Multi-step execution under `c.env` and `c.loaded`. -/
private abbrev RunCtx.run (c : RunCtx) :=
  windowsRun c.env c.loaded

/-- Single-step execution under `c.env` and `c.loaded`. -/
private abbrev RunCtx.step (c : RunCtx) :=
  windowsStep c.env c.loaded

/-- Byte address of instruction `pc` in `c`. -/
private abbrev RunCtx.pcAddr (c : RunCtx) (pc : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (c.placement.codeBase + c.asm.offsets.getD pc 0)

/-- The `PatchedCode` view of `c`. -/
private abbrev RunCtx.code (c : RunCtx) : PatchedCode :=
  ⟨c.placement, c.instrs, c.asm, c.bytes⟩

/-- Validity of `c.code`. -/
private theorem RunCtx.valid (c : RunCtx) : c.code.Valid :=
  ⟨c.layout, c.patched⟩

/-- Machine state `mid` with `rip` advanced to instruction `pc + 1` of `c`. -/
private abbrev nx (c : RunCtx) (pc : Nat) (mid : MachState) : MachState :=
  { mid with rip := c.pcAddr (pc + 1) }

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

/-- Any non-label instruction at index `pc` starts strictly before `ctx.bytes.length`. -/
private theorem RunCtx.offset_lt (ctx : RunCtx) {pc : Nat} {instr : Instr}
    (hget : ctx.instrs[pc]? = some instr) (hnl : ∀ l, instr ≠ .label l) :
    ctx.asm.offsets.getD pc 0 < ctx.bytes.length := by
  have hok := ctx.layout.instrOk pc instr hget
  unfold AsmOut.instrOk at hok
  split at hok
  · exact absurd rfl (hnl _)
  (split at hok <;> try cases hok)
  (split at hok <;> try cases hok)
  rename_i enc henc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hpos := enc_pos henc
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hle := ctx.layout.le_length (pc + 1) (by omega)
  have hlen :=
    (patched_keeps ctx.valid ctx.asm.bytes.length fun _ hr => .inr (ctx.layout.reloc_fit _ hr)).1
  change ctx.bytes.length = ctx.asm.bytes.length at hlen
  omega

/-- `windowsRun` splits additively across step counts. -/
private theorem windowsRun_add (env : MachEnv) (ld : Loader.Loaded) (s1 s2 : Nat) (s : MachState) :
    windowsRun env ld (s1 + s2) s = (windowsRun env ld s1 s).bind (windowsRun env ld s2) := by
  induction s1 generalizing s with
  | zero => simp [windowsRun]
  | succ s1 ih =>
    rw [Nat.succ_add]
    simp only [windowsRun, Option.bind_eq_bind]
    cases windowsStep env ld s <;> simp [ih]

/-- Point along a Windows stub execution trace. This is data. -/
private structure TracePt where
  /-- execution context for the runtime stub -/
  ctx : RunCtx
  /-- entry stack pointer word -/
  rsp0 : BitVec 64
  /-- current instruction index in `ctx.instrs` -/
  pc : Nat
  /-- number of Windows steps taken from `ctx.base` -/
  steps : Nat
  /-- current machine state -/
  state : MachState

/-- `TracePt.next` advances a `TracePt` by one instruction and one Windows step to `s`. -/
private abbrev TracePt.next (pt : TracePt) (s : MachState) : TracePt :=
  { pt with
    pc := pt.pc + 1, steps := pt.steps + 1, state := s }

/-- Evidence that `pt.ctx.base` reaches running state `pt.state` at instruction `pt.pc` in
`pt.steps` Windows steps, keeping the stub placed and `rsp` inside `SpWin pt.rsp0`. This is
proof-only evidence. -/
private structure Trace (pt : TracePt) : Prop where
  /-- `pt.steps` steps of `windowsRun` reach `pt.state` -/
  run : pt.ctx.run pt.steps pt.ctx.base = some pt.state
  /-- the process has not exited -/
  running : pt.state.exitStatus = none
  /-- the stub bytes remain placed in `pt.state.mem` -/
  placed : CodePlaced pt.ctx.env pt.state.mem pt.ctx.placement pt.ctx.bytes
  /-- `rip` points to instruction `pt.pc` -/
  ripEq : pt.state.rip = pt.ctx.pcAddr pt.pc
  /-- every intermediate state keeps `rsp` inside `[pt.rsp0 - 128, pt.rsp0 + 8]` -/
  spIn : ∀ k mid, k ≤ pt.steps → pt.ctx.run k pt.ctx.base = some mid → SpWin pt.rsp0 mid

/-- Entry preconditions for constructing a zero-step `Trace`. This is proof-only evidence. -/
private structure Mk0Ready (ctx : RunCtx) (rsp0 : BitVec 64) : Prop where
  /-- the entry state is running -/
  running : ctx.base.exitStatus = none
  /-- the stub bytes reside at `ctx.placement.codeBase` -/
  bytesAt : ctx.base.mem.readBytes ctx.placement.codeBase ctx.bytes.length = ctx.bytes
  /-- the stub range is executable -/
  executable : executable ctx.env ctx.placement.codeBase ctx.bytes.length = true
  /-- the stub range is read-only -/
  readOnly : ∀ o < ctx.bytes.length, ctx.base.mem.writable (ctx.placement.codeBase + o) 1 = false
  /-- `rip` starts at `ctx.placement.codeBase` -/
  rip : ctx.base.rip = BitVec.ofNat 64 ctx.placement.codeBase
  /-- `rsp` holds `rsp0` -/
  rsp : ctx.base.regs .rsp = some rsp0

/-- `Trace.start` builds the initial zero-step `Trace` at instruction 0. -/
private theorem Trace.mk0 {ctx : RunCtx} {rsp0 : BitVec 64} (ready : Mk0Ready ctx rsp0) :
    Trace ⟨ctx, rsp0, 0, 0, ctx.base⟩ :=
  ⟨rfl, ready.running, ⟨ready.bytesAt, ready.executable, ready.readOnly, ctx.noWrap⟩, by
    dsimp [RunCtx.pcAddr]
    rw [Sel.offset_zero ctx.instrs ctx.asm ctx.assembled]
    exact ready.rip, fun _ _ hk h => by
    cases Nat.le_zero.mp hk
    cases h
    exact ⟨_, ready.rsp, Nat.sub_le _ _, Nat.le_add_right _ _⟩⟩

/-- `rsp = some r` with in-range bounds on `r.toNat` establishes `target.SpIn lo hi s`. -/
private theorem spIn_of {lo hi : Nat} {s : MachState} {r : BitVec 64} (h : s.regs .rsp = some r)
    (hlo : lo ≤ r.toNat) (hhi : r.toNat ≤ hi) : target.SpIn lo hi s :=
  ⟨r, h, hlo, hhi⟩

/-- `rsp = some (rsp0 - k)` with `k ≤ 128 ≤ rsp0.toNat` lies in `SpWin rsp0`. -/
private theorem spIn_sub {rsp0 : BitVec 64} {s : MachState} (k : Nat) (hm : 128 ≤ rsp0.toNat)
    (hk : k ≤ 128) (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)) : SpWin rsp0 s :=
  let h := sub_toNat rsp0 k (by omega)
  spIn_of hr
    (by
      rw [h]
      omega)
    (by
      rw [h]
      omega)

/-- Parameters of a bounded `windowsRun` trace. This is data. -/
private structure WinRunSpec where
  /-- machine execution environment -/
  env : MachEnv
  /-- loaded PE image -/
  loaded : Loader.Loaded
  /-- starting machine state -/
  base : MachState
  /-- lower stack pointer bound -/
  lo : Nat
  /-- upper stack pointer bound -/
  hi : Nat

/-- Evidence that `windowsRun` reaches `s` in `n` steps with `rsp` staying in `[w.lo, w.hi]`. This
is proof-only evidence. -/
private structure WinRunAt (w : WinRunSpec) (n : Nat) (s : MachState) : Prop where
  /-- `windowsRun` reaches `s` in `n` steps -/
  ran : windowsRun w.env w.loaded n w.base = some s
  /-- every intermediate state keeps `rsp` in `[w.lo, w.hi]` -/
  spIn : ∀ k m, k ≤ n → windowsRun w.env w.loaded k w.base = some m → target.SpIn w.lo w.hi m

/-- A bounded `windowsRun` trace extends across one `windowsStep` preserving stack bounds. -/
private theorem win_step_sp {w : WinRunSpec} {s t : MachState} {n : Nat} (hprev : WinRunAt w n s)
    (hs : windowsStep w.env w.loaded s = some t) (hsp : target.SpIn w.lo w.hi t) :
    WinRunAt w (n + 1) t :=
  ⟨by
    rw [windowsRun_add, hprev.ran]
    simp [windowsRun, hs], fun k _ hk hr =>
    if hle : k ≤ n then hprev.spIn k _ hle hr
    else by
      obtain rfl : k = n + 1 := by omega
      rw [windowsRun_add, hprev.ran] at hr
      simp [windowsRun, hs] at hr
      rw [← hr]
      exact hsp⟩

/-- Evidence that a non-label instruction `i` sits at `pt.pc`. This is proof-only evidence. -/
private structure NonLabelAt (pt : TracePt) (i : Instr) : Prop where
  /-- `i` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some i
  /-- `i` is not a label -/
  notLabel : ∀ l, i ≠ .label l

/-- On a non-label stub instruction, `pt.ctx.step` agrees with `step pt.ctx.env`. -/
private theorem Trace.winStep_exec {pt : TracePt} {t : MachState} {i : Instr} (tr : Trace pt)
    (atPc : NonLabelAt pt i) (hs : step pt.ctx.env pt.state = some t) :
    pt.ctx.step pt.state = some t := by
  simp [RunCtx.step, windowsStep, tr.running, tr.ripEq,
    pt.ctx.noImport _ (pt.ctx.offset_lt atPc.instrAt atPc.notLabel), hs]

/-- Preconditions for extending a `Trace` across two `ctx.step` transitions. This is proof-only
evidence. -/
private structure Step2Ready (pt : TracePt) (e n : MachState) : Prop where
  /-- first Windows step reaches `e` -/
  step1 : pt.ctx.step pt.state = some e
  /-- second Windows step reaches `n` -/
  step2 : pt.ctx.step e = some n
  /-- `e` keeps `rsp` inside `SpWin pt.rsp0` -/
  sp1 : SpWin pt.rsp0 e
  /-- `n` keeps `rsp` inside `SpWin pt.rsp0` -/
  sp2 : SpWin pt.rsp0 n

/-- Extends a `Trace` by two `pt.ctx.step` transitions while maintaining `SpWin pt.rsp0`. -/
private theorem Trace.step2_sp {pt : TracePt} {e n : MachState} (tr : Trace pt)
    (ready : Step2Ready pt e n) :
    pt.ctx.run (pt.steps + 2) pt.ctx.base = some n ∧
      ∀ k m, k ≤ pt.steps + 2 → pt.ctx.run k pt.ctx.base = some m → SpWin pt.rsp0 m :=
  let w : WinRunSpec :=
    ⟨pt.ctx.env, pt.ctx.loaded, pt.ctx.base, pt.rsp0.toNat - 128, pt.rsp0.toNat + 8⟩
  let h := win_step_sp (w := w) ⟨tr.run, tr.spIn⟩ ready.step1 ready.sp1
  let h2 := win_step_sp (w := w) h ready.step2 ready.sp2
  ⟨h2.ran, h2.spIn⟩

/-- Evidence that plain instruction `i` sits at `pt.pc` and executes from `pt.state` to `mid`
within `SpWin pt.rsp0`. This is proof-only evidence. -/
private structure PlainStepReady (pt : TracePt) (mid : MachState) (i : Instr) : Prop where
  /-- `i` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some i
  /-- `i` is a plain instruction -/
  isPlain : ctlOf i = .plain
  /-- `execPlain` steps `pt.state` to `mid` -/
  execOk : execPlain pt.state pt.state.rip i = some mid
  /-- `mid` keeps `rsp` inside `SpWin pt.rsp0` -/
  spOk : SpWin pt.rsp0 mid

/-- A `Trace` advances across one plain instruction when `execPlain` succeeds. -/
private theorem Trace.plain {pt : TracePt} {mid : MachState} {i : Instr} (tr : Trace pt)
    (ready : PlainStepReady pt mid i) : Trace (pt.next (nx pt.ctx pt.pc mid)) := by
  have hplain := ready.isPlain
  have hnl : ∀ l, i ≠ .label l := by cases i <;> simp_all [ctlOf]
  have hstep :=
    step_at
      { env := pt.ctx.env
        state := pt.state
        code := pt.ctx.code
        pc := pt.pc
        instr := i
        expected := .plain i }
      { valid := pt.ctx.valid
        placed := tr.placed
        running := tr.running
        rip := tr.ripEq
        instrAt := ready.instrAt
        notLabel := hnl
        noReloc := by cases i <;> simp_all [ctlOf, relocAt]
        expectedAt := by cases i <;> simp_all [ctlOf, expectedAt] }
  dsimp only at hstep
  have hex1 :
    exec pt.ctx.env pt.state (pt.ctx.pcAddr (pt.pc + 1)) (.plain i) =
      execPlain pt.state (pt.ctx.pcAddr (pt.pc + 1)) i := by
    cases i <;>
      first
      | rfl
      | ( exfalso
          cases hplain)
  rw [hex1,
    execPlain_rip _ pt.state.rip _ _
      (by
        rintro rfl
        cases hplain),
    ready.execOk] at hstep
  have hk := MemKept.of_execPlain ready.execOk
  let w : WinRunSpec :=
    ⟨pt.ctx.env, pt.ctx.loaded, pt.ctx.base, pt.rsp0.toNat - 128, pt.rsp0.toNat + 8⟩
  have hs :=
    win_step_sp (w := w) ⟨tr.run, tr.spIn⟩ (tr.winStep_exec ⟨ready.instrAt, hnl⟩ hstep) ready.spOk
  exact ⟨hs.ran, hk.2.1.trans tr.running, codePlaced_of_kept tr.placed hk.1, rfl, hs.spIn⟩

/-- Preconditions for stepping a plain instruction that updates a single register `d ≠ .rsp`. This
is proof-only evidence. -/
private structure RegStepReady (pt : TracePt) (i : Instr) (d : Reg) (v : BitVec 64) : Prop where
  /-- `i` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some i
  /-- `i` is a plain instruction -/
  isPlain : ctlOf i = .plain
  /-- `execPlain` updates only register `d` to `v` -/
  execOk : execPlain pt.state pt.state.rip i = some (pt.state.setReg d v)
  /-- `d` is not `rsp` -/
  neRsp : d ≠ .rsp

/-- A `Trace` advances across a plain instruction that only updates register `d ≠ .rsp`. -/
private theorem Trace.reg {pt : TracePt} {i : Instr} {d : Reg} {v : BitVec 64} (tr : Trace pt)
    (ready : RegStepReady pt i d v) : Trace (pt.next (nx pt.ctx pt.pc (pt.state.setReg d v))) :=
  let ⟨_, hr, hlo, hhi⟩ := tr.spIn pt.steps pt.state (Nat.le_refl _) tr.run
  tr.plain
    ⟨ready.instrAt, ready.isPlain, ready.execOk,
      spIn_of
        (by
          simp [setReg, ready.neRsp.symm]
          exact hr)
        hlo hhi⟩

/-- Preconditions for stepping `mov d, src` with `d ≠ .rsp`. This is proof-only evidence. -/
private structure MovRRReady (pt : TracePt) (d src : Reg) (v : BitVec 64) : Prop where
  /-- `movRR d src` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.movRR d src)
  /-- `src` holds `v` -/
  srcHeld : pt.state.regs src = some v
  /-- `d` is not `rsp` -/
  neRsp : d ≠ .rsp

/-- A `Trace` advances across `mov d, src` for `d ≠ .rsp`. -/
private theorem Trace.movRR {pt : TracePt} {d src : Reg} {v : BitVec 64} (tr : Trace pt)
    (ready : MovRRReady pt d src v) : Trace (pt.next (nx pt.ctx pt.pc (pt.state.setReg d v))) :=
  tr.reg
    ⟨ready.instrAt, rfl, by
      dsimp [execPlain]
      rw [ready.srcHeld]
      rfl, ready.neRsp⟩

/-- Preconditions for stepping a register-register ALU instruction `aluRR op d src`. This is
proof-only evidence. -/
private structure AluRRReady (pt : TracePt) (op : AluOp) (d src : Reg) (a b v : BitVec 64) :
    Prop where
  /-- `aluRR op d src` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.aluRR op d src)
  /-- `d` holds `a` -/
  dstHeld : pt.state.regs d = some a
  /-- `src` holds `b` -/
  srcHeld : pt.state.regs src = some b
  /-- `op.eval a b` yields `v` -/
  evalOk : (op.eval a b).value = some v
  /-- `d` is not `rsp` -/
  neRsp : d ≠ .rsp

/-- A `Trace` advances across `aluRR op d src`. -/
private theorem Trace.aluRR {pt : TracePt} {op : AluOp} {d src : Reg} {a b v : BitVec 64}
    (tr : Trace pt) (ready : AluRRReady pt op d src a b v) :
    Trace (pt.next (nx pt.ctx pt.pc { pt.state.setReg d v with flags := (op.eval a b).flags })) :=
  let ⟨_, hr, hlo, hhi⟩ := tr.spIn pt.steps pt.state (Nat.le_refl _) tr.run
  tr.plain
    ⟨ready.instrAt, rfl, by
      simp only [execPlain, bind, ready.dstHeld, ready.srcHeld, Option.bind_some, ready.evalOk]
      rfl,
      spIn_of
        (by
          simp [setReg, ready.neRsp.symm]
          exact hr)
        hlo hhi⟩

/-- Preconditions for stepping `aluRI op rsp imm`. This is proof-only evidence. -/
private structure AluRIRspReady (pt : TracePt) (op : AluOp) (imm : Int) (r nextR : BitVec 64) :
    Prop where
  /-- `aluRI op .rsp imm` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.aluRI op .rsp imm)
  /-- `rsp` holds `r` -/
  rspHeld : pt.state.regs .rsp = some r
  /-- `op.eval r imm` yields `nextR` -/
  evalOk : (op.eval r (BitVec.ofInt 64 imm)).value = some nextR
  /-- `nextR` stays within `[pt.rsp0 - 128, pt.rsp0 + 8]` -/
  inWin : pt.rsp0.toNat - 128 ≤ nextR.toNat ∧ nextR.toNat ≤ pt.rsp0.toNat + 8

/-- A `Trace` advances across `aluRI op .rsp imm`. -/
private theorem Trace.aluRI_rsp {pt : TracePt} {op : AluOp} {imm : Int} {r nextR : BitVec 64}
    (tr : Trace pt) (ready : AluRIRspReady pt op imm r nextR) :
    Trace
      (pt.next
        (nx pt.ctx pt.pc
          { pt.state.setReg .rsp nextR with flags := (op.eval r (BitVec.ofInt 64 imm)).flags })) :=
  tr.plain
    ⟨ready.instrAt, rfl, by
      simp only [execPlain, bind, ready.rspHeld, Option.bind_some, ready.evalOk]
      rfl, spIn_of (by simp [setReg]) ready.inWin.1 ready.inWin.2⟩

/-- Evaluates `[rsp + disp]` when `rsp` holds `rsp0 - k` and `disp ≤ k ≤ rsp0.toNat`. -/
private theorem addr_rsp_sub {s : MachState} {rsp0 : BitVec 64} (k disp : Nat)
    (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)) (hk : k ≤ rsp0.toNat) (hd : disp ≤ k) :
    s.addr { base := .rsp, disp := (disp : Int) } = some (rsp0.toNat - (k - disp)) := by
  have hlt := rsp0.isLt
  have h := sub_toNat rsp0 k hk
  rw [MachState.addr_rsp hr disp
      (by
        rw [h]
        omega),
    h]
  congr 1
  omega

/-- Preconditions for `[rsp + disp]` addressing when `rsp = rsp0 - k`. This is proof-only
evidence. -/
private structure RspSubAddr (s : MachState) (rsp0 : BitVec 64) (k disp : Nat) : Prop where
  /-- `rsp` holds `rsp0 - k` -/
  rspHeld : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)
  /-- `k` does not exceed `rsp0.toNat` -/
  kLe : k ≤ rsp0.toNat
  /-- `disp` does not exceed `k` -/
  dispLe : disp ≤ k

/-- Preconditions for stepping `lea d, [rsp + disp]` when `rsp = rsp0 - k`. This is proof-only
evidence. -/
private structure LeaRspSubReady (pt : TracePt) (d : Reg) (k disp : Nat) : Prop where
  /-- `lea d, [rsp + disp]` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.lea d { base := .rsp, disp := (disp : Int) })
  /-- `[rsp + disp]` evaluates to `pt.rsp0 - (k - disp)` -/
  addr : RspSubAddr pt.state pt.rsp0 k disp
  /-- `d` is not `rsp` -/
  neRsp : d ≠ .rsp

/-- A `Trace` advances across `lea d, [rsp + disp]`. -/
private theorem Trace.lea_rsp_sub {pt : TracePt} {d : Reg} {k disp : Nat} (tr : Trace pt)
    (ready : LeaRspSubReady pt d k disp) :
    Trace
      (pt.next
        (nx pt.ctx pt.pc (pt.state.setReg d (BitVec.ofNat 64 (pt.rsp0.toNat - (k - disp)))))) :=
  tr.reg
    ⟨ready.instrAt, rfl, by
      simp [execPlain, addr_rsp_sub k disp ready.addr.rspHeld ready.addr.kLe ready.addr.dispLe]
      rfl, ready.neRsp⟩

/-- Preconditions for stepping `load32 d, [rsp + disp]` when `rsp = rsp0 - k`. This is proof-only
evidence. -/
private structure Load32RspSubReady (pt : TracePt) (d : Reg) (v : BitVec 64) (k disp : Nat) :
    Prop where
  /-- `load32 d, [rsp + disp]` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.load32 d { base := .rsp, disp := (disp : Int) })
  /-- `[rsp + disp]` evaluates to `pt.rsp0 - (k - disp)` -/
  addr : RspSubAddr pt.state pt.rsp0 k disp
  /-- 4-byte load at `[rsp + disp]` returns `v` -/
  loaded : pt.state.loadAt 4 (pt.rsp0.toNat - (k - disp)) = some (some v)
  /-- `d` is not `rsp` -/
  neRsp : d ≠ .rsp

/-- A `Trace` advances across a 32-bit load `load32 d, [rsp + disp]`. -/
private theorem Trace.load32_rsp_sub {pt : TracePt} {d : Reg} {v : BitVec 64} {k disp : Nat}
    (tr : Trace pt) (ready : Load32RspSubReady pt d v k disp) :
    Trace (pt.next (nx pt.ctx pt.pc (pt.state.setReg d v))) :=
  tr.reg
    ⟨ready.instrAt, rfl, by
      simp [execPlain, MachState.load,
        addr_rsp_sub k disp ready.addr.rspHeld ready.addr.kLe ready.addr.dispLe, ready.loaded]
      rfl, ready.neRsp⟩

/-- Preconditions for stepping `store64 [rsp + disp], src` when `rsp = rsp0 - k`. This is
proof-only evidence. -/
private structure Store64RspSubReady (pt : TracePt) (src : Reg) (v : BitVec 64) (k disp : Nat) :
    Prop where
  /-- `store64 [rsp + disp], src` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.store64 { base := .rsp, disp := (disp : Int) } src)
  /-- `[rsp + disp]` evaluates to `pt.rsp0 - (k - disp)` -/
  addr : RspSubAddr pt.state pt.rsp0 k disp
  /-- `src` holds `v` -/
  srcHeld : pt.state.regs src = some v
  /-- the 8-byte destination slot is writable -/
  writable : pt.state.mem.writable (pt.rsp0.toNat - (k - disp)) 8 = true

/-- A `Trace` advances across a 64-bit store `store64 [rsp + disp], src`. -/
private theorem Trace.store64_rsp_sub {pt : TracePt} {src : Reg} {v : BitVec 64} {k disp : Nat}
    (tr : Trace pt) (ready : Store64RspSubReady pt src v k disp) :
    Trace (pt.next (nx pt.ctx pt.pc (pt.state.stored 8 (pt.rsp0.toNat - (k - disp)) v))) :=
  let ⟨_, hsp, hlo, hhi⟩ := tr.spIn pt.steps pt.state (Nat.le_refl _) tr.run
  tr.plain
    ⟨ready.instrAt, rfl, by
      simp [execPlain, MachState.store,
        addr_rsp_sub k disp ready.addr.rspHeld ready.addr.kLe ready.addr.dispLe, ready.srcHeld,
        MachState.storeAt_some _ ready.writable]
      rfl,
      spIn_of
        (by
          simp [MachState.stored, markBytes]
          exact hsp)
        hlo hhi⟩

/-- Preconditions for pushing register `src` at stack offset `off` below `pt.rsp0`. This is
proof-only evidence. -/
private structure PushSubReady (pt : TracePt) (src : Reg) (v : BitVec 64) (off : Nat) : Prop where
  /-- `push src` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.push src)
  /-- `rsp` holds `pt.rsp0 - off` -/
  rspHeld : pt.state.regs .rsp = some (pt.rsp0 - BitVec.ofNat 64 off)
  /-- `src` holds `v` -/
  srcHeld : pt.state.regs src = some v
  /-- `pt.rsp0` has at least 128 bytes below it -/
  minAddr : 128 ≤ pt.rsp0.toNat
  /-- `off + 8` stays inside the 128-byte runtime frame -/
  offBound : off + 8 ≤ 128
  /-- the destination stack slot is writable -/
  writable : pt.state.mem.writable (pt.rsp0.toNat - (off + 8)) 8 = true

/-- Outcome of executing `push src` at stack offset `off` below `pt.rsp0`. This is proof-only
evidence. -/
private structure PushSubOut (pt : TracePt) (off : Nat) (v : BitVec 64) (t : MachState) : Prop where
  /-- the trace advances by one instruction and one step -/
  trace : Trace (pt.next t)
  /-- `rsp` drops by 8 to `pt.rsp0 - (off + 8)` -/
  rspEq : t.regs .rsp = some (pt.rsp0 - BitVec.ofNat 64 (off + 8))
  /-- every register other than `rsp` is unchanged -/
  otherRegs : ∀ r, r ≠ .rsp → t.regs r = pt.state.regs r
  /-- memory outside `[pt.rsp0 - 128, pt.rsp0 - off)` is kept -/
  kept : Kept pt.state t (pt.rsp0.toNat - 128) (pt.rsp0.toNat - off)
  /-- the pushed word reads back from `pt.rsp0 - (off + 8)` -/
  loaded : t.loadAt 8 (pt.rsp0.toNat - (off + 8)) = some (some v)
  /-- world state is unchanged -/
  world : t.world = pt.state.world
  /-- defined bytes remain defined -/
  undefPres : ∀ a, pt.state.undef a = false → t.undef a = false

/-- A `Trace` advances across `push src`. -/
private theorem Trace.pushSub {pt : TracePt} {src : Reg} {v : BitVec 64} {off : Nat} (tr : Trace pt)
    (ready : PushSubReady pt src v off) : ∃ t, PushSubOut pt off v t := by
  have hmin := ready.minAddr
  have hoff := ready.offBound
  obtain ⟨hsub, hnat, hw'⟩ := sub8_facts hmin hoff ready.writable
  have tr' :=
    tr.plain
      ⟨ready.instrAt, rfl, by
        dsimp [execPlain]
        rw [ready.srcHeld, show pt.state.pushOpt (some v) = pt.state.push v from rfl,
          push_eq v ready.rspHeld hw']
        rfl,
        spIn_sub (off + 8) hmin (by omega)
          (by
            simp [setReg]
            exact hsub)⟩
  exact
    ⟨_, {
        trace := tr'
        rspEq := by
          simp [setReg]
          exact hsub
        otherRegs := fun _ h => by simp [MachState.stored, markBytes, setReg, h]
        kept :=
          Kept.of_stored
            ⟨rfl, rfl, by
              rw [hnat]
              omega, by
              rw [hnat]
              omega⟩
        loaded := by
          rw [← hnat]
          exact loadAt_eq_of rfl rfl (MachState.loadAt_stored_same8 _ v hw')
        world := rfl
        undefPres := fun a ha => by simp [MachState.stored, markBytes, setReg, ha] }⟩

/-- Preconditions for popping a word into register `d` at stack offset `k` below `pt.rsp0`. This is
proof-only evidence. -/
private structure PopStepReady (pt : TracePt) (d : Reg) (v : BitVec 64) (k : Nat) : Prop where
  /-- `pop d` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.pop d)
  /-- `rsp` holds `pt.rsp0 - k` -/
  rspHeld : pt.state.regs .rsp = some (pt.rsp0 - BitVec.ofNat 64 k)
  /-- `pt.rsp0` has at least 128 bytes below it -/
  minAddr : 128 ≤ pt.rsp0.toNat
  /-- `k` is at least 8 and at most 128 -/
  kBounds : 8 ≤ k ∧ k ≤ 128
  /-- `[pt.rsp0 - k]` holds `v` -/
  loaded : pt.state.loadAt 8 (pt.rsp0.toNat - k) = some (some v)
  /-- `d` is not `rsp` -/
  neRsp : d ≠ .rsp

/-- A `Trace` advances across `pop d`. -/
private theorem Trace.pop {pt : TracePt} {d : Reg} {v : BitVec 64} {k : Nat} (tr : Trace pt)
    (ready : PopStepReady pt d v k) :
    Trace
      (pt.next
        (nx pt.ctx pt.pc
          ((pt.state.setReg .rsp (pt.rsp0 - BitVec.ofNat 64 (k - 8))).setRegOpt d (some v)))) :=
  have hmin := ready.minAddr
  have hkLo := ready.kBounds.1
  have hkHi := ready.kBounds.2
  tr.plain
    ⟨ready.instrAt, rfl, by
      have ha : pt.rsp0 - BitVec.ofNat 64 k + 8 = pt.rsp0 - BitVec.ofNat 64 (k - 8) :=
        bv_sub_add pt.rsp0 k 8 hkLo (by omega)
      simp only [execPlain, MachState.pop, bind, ready.rspHeld, Option.bind_some,
        sub_toNat pt.rsp0 k (by omega), ready.loaded, ha, Option.pure_def]
      rfl, spIn_sub (k - 8) hmin (by omega) (by simp [setRegOpt, setReg, ready.neRsp.symm])⟩

/-- Preconditions for stepping a final `ret` instruction. This is proof-only evidence. -/
private structure RetStepReady (pt : TracePt) (r retAddr : BitVec 64) : Prop where
  /-- `ret` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some .ret
  /-- `rsp` holds `r` -/
  rspHeld : pt.state.regs .rsp = some r
  /-- `[r]` holds `retAddr` -/
  loaded : pt.state.loadAt 8 r.toNat = some (some retAddr)
  /-- `r + 8` stays inside `[pt.rsp0 - 128, pt.rsp0 + 8]` -/
  inWin : pt.rsp0.toNat - 128 ≤ (r + 8).toNat ∧ (r + 8).toNat ≤ pt.rsp0.toNat + 8

/-- A `Trace` steps across its final `ret` instruction. -/
private theorem Trace.ret {pt : TracePt} {r retAddr : BitVec 64} (tr : Trace pt)
    (ready : RetStepReady pt r retAddr) :
    pt.ctx.run (pt.steps + 1) pt.ctx.base =
        some { pt.state.setReg .rsp (r + 8) with rip := retAddr } ∧
      ∀ k m, k ≤ pt.steps + 1 → pt.ctx.run k pt.ctx.base = some m → SpWin pt.rsp0 m := by
  have hstep :=
    step_at
      { env := pt.ctx.env
        state := pt.state
        code := pt.ctx.code
        pc := pt.pc
        instr := .ret
        expected := .plain .ret }
      { valid := pt.ctx.valid
        placed := tr.placed
        running := tr.running
        rip := tr.ripEq
        instrAt := ready.instrAt
        notLabel := by simp
        noReloc := rfl
        expectedAt := rfl }
  simp only [exec, execPlain, MachState.pop, bind, ready.rspHeld, Option.bind_some, ready.loaded,
    Option.pure_def] at hstep
  let w : WinRunSpec :=
    ⟨pt.ctx.env, pt.ctx.loaded, pt.ctx.base, pt.rsp0.toNat - 128, pt.rsp0.toNat + 8⟩
  have hs :=
    win_step_sp (w := w) ⟨tr.run, tr.spIn⟩ (tr.winStep_exec ⟨ready.instrAt, by simp⟩ hstep)
      (spIn_of (by simp [setReg]) ready.inWin.1 ready.inWin.2)
  exact ⟨hs.ran, hs.spIn⟩

/-- Preconditions for calling a kernel32 import thunk `sym` at offset `off` below `pt.rsp0`. This
is proof-only evidence. -/
private structure CallThunkReady (pt : TracePt) (sym : String) (off : Nat) : Prop where
  /-- `call sym` sits at `pt.pc` -/
  instrAt : pt.ctx.instrs[pt.pc]? = some (.call sym)
  /-- `rsp` holds `pt.rsp0 - off` -/
  rspHeld : pt.state.regs .rsp = some (pt.rsp0 - BitVec.ofNat 64 off)
  /-- `pt.rsp0` has at least 128 bytes below it -/
  minAddr : 128 ≤ pt.rsp0.toNat
  /-- `off + 8` stays inside the 128-byte runtime frame -/
  offBound : off + 8 ≤ 128
  /-- the return-address slot is writable -/
  writable : pt.state.mem.writable (pt.rsp0.toNat - (off + 8)) 8 = true
  /-- the resolved symbol address maps to import thunk `sym` -/
  thunk :
    ∀ a,
      pt.ctx.placement.symbolAddr sym = some a →
        pt.ctx.loaded.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 a) =
          some ⟨sym, a⟩

/-- Outcome of stepping `call sym` to the kernel32 thunk entry state `entry`. This is proof-only
evidence. -/
private structure CallThunkOut (pt : TracePt) (sym : String) (off : Nat) (entry : MachState) :
    Prop where
  /-- one Windows step enters `entry` -/
  stepCall : pt.ctx.step pt.state = some entry
  /-- the next Windows step invokes `kernel32Call` for `sym` -/
  stepKernel : pt.ctx.step entry = kernel32Call pt.ctx.env pt.ctx.loaded.stdHandles sym entry
  /-- the stub bytes remain placed in `entry.mem` -/
  placed : CodePlaced pt.ctx.env entry.mem pt.ctx.placement pt.ctx.bytes
  /-- `rsp` drops by 8 to `pt.rsp0 - (off + 8)` -/
  rspEq : entry.regs .rsp = some (pt.rsp0 - BitVec.ofNat 64 (off + 8))
  /-- every register other than `rsp` is unchanged -/
  otherRegs : ∀ r, r ≠ .rsp → entry.regs r = pt.state.regs r
  /-- world state is unchanged -/
  world : entry.world = pt.state.world
  /-- exit status is unchanged -/
  exitStatus : entry.exitStatus = pt.state.exitStatus
  /-- `entry.pop` pops the return address `pt.pc + 1` and restores `pt.rsp0 - off` -/
  popEq :
    entry.pop =
      some ⟨some (pt.ctx.pcAddr (pt.pc + 1)), entry.setReg .rsp (pt.rsp0 - BitVec.ofNat 64 off)⟩
  /-- memory outside `[pt.rsp0 - 128, pt.rsp0 - off)` is kept -/
  kept : Kept pt.state entry (pt.rsp0.toNat - 128) (pt.rsp0.toNat - off)
  /-- defined bytes remain defined -/
  undefPres : ∀ a, pt.state.undef a = false → entry.undef a = false

/-- Executing `call sym` enters the kernel32 thunk state. -/
private theorem Trace.callThunkSub {pt : TracePt} {sym : String} {off : Nat} (tr : Trace pt)
    (ready : CallThunkReady pt sym off) : ∃ entry, CallThunkOut pt sym off entry := by
  have hmin := ready.minAddr
  have hoff := ready.offBound
  let r := pt.rsp0 - BitVec.ofNat 64 off - 8
  obtain ⟨hsub, hnat, hw'⟩ := sub8_facts hmin hoff ready.writable
  obtain ⟨addr, haddr⟩ :=
    Sel.call_symbol pt.ctx.code ⟨pt.ctx.assembled, pt.ctx.patched⟩ ready.instrAt
  have hstep :=
    call_step
      { env := pt.ctx.env
        code := pt.ctx.code
        state := pt.state
        index := pt.pc
        sym
        addr }
      { assembled := pt.ctx.assembled
        patched := pt.ctx.patched
        placed := tr.placed
        instrAt := ready.instrAt
        symAddr := haddr
        running := tr.running
        rip := tr.ripEq }
  simp only [exec, tr.ripEq, callRel_target, pt.ctx.noC sym addr haddr,
    push_eq (pt.ctx.pcAddr (pt.pc + 1)) ready.rspHeld hw', Option.pure_def, bind,
    Option.bind_some] at hstep
  let entry := calleeEntry pt.state (pt.rsp0 - BitVec.ofNat 64 off) (pt.ctx.pcAddr (pt.pc + 1)) addr
  have hrspE : entry.regs .rsp = some r := by simp [entry, calleeEntry, setReg, r]
  exact
    ⟨entry,
      { stepCall := tr.winStep_exec ⟨ready.instrAt, by simp⟩ hstep
        stepKernel := by
          simp [RunCtx.step, windowsStep, entry, calleeEntry, setReg, tr.running,
            ready.thunk addr haddr]
        placed :=
          codePlaced_of_kept tr.placed
            (MemKept.of_storeAt (MachState.storeAt_some (state := pt.state.setReg .rsp r) _ hw')).1
        rspEq := hrspE.trans (congrArg some hsub)
        otherRegs := fun _ h => by simp [entry, calleeEntry, setReg, h]
        world := rfl
        exitStatus := rfl
        popEq := by
          have hlE : entry.loadAt 8 r.toNat = some (some (pt.ctx.pcAddr (pt.pc + 1))) :=
            loadAt_eq_of rfl rfl (MachState.loadAt_stored_same8 _ _ hw')
          dsimp [MachState.pop]
          rw [hrspE, Option.bind_some, hlE]
          dsimp [r]
          rw [BitVec.sub_add_cancel]
        kept :=
          Kept.of_stored
            ⟨rfl, rfl, by
              rw [hnat]
              omega, by
              rw [hnat]
              omega⟩
        undefPres := fun a ha => by
          simp [entry, calleeEntry, MachState.stored, markBytes, setReg, ha] }⟩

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

/-- Preconditions for evaluating `kernel32Call` on `"GetStdHandle"`. This is proof-only
evidence. -/
private structure K32GetStdReady (hs : List Nat) (s s1 : MachState)
    (rsp nextRsp ret arg h : BitVec 64) (idx : Nat) : Prop where
  /-- `rsp` holds `rsp` -/
  rspHeld : s.regs .rsp = some rsp
  /-- `rsp` is 8 above a 16-byte boundary -/
  aligned : rsp.toNat % 16 = 8
  /-- the 32-byte Win64 shadow space is writable -/
  shadowWritable : s.mem.writable (rsp.toNat + 8) 32 = true
  /-- popping the return address succeeds with `ret` and `s1` -/
  popEq : s.pop = some ⟨some ret, s1⟩
  /-- `rcx` holds the standard-stream selector `arg` -/
  rcxHeld : s.regs .rcx = some arg
  /-- `stdStream arg` decodes to `idx` -/
  streamEq : stdStream arg = some idx
  /-- `hs[idx]?` equals `h.toNat` -/
  handleAt : hs[idx]? = some h.toNat
  /-- `rsp + 8` equals `nextRsp` -/
  nextRspEq : rsp + 8 = nextRsp

/-- Evaluating `kernel32Call` on `"GetStdHandle"` returns `callS s h nextRsp ret rsp.toNat`. -/
private theorem k32_getStd (env : MachEnv) {hs : List Nat} {s s1 : MachState}
    {rsp nextRsp ret arg h : BitVec 64} {idx : Nat}
    (ready : K32GetStdReady hs s s1 rsp nextRsp ret arg h idx) :
    kernel32Call env hs "GetStdHandle" s = some (callS s h nextRsp ret rsp.toNat) := by
  have hguard : (decide (rsp.toNat % 16 ≠ 8) || !s.mem.writable (rsp.toNat + 8) 32) = false := by
    simp [ready.aligned, ready.shadowWritable]
  simp only [kernel32Call, bind, pure, ready.rspHeld, hguard, Bool.false_eq_true, ↓reduceIte,
    ready.popEq, Option.bind_some, ready.rcxHeld, ready.streamEq, ready.handleAt,
    (by simp : BitVec.ofNat 64 h.toNat = h), ready.nextRspEq, callS]

/-- Data arguments for `k32_xfer`. This is data. -/
private structure K32XferSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- loaded Win32 standard handles -/
  handles : List Nat
  /-- kernel32 transfer function name -/
  fnName : String
  /-- Linux syscall number, 0 or 1 -/
  num : Nat
  /-- entry state at the kernel32 thunk -/
  entryState : MachState
  /-- state after popping the return address -/
  poppedState : MachState
  /-- state after running `systemCall` -/
  called : MachState
  /-- state after storing the 32-bit byte count -/
  counted : MachState
  /-- stack pointer at thunk entry -/
  rsp : BitVec 64
  /-- stack pointer after popping the return address -/
  nextRsp : BitVec 64
  /-- return address on the stack -/
  ret : BitVec 64
  /-- Win32 handle word in `rcx` -/
  handleWord : BitVec 64
  /-- Linux file descriptor index -/
  fd : BitVec 64
  /-- buffer address in `rdx` -/
  buf : BitVec 64
  /-- transfer length in `r8` -/
  len : BitVec 64
  /-- count output pointer in `r9` -/
  countPtr : BitVec 64

/-- Preconditions for evaluating `kernel32Call` on `"ReadFile"` or `"WriteFile"`. This is
proof-only evidence. -/
private structure K32XferReady (k : K32XferSite) : Prop where
  /-- `k.fnName` and `k.num` match `"ReadFile"/0` or `"WriteFile"/1` -/
  symNum : (k.fnName = "ReadFile" ∧ k.num = 0) ∨ (k.fnName = "WriteFile" ∧ k.num = 1)
  /-- `rsp` holds `k.rsp` -/
  rspHeld : k.entryState.regs .rsp = some k.rsp
  /-- `k.rsp` is 8 above a 16-byte boundary -/
  aligned : k.rsp.toNat % 16 = 8
  /-- the 32-byte Win64 shadow space is writable -/
  shadowWritable : k.entryState.mem.writable (k.rsp.toNat + 8) 32 = true
  /-- popping the return address yields `k.ret` and `k.poppedState` -/
  popEq : k.entryState.pop = some ⟨some k.ret, k.poppedState⟩
  /-- `rcx` holds `k.handleWord` -/
  rcxHeld : k.entryState.regs .rcx = some k.handleWord
  /-- `k.handles.idxOf? k.handleWord.toNat` equals `k.fd.toNat` -/
  idxEq : k.handles.idxOf? k.handleWord.toNat = some k.fd.toNat
  /-- `r8` holds `k.len` -/
  r8Held : k.entryState.regs .r8 = some k.len
  /-- `k.len` fits in 32 bits -/
  lenLt : k.len.toNat < 2 ^ 32
  /-- the fifth stack argument `lpOverlapped` is null -/
  overlappedZero : k.entryState.loadAt 8 (k.rsp.toNat + 40) = some (some 0)
  /-- `rdx` holds `k.buf` -/
  rdxHeld : k.entryState.regs .rdx = some k.buf
  /-- `systemCall` produces `k.called` -/
  sysEq : systemCall k.env k.entryState k.num [k.fd, k.buf, k.len] = some k.called
  /-- `r9` holds `k.countPtr` -/
  r9Held : k.entryState.regs .r9 = some k.countPtr
  /-- storing the result count at `k.countPtr` produces `k.counted` -/
  storeEq : k.called.storeAt 4 k.countPtr.toNat (k.called.regs .rax) = some k.counted
  /-- `k.rsp + 8` equals `k.nextRsp` -/
  nextRspEq : k.rsp + 8 = k.nextRsp

/-- Evaluating `kernel32Call` on `"ReadFile"` or `"WriteFile"` returns `callS k.counted 1 ...`. -/
private theorem k32_xfer {k : K32XferSite} (ready : K32XferReady k) :
    kernel32Call k.env k.handles k.fnName k.entryState =
      some (callS k.counted 1 k.nextRsp k.ret k.rsp.toNat) := by
  have hf :
    (decide (k.rsp.toNat % 16 ≠ 8) || !k.entryState.mem.writable (k.rsp.toNat + 8) 32) = false := by
    simp [ready.aligned, ready.shadowWritable]
  have hlen : BitVec.ofNat 64 (k.len.toNat % 2 ^ 32) = k.len :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt ready.lenLt])
  have hwr : (if "WriteFile" = "ReadFile" then 0 else 1) = 1 := rfl
  rcases ready.symNum with ⟨htf, hnum⟩ | ⟨htf, hnum⟩ <;>
    · have hsys := ready.sysEq
      rw [hnum] at hsys
      rw [htf]
      simp only [kernel32Call, bind, pure, ready.rspHeld, hf, Bool.false_eq_true, ↓reduceIte,
        ready.popEq, Option.bind_some, ready.rcxHeld, ready.idxEq, ready.r8Held,
        ready.overlappedZero, ready.rdxHeld, hlen, (by simp : BitVec.ofNat 64 k.fd.toNat = k.fd),
        hsys, ready.r9Held, ready.storeEq, ready.nextRspEq, callS, ne_eq, not_true_eq_false, hwr]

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

/-- Data arguments for `sysCall_rw`. This is data. -/
private structure SysCallRwSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- current machine state -/
  state : MachState
  /-- Linux syscall number, `0` or `1` -/
  num : Nat
  /-- stream descriptor index -/
  fd : BitVec 64
  /-- buffer address -/
  buf : BitVec 64
  /-- transfer length -/
  len : BitVec 64
  /-- syscall return value -/
  res : BitVec 64
  /-- post-syscall memory -/
  mem : Memory
  /-- post-syscall world -/
  world : World

/-- Preconditions for evaluating `linuxSyscall` on a 3-argument non-exiting syscall. This is
proof-only evidence. -/
private structure SysCallRwReady (t : SysCallRwSite) : Prop where
  /-- `t.env` uses `SyscallSpec.linux` -/
  syscalls : t.env.syscalls = SyscallSpec.linux
  /-- `t.num` has arity 3 -/
  arity : linuxSyscallArity t.num = some 3
  /-- `t.num` does not exit -/
  nonExit : linuxSyscallExits t.num = false
  /-- `t.num` round-trips through `BitVec.ofNat 64` -/
  numEq : (BitVec.ofNat 64 t.num).toNat = t.num
  /-- `SyscallSpec.linux.perform` produces `⟨[t.res], t.mem, t.world⟩` -/
  perform :
    SyscallSpec.linux.perform t.env.oracle t.state.world t.state.mem
        [BitVec.ofNat 64 t.num, t.fd, t.buf, t.len] =
      some ⟨[t.res], t.mem, t.world⟩

/-- Evaluates `linuxSyscall` for `read` or `write` under a synthetic register file holding
`num`, `fd`, `buf`, and `len`. -/
private theorem sysCall_rw {t : SysCallRwSite} (ready : SysCallRwReady t) :
    linuxSyscall t.env.syscalls t.env.oracle t.state.world t.state.mem
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 t.num)
          else (syscallArgRegs.zip [t.fd, t.buf, t.len]).lookup r) =
      some
        ⟨t.res, t.mem, t.world, none, [t.fd.toNat, t.buf.toNat, t.len.toNat],
          SyscallSpec.linux.buffers t.num [t.fd.toNat, t.buf.toNat, t.len.toNat]⟩ := by
  have hm :
    (syscallArgRegs.take 3).mapM
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 t.num)
          else (syscallArgRegs.zip [t.fd, t.buf, t.len]).lookup r) =
      some [t.fd, t.buf, t.len] := by
    simp [syscallArgRegs, List.lookup, (by decide : (Reg.rsi == Reg.rdi) = false),
      (by decide : (Reg.rdx == Reg.rdi) = false), (by decide : (Reg.rdx == Reg.rsi) = false)]
  rw [ready.syscalls]
  simp [linuxSyscall, ready.numEq, ready.arity, ready.nonExit, hm, ready.perform]

/-- Post-transfer state outside the runtime stack frame updates memory to `m` and clears undefinedness
on `[buf, buf + len)` when `n = 0`. -/
private def tTgt (b : MachState) (m : Memory) (n : Nat) (buf len : BitVec 64) : MachState :=
  { b with
    mem := m
    undef := fun a =>
      if n = 0 ∧ buf.toNat ≤ a ∧ a < buf.toNat + len.toNat then false else b.undef a }

/-- Inputs to `transfer_systemCall`. This is data. -/
private structure TransferSysSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- entry state at runtime stub start -/
  base : MachState
  /-- state at the kernel32 transfer thunk entry -/
  s17 : MachState
  /-- entry stack pointer -/
  rsp : BitVec 64
  /-- stream descriptor index -/
  fd : BitVec 64
  /-- buffer address -/
  buf : BitVec 64
  /-- transfer length -/
  len : BitVec 64
  /-- Linux syscall number, 0 or 1 -/
  num : Nat

/-- Preconditions for `transfer_systemCall`. This is proof-only evidence. -/
private structure TransferSysReady (t : TransferSysSite) : Prop where
  /-- `t.num` is 0 for `read` or 1 for `write` -/
  num01 : t.num = 0 ∨ t.num = 1
  /-- `t.env` uses `SyscallSpec.linux` -/
  syscalls : t.env.syscalls = SyscallSpec.linux
  /-- for `read`, the buffer is writable in `t.base` -/
  readWritable : t.num = 0 → t.base.mem.writable t.buf.toNat t.len.toNat = true
  /-- for `write`, the buffer is readable and defined in `t.base` -/
  writeReadable :
    t.num = 1 →
      t.base.mem.readable t.buf.toNat t.len.toNat = true ∧ !t.base.anyUndef t.buf.toNat t.len.toNat
  /-- the buffer is empty or disjoint from `[rsp - 128, rsp + 8)` -/
  apart :
    t.len.toNat = 0 ∨ t.buf.toNat + t.len.toNat ≤ t.rsp.toNat - 128 ∨ t.rsp.toNat + 8 ≤ t.buf.toNat
  /-- world state at `t.s17` matches `t.base` -/
  worldEq : t.s17.world = t.base.world
  /-- memory outside `[rsp - 128, rsp)` agrees between `t.base` and `t.s17` -/
  kept : Kept t.base t.s17 (t.rsp.toNat - 128) t.rsp.toNat

/-- Outcome of executing `systemCall` for `read` or `write` at `t.s17` and matching it to
`SyscallSpec.linux.perform` at `t.base`. This is proof-only evidence. -/
private structure TransferSysOut (t : TransferSysSite) (out : CallOutcome 64) (ev : Event)
    (called : MachState) : Prop where
  /-- `SyscallSpec.linux.perform` at `t.base` yields `out` -/
  perform :
    SyscallSpec.linux.perform t.env.oracle t.base.world t.base.mem
        [BitVec.ofNat 64 t.num, t.fd, t.buf, t.len] =
      some out
  /-- `systemCall` at `t.s17` yields `called` -/
  sysEq : systemCall t.env t.s17 t.num [t.fd, t.buf, t.len] = some called
  /-- `out.world` appends `[ev]` to `t.base.world` -/
  worldOut : out.world = t.base.world ++ [ev]
  /-- `called.world` equals `out.world` -/
  worldCalled : called.world = out.world
  /-- `ev` is a syscall event for `t.num` -/
  evName : ev.call.name = .syscall t.num
  /-- `rax` holds the syscall result word -/
  raxEq : called.regs .rax = some (BitVec.ofNat 64 ev.answer.result)
  /-- every register other than `rax` is preserved -/
  otherRegs : ∀ r, r ≠ .rax → called.regs r = t.s17.regs r
  /-- memory regions are preserved -/
  regions : called.mem.regions = t.s17.mem.regions
  /-- the machine remains running -/
  exitNone : called.exitStatus = none
  /-- outside `[rsp - 128, rsp)`, `called` matches `tTgt t.base out.mem t.num t.buf t.len` -/
  keptTgt : Kept (tTgt t.base out.mem t.num t.buf t.len) called (t.rsp.toNat - 128) t.rsp.toNat
  /-- bytes and definedness outside `[buf, buf + len)` match `t.s17` -/
  outsideBuf :
    ∀ a,
      ¬(t.buf.toNat ≤ a ∧ a < t.buf.toNat + t.len.toNat) →
        called.mem.bytes a = t.s17.mem.bytes a ∧ called.undef a = t.s17.undef a

/-- Witness data produced by `transfer_systemCall`. This is data. -/
private structure TransferSysRes where
  /-- Linux system call outcome -/
  outcome : CallOutcome 64
  /-- external event appended to the world -/
  event : Event
  /-- post-syscall machine state -/
  called : MachState

/-- Evaluates `SyscallSpec.linux.perform` for `read` (`num = 0`) on any memory where the buffer is
writable. -/
private theorem transfer_read_perform (t : TransferSysSite) (m : Memory)
    (h : m.writable t.buf.toNat t.len.toNat = true) :
    let c0 : ExternCall := ⟨.syscall 0, [t.fd.toNat, t.len.toNat], []⟩
    let e0 : Event := ⟨c0, t.env.oracle t.base.world c0⟩
    SyscallSpec.linux.perform t.env.oracle t.base.world m [0#64, t.fd, t.buf, t.len] =
      some
        ⟨[BitVec.ofNat 64 e0.answer.result],
          m.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat),
          t.base.world ++ [e0]⟩ := by
  simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, Buffer.ofSlot, keepWords,
    SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes, Buffer.addr, h,
    World.callExtern]

/-- Writing `read` output bytes into `t.s17` preserves memory outside `[rsp - 128, rsp)` relative
to `tTgt` and leaves bytes outside the buffer untouched. -/
private theorem transfer_read_mem {base s17 : MachState} {rsp buf len : BitVec 64} {e0 : Event}
    (hkept : Kept base s17 (rsp.toNat - 128) rsp.toNat) :
    let s0 : MachState :=
      { s17.setReg .rax
          (BitVec.ofNat 64
            e0.answer.result) with
        mem := s17.mem.writeBytes buf.toNat (e0.answer.bytesOut.take len.toNat)
        world := base.world ++ [e0]
        exitStatus := none
        undef := (s17.markBytes buf.toNat len.toNat false).undef }
    Kept (tTgt base (base.mem.writeBytes buf.toNat (e0.answer.bytesOut.take len.toNat)) 0 buf len)
        s0 (rsp.toNat - 128) rsp.toNat ∧
      ∀ a,
        ¬(buf.toNat ≤ a ∧ a < buf.toNat + len.toNat) →
          s0.mem.bytes a = s17.mem.bytes a ∧ s0.undef a = s17.undef a := by
  intro s0
  refine
    ⟨⟨by simp [s0, tTgt, hkept.regions], fun a ha => by
        simp only [s0, tTgt, Memory.writeBytes, List.length_take, List.getD_eq_getElem?_getD]
        split <;>
          first
          | rfl
          | exact hkept.bytes a ha,
        fun a ha => by
        simp only [s0, markBytes, tTgt]
        by_cases h : buf.toNat ≤ a ∧ a < buf.toNat + len.toNat <;> simp [h, hkept.undef a ha]⟩,
      fun a hap =>
      ⟨by
        simp [s0, Memory.writeBytes]
        intro h1 h2
        have hmin := Nat.min_le_left e0.answer.bytesOut.length len.toNat
        exact absurd ⟨h1, by omega⟩ hap, by
        simp [s0, markBytes]
        omega⟩⟩

/-- `systemCall` for `read` at `t.s17` matches the Linux syscall on `t.base`. -/
private theorem transfer_systemCall_read {t : TransferSysSite} (ready : TransferSysReady t)
    (h0 : t.num = 0) :
    ∃ res : TransferSysRes, TransferSysOut t res.outcome res.event res.called := by
  have hwB := ready.readWritable h0
  let c0 : ExternCall := ⟨.syscall 0, [t.fd.toNat, t.len.toNat], []⟩
  let e0 : Event := ⟨c0, t.env.oracle t.base.world c0⟩
  let s0 : MachState :=
    { t.s17.setReg .rax
        (BitVec.ofNat 64
          e0.answer.result) with
      mem := t.s17.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat)
      world := t.base.world ++ [e0]
      exitStatus := none
      undef := (t.s17.markBytes t.buf.toNat t.len.toNat false).undef }
  have hl :=
    sysCall_rw (t :=
      ⟨t.env, t.s17, 0, t.fd, t.buf, t.len, BitVec.ofNat 64 e0.answer.result,
        t.s17.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat),
        t.base.world ++ [e0]⟩)
      { syscalls := ready.syscalls
        arity := rfl
        nonExit := rfl
        numEq := rfl
        perform := by
          rw [ready.worldEq]
          exact transfer_read_perform t t.s17.mem (ready.kept.writable hwB) }
  have hmem := transfer_read_mem (buf := t.buf) (len := t.len) (e0 := e0) ready.kept
  exact
    ⟨⟨⟨[BitVec.ofNat 64 e0.answer.result],
          t.base.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat),
          t.base.world ++ [e0]⟩,
        e0, s0⟩,
      { perform := by
          rw [h0]
          exact transfer_read_perform t t.base.mem hwB
        sysEq := by
          rw [h0]
          simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
            Buffer.ofSlot, Buffer.addr, setReg, markBytes, s0]
        worldOut := rfl
        worldCalled := rfl
        evName := by rw [h0]
        raxEq := by simp [s0, setReg]
        otherRegs := fun _ h => by simp [s0, setReg, h]
        regions := by simp [s0]
        exitNone := rfl
        keptTgt := by
          rw [h0]
          exact hmem.1
        outsideBuf := hmem.2 }⟩

/-- For `write`, the buffer bytes in `t.s17` agree with `t.base` and are fully defined. -/
private theorem transfer_write_bufAgree {t : TransferSysSite} (ready : TransferSysReady t)
    (h1 : t.num = 1) :
    t.s17.mem.readBytes t.buf.toNat t.len.toNat = t.base.mem.readBytes t.buf.toNat t.len.toNat ∧
      t.s17.anyUndef t.buf.toNat t.len.toNat = false := by
  obtain ⟨_, huB⟩ := ready.writeReadable h1
  rcases ready.apart with h0 | ha
  · simp [Memory.readBytes, MachState.anyUndef, h0]
  · have heq : t.s17.anyUndef t.buf.toNat t.len.toNat = t.base.anyUndef t.buf.toNat t.len.toNat :=
      Bool.eq_iff_iff.mpr <| by
        simp only [MachState.anyUndef, List.any_eq_true, List.mem_range]
        exact exists_congr fun _ => and_congr_right fun _ => by rw [ready.kept.undef _ (by omega)]
    exact
      ⟨List.map_congr_left fun _ hi =>
          ready.kept.bytes _
            (by
              simp at hi
              omega),
        by
        rw [heq]
        simpa using huB⟩

/-- `systemCall` for `write` at `t.s17` matches the Linux syscall on `t.base`. -/
private theorem transfer_systemCall_write {t : TransferSysSite} (ready : TransferSysReady t)
    (h1 : t.num = 1) :
    ∃ res : TransferSysRes, TransferSysOut t res.outcome res.event res.called := by
  obtain ⟨hrB, _⟩ := ready.writeReadable h1
  have hbufAgree := transfer_write_bufAgree ready h1
  let c1 : ExternCall :=
    ⟨.syscall 1, [t.fd.toNat, t.len.toNat], t.base.mem.readBytes t.buf.toNat t.len.toNat⟩
  let e1 : Event := ⟨c1, t.env.oracle t.base.world c1⟩
  let s1 : MachState :=
    { t.s17.setReg .rax
        (BitVec.ofNat 64 e1.answer.result) with
      world := t.base.world ++ [e1]
      exitStatus := none }
  have hp (m : Memory) (hrm : m.readable t.buf.toNat t.len.toNat = true)
    (hrbm : m.readBytes t.buf.toNat t.len.toNat = t.base.mem.readBytes t.buf.toNat t.len.toNat) :
    SyscallSpec.linux.perform t.env.oracle t.base.world m [1#64, t.fd, t.buf, t.len] =
      some ⟨[BitVec.ofNat 64 e1.answer.result], m, t.base.world ++ [e1]⟩ := by
    simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible,
      SyscallBuffers.addrArgs, SyscallBuffers.writes, Buffer.ofSlot, Buffer.addr, keepWords, hrm,
      hrbm, World.callExtern, c1, e1]
  have hread17 : t.s17.mem.readable t.buf.toNat t.len.toNat = true := by
    rw [(access_of_regions ready.kept.regions _ _).1]
    exact hrB
  have hl :=
    sysCall_rw (t :=
      ⟨t.env, t.s17, 1, t.fd, t.buf, t.len, BitVec.ofNat 64 e1.answer.result, t.s17.mem,
        t.base.world ++ [e1]⟩)
      { syscalls := ready.syscalls
        arity := rfl
        nonExit := rfl
        numEq := rfl
        perform := by
          rw [ready.worldEq]
          exact hp t.s17.mem hread17 hbufAgree.1 }
  exact
    ⟨⟨⟨[BitVec.ofNat 64 e1.answer.result], t.base.mem, t.base.world ++ [e1]⟩, e1, s1⟩,
      { perform := by
          rw [h1]
          exact hp t.base.mem hrB rfl
        sysEq := by
          rw [h1]
          simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
            Buffer.ofSlot, Buffer.addr, hbufAgree.2, setReg, s1]
        worldOut := rfl
        worldCalled := rfl
        evName := by rw [h1]
        raxEq := by simp [s1, setReg]
        otherRegs := fun _ h => by simp [s1, setReg, h]
        regions := rfl
        exitNone := rfl
        keptTgt := by
          rw [h1]
          exact
            ⟨ready.kept.regions, ready.kept.bytes, fun a ha => by
              simpa [s1, setReg, tTgt] using ready.kept.undef a ha⟩
        outsideBuf := fun _ _ => ⟨rfl, rfl⟩ }⟩

/-- `systemCall` for `read` or `write` at `t.s17` matches the Linux syscall on `t.base`. -/
private theorem transfer_systemCall {t : TransferSysSite} (ready : TransferSysReady t) :
    ∃ res : TransferSysRes, TransferSysOut t res.outcome res.event res.called :=
  ready.num01.elim (transfer_systemCall_read ready) (transfer_systemCall_write ready)

/-! ## Concrete `exitInstrs` and `transferInstrs` proofs -/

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

/-- State preconditions for invoking the `ExitProcess` kernel32 thunk from `s5`. This is
proof-only evidence. -/
private structure ExitThunkState (ctx : RunCtx) (s5 : MachState) (rsp rdi : BitVec 64) : Prop where
  /-- `rsp` sits 48 bytes below `rsp` -/
  rspEq : s5.regs .rsp = some (rsp - 48)
  /-- `rcx` carries the exit status `rdi` -/
  rcxEq : s5.regs .rcx = some rdi
  /-- `s5` preserves the entry event log -/
  world : s5.world = ctx.base.world
  /-- the 32-byte Win64 shadow space above `rsp - 48` is writable -/
  writable : s5.mem.writable ((rsp - 48).toNat + 8) 32 = true
  /-- popping `s5` yields the return address at instruction 5 -/
  popEq : s5.pop = some ⟨some (ctx.pcAddr 5), s5.setReg .rsp (rsp - 40)⟩

/-- Invoking `kernel32Call` for `"ExitProcess"` from a state satisfying `ExitThunkState` records
the Linux exit syscall event and halts with exit status `rdi.toNat % 256`. -/
private theorem exit_thunk_step {ctx : RunCtx} {s5 : MachState} {rsp rdi : BitVec 64}
    (hsy : ctx.env.syscalls = SyscallSpec.linux) (hs5 : ExitThunkState ctx s5 rsp rdi)
    (halign : (rsp - 48).toNat % 16 = 8) :
    let c60 : ExternCall := ⟨.syscall 60, [rdi.toNat], []⟩
    let ev : Event := ⟨c60, ctx.env.oracle ctx.base.world c60⟩
    let final : MachState :=
      { s5.setReg .rax (BitVec.ofNat 64
            ev.answer.result) with
        mem := s5.mem
        world := ctx.base.world ++ [ev]
        exitStatus := some (rdi.toNat % 256) }
    kernel32Call ctx.env ctx.loaded.stdHandles "ExitProcess" s5 = some final := by
  intro c60 ev final
  have hp5 :
    SyscallSpec.linux.perform ctx.env.oracle ctx.base.world s5.mem [60#64, rdi] =
      some ⟨[BitVec.ofNat 64 ev.answer.result], s5.mem, ctx.base.world ++ [ev]⟩ := by
    simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, keepWords, World.callExtern,
      SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes, c60, ev]
  have hm :
    (syscallArgRegs.take 1).mapM
        (fun r => if r = .rax then some 60#64 else (syscallArgRegs.zip [rdi]).lookup r) =
      some [rdi] := by
    simp [syscallArgRegs]
  simp only [kernel32Call, bind, pure, hs5.rspEq, halign, hs5.writable, hs5.popEq, hs5.rcxEq,
    systemCall, linuxSyscall, hsy, hs5.world, linuxSyscallArity, linuxBufferSlots, Option.map_some,
    linuxSyscallExits, show (60#64).toNat = 60 from rfl, hm, hp5, List.head?, Option.bind_some,
    decide_true, Bool.true_or, ↓reduceIte]
  simp [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn, setReg, final]

/-- Preconditions for `exit_realises` and `transfer_realises`. This is proof-only evidence. -/
private structure RuntimeRealiseReq (call : RuntimeCall) (cEntries : List CEntry) : Prop where
  /-- the entry preconditions hold with no C entries installed -/
  entered : call.Entered
  /-- no C entry sits at any symbol resolved by `call.placement` -/
  noC :
    ∀ sym addr,
      call.placement.symbolAddr sym = some addr →
        cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none

/-- State reached inside `__mp_exit` immediately upon entering the `ExitProcess` thunk. This is
proof-only evidence. -/
private structure ExitThunkReached (ctx : RunCtx) (rsp rdi : BitVec 64) (s4 s5 : MachState) :
    Prop where
  /-- trace at instruction 4 after 4 steps -/
  tr4 : Trace ⟨ctx, rsp, 4, 4, s4⟩
  /-- one Windows step calls `ExitProcess` into `s5` -/
  stepCall : ctx.step s4 = some s5
  /-- the next Windows step invokes `kernel32Call` for `"ExitProcess"` -/
  stepKernel : ctx.step s5 = kernel32Call ctx.env ctx.loaded.stdHandles "ExitProcess" s5
  /-- `rsp` holds `rsp - 48` -/
  rspEq : s5.regs .rsp = some (rsp - 48)
  /-- `rcx` holds `rdi` -/
  rcxEq : s5.regs .rcx = some rdi
  /-- world state matches `ctx.base` -/
  world : s5.world = ctx.base.world
  /-- memory outside `[rsp - 128, rsp)` agrees with `ctx.base` -/
  kept : Kept ctx.base s5 (rsp.toNat - 128) rsp.toNat
  /-- `s5.pop` returns `pcAddr 5` and `rsp - 40` -/
  popEq : s5.pop = some ⟨some (ctx.pcAddr 5), s5.setReg .rsp (rsp - 40)⟩

/-- Parameters of an `__mp_exit` stub execution. This is data. -/
private structure ExitSite where
  /-- runtime call record -/
  call : RuntimeCall
  /-- C call entries installed in the environment -/
  cEntries : List CEntry
  /-- execution context for the exit stub -/
  ctx : RunCtx
  /-- entry stack pointer word -/
  rsp : BitVec 64
  /-- exit-code argument held in `rdi` -/
  rdi : BitVec 64
  /-- entry value of `rbp` -/
  rbp0 : BitVec 64

/-- Preconditions for stepping `__mp_exit` from entry up to the `ExitProcess` thunk. This is
proof-only evidence. -/
private structure ExitInit (e : ExitSite) : Prop where
  /-- entry and no-C-entry preconditions -/
  req : RuntimeRealiseReq e.call e.cEntries
  /-- `e.ctx.env` matches `withC e.call.env e.cEntries` -/
  envEq : e.ctx.env = withC e.call.env e.cEntries
  /-- `e.ctx.loaded` matches `e.call.loaded` -/
  loadedEq : e.ctx.loaded = e.call.loaded
  /-- `e.ctx.placement` matches `e.call.placement` -/
  placementEq : e.ctx.placement = e.call.placement
  /-- `e.ctx.base` matches `e.call.state` -/
  baseEq : e.ctx.base = e.call.state
  /-- `e.ctx.instrs` equals `exitInstrs` -/
  instrsEq : e.ctx.instrs = exitInstrs
  /-- initial zero-step trace at `e.call.state` -/
  tr0 : Trace ⟨e.ctx, e.rsp, 0, 0, e.call.state⟩
  /-- `rsp` holds `e.rsp` -/
  rspEq : e.call.state.regs .rsp = some e.rsp
  /-- `e.rsp` is congruent to 8 modulo 16 -/
  aligned : e.rsp.toNat % 16 = 8
  /-- at least 128 bytes lie below `e.rsp` -/
  minAddr : 128 ≤ e.rsp.toNat
  /-- the 136-byte runtime stack window is writable -/
  writable : e.call.state.mem.writable (e.rsp.toNat - 128) 136 = true
  /-- `rdi` holds `e.rdi` -/
  rdiEq : e.call.state.regs .rdi = some e.rdi
  /-- `rbp` holds `e.rbp0` -/
  rbpEq : e.call.state.regs .rbp = some e.rbp0

/-- The first 5 instructions of `__mp_exit` run into the `ExitProcess` thunk entry state. -/
private theorem exit_run_to_thunk {e : ExitSite} (init : ExitInit e) :
    ∃ s4 s5, ExitThunkReached e.ctx e.rsp e.rdi s4 s5 := by
  have hmin := init.minAddr
  have hi : ∀ (k : Nat) {ins : Instr}, exitInstrs[k]? = some ins → e.ctx.instrs[k]? = some ins :=
    fun _ _ h => by
    rw [init.instrsEq]
    exact h
  have h40 : (e.rsp - 40).toNat = e.rsp.toNat - 40 := sub_toNat e.rsp 40 (by omega)
  obtain ⟨s1, p1⟩ :=
    init.tr0.pushSub (off := 0)
      ⟨hi 0 rfl, by simpa using init.rspEq, init.rbpEq, hmin, by decide, by
        dsimp only
        exact writable_sub init.writable (by omega) (by omega)⟩
  have hk01 : Kept e.call.state s1 (e.rsp.toNat - 128) e.rsp.toNat := by
    have hk : Kept e.call.state s1 (e.rsp.toNat - 128) (e.rsp.toNat - 0) := p1.kept
    simpa using hk
  have tr2 : Trace ⟨e.ctx, e.rsp, 2, 2, _⟩ :=
    (p1.trace : Trace ⟨e.ctx, e.rsp, 1, 1, s1⟩).movRR ⟨hi 1 rfl, p1.rspEq, by decide⟩
  have tr3 : Trace ⟨e.ctx, e.rsp, 3, 3, _⟩ :=
    tr2.aluRI_rsp (nextR := e.rsp - 40)
      ⟨hi 2 rfl, by simpa [setReg] using p1.rspEq,
        congrArg some (bv_sub_sub e.rsp 8 32 (by omega) (by omega)), by
        dsimp only
        rw [h40]
        exact ⟨by omega, by omega⟩⟩
  have tr4 : Trace ⟨e.ctx, e.rsp, 4, 4, _⟩ :=
    tr3.movRR
      ⟨hi 3 rfl, by simpa [setReg, p1.otherRegs .rdi (by decide)] using init.rdiEq, by decide⟩
  obtain ⟨s5, c5⟩ :=
    tr4.callThunkSub (off := 40)
      ⟨hi 4 rfl, by simp [setReg], hmin, by decide, by
        dsimp only
        exact hk01.writable (writable_sub init.writable (by omega) (by omega)), fun a ha => by
        rw [init.loadedEq]
        rw [init.placementEq] at ha
        exact init.req.entered.thunks "ExitProcess" a ha⟩
  have hc5k : Kept _ s5 (e.rsp.toNat - 128) (e.rsp.toNat - 40) := c5.kept
  have hk05 :=
    hk01.trans
      (Kept.widen (lo' := e.rsp.toNat - 128) (hi' := e.rsp.toNat)
        ⟨hc5k.regions, hc5k.bytes, hc5k.undef⟩ (by omega) (by omega))
  exact
    ⟨_, s5, tr4, c5.stepCall, c5.stepKernel, by simpa using c5.rspEq,
      (c5.otherRegs .rcx (by decide)).trans (by simp [setReg]), by
      rw [init.baseEq]
      exact c5.world.trans p1.world, by
      rw [init.baseEq]
      exact hk05, c5.popEq⟩

/-- Reaching the `ExitProcess` thunk completes `RuntimeCall.Realised` for `__mp_exit`. -/
private theorem exit_finish {e : ExitSite} {s4 s5 : MachState} (init : ExitInit e)
    (ex : ExitThunkReached e.ctx e.rsp e.rdi s4 s5) (hnum : e.call.number = 60) :
    ∃ out : RuntimeCall.RealisedOut,
      windowsRun (withC e.call.env e.cEntries) e.call.loaded out.steps e.call.state =
          some out.final ∧
        RuntimeCall.Realised
          ⟨e.call.number, withC e.call.env e.cEntries, e.call.loaded, e.call.placement,
            e.call.state⟩
          out.steps out.final out.outcome out.event := by
  have hmin := init.minAddr
  have h48 : (e.rsp - 48).toNat = e.rsp.toNat - 48 := sub_toNat e.rsp 48 (by omega)
  let c60 : ExternCall := ⟨.syscall 60, [e.rdi.toNat], []⟩
  let ev : Event := ⟨c60, e.call.env.oracle e.call.state.world c60⟩
  let final : MachState :=
    { s5.setReg .rax (BitVec.ofNat 64
          ev.answer.result) with
      mem := s5.mem
      world := e.call.state.world ++ [ev]
      exitStatus := some (e.rdi.toNat % 256) }
  have hwin6 : e.ctx.step s5 = some final :=
    ex.stepKernel.trans
      (by
        have hret :=
          exit_thunk_step (ctx := e.ctx) (s5 := s5) (rsp := e.rsp) (rdi := e.rdi)
            (by
              rw [init.envEq]
              exact init.req.entered.machine.syscalls)
            ⟨ex.rspEq, ex.rcxEq, ex.world, by
              rw [h48]
              exact
                ex.kept.writable
                  (by
                    rw [init.baseEq]
                    exact writable_sub init.writable (by omega) (by omega)),
              ex.popEq⟩
            (by
              rw [h48]
              have halign := init.aligned
              omega)
        simpa [init.envEq, init.baseEq, withC, final, ev, c60] using hret)
  obtain ⟨hrun, hsp⟩ :=
    ex.tr4.step2_sp
      ⟨ex.stepCall, hwin6, spIn_sub 48 hmin (by decide) ex.rspEq,
        spIn_sub 48 hmin (by decide) (by simp [final, setReg, ex.rspEq])⟩
  dsimp only [RunCtx.run] at hrun hsp
  rw [init.envEq, init.loadedEq, init.baseEq] at hrun hsp
  have hrG : ((e.call.state.regs .rsp).getD 0).toNat = e.rsp.toNat := by simp [init.rspEq]
  let res : RuntimeCall.RealisedOut :=
    ⟨6, final, ⟨[BitVec.ofNat 64 ev.answer.result], e.call.state.mem, e.call.state.world ++ [ev]⟩,
      ev⟩
  refine
    ⟨res, hrun, show 6 ≤ 30 by decide, fun k m hk hr' => by
      have h := hsp k m hk hr'
      rwa [hrG], by
      rw [hnum, show (e.call.state.regs .rdi).getD 0 = e.rdi by simp [init.rdiEq]]
      simp [res, withC, SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, keepWords,
        World.callExtern, SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes,
        c60, ev],
      rfl, rfl, by rw [hnum], by
      rw [← init.baseEq]
      exact ex.kept.regions, fun a ha => by
      rw [hrG] at ha
      simpa [res, final, init.baseEq] using ex.kept.bytes a ha, fun a ha => by
      rw [hrG] at ha
      simpa [res, hnum, final, setReg, init.baseEq] using ex.kept.undef a ha, fun hne =>
      absurd hnum hne, by simp [res, hnum, final]⟩

/-- `__mp_exit` satisfies `RuntimeCall.Realised` when `call.number = 60`. -/
private theorem exit_realises (call : RuntimeCall) (cEntries : List CEntry)
    (req : RuntimeRealiseReq call cEntries) (hnum : call.number = 60) :
    ∃ out : RuntimeCall.RealisedOut,
      windowsRun (withC call.env cEntries) call.loaded out.steps call.state = some out.final ∧
        RuntimeCall.Realised
          ⟨call.number, withC call.env cEntries, call.loaded, call.placement, call.state⟩ out.steps
          out.final out.outcome out.event := by
  obtain ⟨cw, code⟩ := req.entered.code
  rcases runtimeFns_spec code.service code.runtimeFn with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, hinstrs⟩ <;>
    try omega
  obtain ⟨rsp, _, stk⟩ := req.entered.stack
  obtain ⟨rdi, hrdi⟩ := Option.isSome_iff_exists.mp req.entered.args.rdiSome
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (req.entered.saved .rbp (by simp))
  have hasm : assemble exitInstrs = .ok cw.asm := by
    rw [← hinstrs]
    exact code.assembled
  let ctx : RunCtx :=
    ⟨withC call.env cEntries, call.loaded, call.placement, call.state, exitInstrs, cw.asm, cw.bytes,
      hasm, cw.asm.layout_of_holds exitInstrs (assemble_holds exitInstrs cw.asm hasm),
      (patchedBytes_eq call.placement hasm).trans code.patched, code.noWrap, code.noImport, req.noC,
      req.entered.machine.syscalls⟩
  have tr0 : Trace ⟨ctx, rsp, 0, 0, call.state⟩ :=
    Trace.mk0 (ctx := ctx)
      ⟨req.entered.machine.running, code.bytesAt, code.executable, code.readOnly, code.rip,
        stk.rspEq⟩
  let site : ExitSite := ⟨call, cEntries, ctx, rsp, rdi, rbp0⟩
  let init : ExitInit site :=
    ⟨req, rfl, rfl, rfl, rfl, rfl, tr0, stk.rspEq, stk.aligned, stk.minAddr, stk.writable, hrdi,
      hrbp0⟩
  obtain ⟨_, _, ex⟩ := exit_run_to_thunk init
  exact exit_finish init ex hnum

/-- Preconditions for zeroing `n` 8-byte stack slots starting at `[rsp]` via `rcx = 0`. This is
proof-only evidence. -/
private structure ZeroSlotsReady (ctx : RunCtx) (rsp0 : BitVec 64) (pc steps k n : Nat)
    (s : MachState) : Prop where
  /-- trace at start of the store sequence -/
  trace : Trace ⟨ctx, rsp0, pc, steps, s⟩
  /-- `k` is within `rsp0.toNat` and at least 32 -/
  kBounds : k ≤ rsp0.toNat ∧ 32 ≤ k
  /-- each written slot stays inside `[rsp0 - 128, rsp0 - 40)` -/
  slotRange :
    ∀ off,
      off ≤ 24 →
        rsp0.toNat - 128 ≤ rsp0.toNat - (k - off) ∧ rsp0.toNat - (k - off) + 8 ≤ rsp0.toNat - 40
  /-- `n` does not exceed 4 slots -/
  nLe : n ≤ 4
  /-- instructions `pc .. pc + n - 1` store `rcx` into `[rsp + 8 * i]` -/
  instrsAt :
    ∀ i < n,
      ctx.instrs[pc + i]? = some (.store64 { base := .rsp, disp := ((8 * i : Nat) : Int) } .rcx)
  /-- `rsp` holds `rsp0 - k` -/
  rspHeld : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)
  /-- `rcx` holds zero -/
  rcxZero : s.regs .rcx = some 0#64
  /-- each slot is writable -/
  writable : ∀ i < n, s.mem.writable (rsp0.toNat - (k - 8 * i)) 8 = true

/-- Outcome of zeroing `n` 8-byte stack slots starting at `[rsp]`. This is proof-only evidence. -/
private structure ZeroSlotsOut (ctx : RunCtx) (rsp0 : BitVec 64) (pc steps k n : Nat)
    (s m : MachState) : Prop where
  /-- trace advances by `n` instructions and `n` steps -/
  trace : Trace ⟨ctx, rsp0, pc + n, steps + n, m⟩
  /-- memory outside `[rsp0 - 128, rsp0 - 40)` is kept -/
  kept : Kept s m (rsp0.toNat - 128) (rsp0.toNat - 40)
  /-- `rsp` still holds `rsp0 - k` -/
  rspEq : m.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)
  /-- every register other than `rsp` is unchanged -/
  otherRegs : ∀ r, r ≠ .rsp → m.regs r = s.regs r
  /-- world state is unchanged -/
  world : m.world = s.world
  /-- exit status is unchanged -/
  exitStatus : m.exitStatus = s.exitStatus
  /-- all `8 * n` stored bytes are defined -/
  undefRange : ∀ x, rsp0.toNat - k ≤ x ∧ x < rsp0.toNat - (k - 8 * n) → m.undef x = false
  /-- previously defined bytes stay defined -/
  undefPres : ∀ x, s.undef x = false → m.undef x = false

/-- `n` 64-bit zero stores from `rcx` clear `[rsp + 8 * i]` in sequence. -/
private theorem Trace.zeroSlots_rsp_sub {ctx : RunCtx} {rsp0 : BitVec 64} {pc steps k : Nat}
    {s : MachState} :
    ∀ {n : Nat},
      ZeroSlotsReady ctx rsp0 pc steps k n s → ∃ m, ZeroSlotsOut ctx rsp0 pc steps k n s m
  | 0, ready =>
    ⟨s, ready.trace, Kept.refl s _ _, ready.rspHeld, fun _ _ => rfl, rfl, rfl, fun _ h => by omega,
      fun _ hx => hx⟩
  | n + 1, ready => by
    have hkn := ready.nLe
    have hk := ready.kBounds.1
    have hk32 := ready.kBounds.2
    obtain ⟨m1, prev⟩ :=
      Trace.zeroSlots_rsp_sub (n := n)
        { trace := ready.trace
          kBounds := ready.kBounds
          slotRange := ready.slotRange
          nLe := by omega
          instrsAt := fun i hi => ready.instrsAt i (by omega)
          rspHeld := ready.rspHeld
          rcxZero := ready.rcxZero
          writable := fun i hi => ready.writable i (by omega) }
    have hdisp : 8 * n ≤ 24 := by omega
    have tr2 :=
      prev.trace.store64_rsp_sub (k := k) (disp := 8 * n)
        ⟨ready.instrsAt n (by omega), ⟨prev.rspEq, hk, by omega⟩,
          (prev.otherRegs .rcx (by decide)).trans ready.rcxZero,
          prev.kept.writable (ready.writable n (by omega))⟩
    refine
      ⟨_, tr2,
        prev.kept.trans
          (Kept.of_stored ⟨rfl, rfl, (ready.slotRange _ hdisp).1, (ready.slotRange _ hdisp).2⟩),
        by simpa [MachState.stored, markBytes] using prev.rspEq, fun r hne => by
        simpa [MachState.stored, markBytes] using prev.otherRegs r hne, prev.world, prev.exitStatus,
        fun x hx => ?_, fun x hx => by
        simp only [MachState.stored, markBytes]
        split <;>
          first
          | rfl
          | exact prev.undefPres x hx⟩
    simp only [MachState.stored, markBytes]
    split
    · rfl
    · exact prev.undefRange x (by omega)

/-- Entry data for a `ReadFile` or `WriteFile` runtime stub call. This is data. -/
private structure TransferCallData where
  /-- runtime call descriptor -/
  call : RuntimeCall
  /-- installed C entries -/
  cEntries : List CEntry
  /-- kernel32 transfer function name, `"ReadFile"` or `"WriteFile"` -/
  fnName : String
  /-- execution context for the stub -/
  ctx : RunCtx
  /-- entry stack pointer word -/
  rsp : BitVec 64
  /-- stream index word from `rdi` -/
  fd : BitVec 64
  /-- buffer address word from `rsi` -/
  buf : BitVec 64
  /-- byte count word from `rdx` -/
  len : BitVec 64
  /-- entry `rbp` word -/
  rbp0 : BitVec 64
  /-- entry `rbx` word -/
  rbx0 : BitVec 64
  /-- entry `r12` word -/
  r120 : BitVec 64
  /-- return address word at `[rsp]` -/
  retAddr : BitVec 64
  /-- Win32 handle word for stream `fd` -/
  handleWord : BitVec 64

/-- Proof preconditions for a `ReadFile` or `WriteFile` runtime stub call. This is proof-only
evidence. -/
private structure TransferCallReady (d : TransferCallData) : Prop where
  /-- `d.call.number` and `d.fnName` match `0/"ReadFile"` or `1/"WriteFile"` -/
  fnMatches :
    (d.call.number = 0 ∧ d.fnName = "ReadFile") ∨ (d.call.number = 1 ∧ d.fnName = "WriteFile")
  /-- `d.ctx.instrs` equals `transferInstrs d.fnName` -/
  instrsEq : d.ctx.instrs = transferInstrs d.fnName
  /-- `d.ctx.env` equals `withC d.call.env d.cEntries` -/
  envEq : d.ctx.env = withC d.call.env d.cEntries
  /-- `d.ctx.loaded` equals `d.call.loaded` -/
  loadedEq : d.ctx.loaded = d.call.loaded
  /-- `d.ctx.base` equals `d.call.state` -/
  baseEq : d.ctx.base = d.call.state
  /-- initial zero-step trace -/
  trace0 : Trace ⟨d.ctx, d.rsp, 0, 0, d.call.state⟩
  /-- `rsp` holds `d.rsp` at entry -/
  rspEq : d.call.state.regs .rsp = some d.rsp
  /-- `d.rsp` is 8 above a 16-byte boundary -/
  rspAligned : d.rsp.toNat % 16 = 8
  /-- at least 128 bytes lie below `d.rsp` -/
  minAddr : 128 ≤ d.rsp.toNat
  /-- `d.rsp + 8` fits in 64 bits -/
  maxAddr : d.rsp.toNat + 8 < 2 ^ 64
  /-- the 136-byte runtime stack window is writable -/
  stackWritable : d.call.state.mem.writable (d.rsp.toNat - 128) 136 = true
  /-- `[d.rsp]` holds the return address `d.retAddr` -/
  retLoaded : d.call.state.loadAt 8 d.rsp.toNat = some (some d.retAddr)
  /-- `rdi` holds `d.fd` -/
  fdEq : d.call.state.regs .rdi = some d.fd
  /-- `d.fd` is below 3 -/
  fdLt : d.fd.toNat < 3
  /-- `rsi` holds `d.buf` -/
  bufEq : d.call.state.regs .rsi = some d.buf
  /-- `rdx` holds `d.len` -/
  lenEq : d.call.state.regs .rdx = some d.len
  /-- `d.len` fits in 32 bits -/
  lenLt : d.len.toNat < 2 ^ 32
  /-- for `read`, the buffer is writable -/
  readWritable : d.call.number = 0 → d.call.state.mem.writable d.buf.toNat d.len.toNat = true
  /-- for `write`, the buffer is readable and defined -/
  writeReadable :
    d.call.number = 1 →
      d.call.state.mem.readable d.buf.toNat d.len.toNat = true ∧
        !d.call.state.anyUndef d.buf.toNat d.len.toNat
  /-- the buffer is empty or disjoint from `[rsp - 128, rsp + 8)` -/
  bufApart :
    d.len.toNat = 0 ∨ d.buf.toNat + d.len.toNat ≤ d.rsp.toNat - 128 ∨ d.rsp.toNat + 8 ≤ d.buf.toNat
  /-- `rbp` holds `d.rbp0` -/
  rbpEq : d.call.state.regs .rbp = some d.rbp0
  /-- `rbx` holds `d.rbx0` -/
  rbxEq : d.call.state.regs .rbx = some d.rbx0
  /-- `r12` holds `d.r120` -/
  r12Eq : d.call.state.regs .r12 = some d.r120
  /-- `stdHandles[d.fd]?` equals `d.handleWord.toNat` -/
  handleAt : d.call.loaded.stdHandles[d.fd.toNat]? = some d.handleWord.toNat
  /-- `stdHandles.idxOf? d.handleWord.toNat` equals `d.fd.toNat` -/
  handleIdx : d.call.loaded.stdHandles.idxOf? d.handleWord.toNat = some d.fd.toNat
  /-- kernel32 symbol calls resolve to loaded import thunks -/
  thunks :
    ∀ sym a,
      d.ctx.placement.symbolAddr sym = some a →
        d.ctx.loaded.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 a) =
          some ⟨sym, a⟩

/-- Paired entry data and proof preconditions for a `ReadFile` or `WriteFile` call. This is a mix:
`data` holds the call data and `ready` holds the proof preconditions. -/
private structure TransferSetup where
  /-- call and register data -/
  data : TransferCallData
  /-- proof preconditions on `data` -/
  ready : TransferCallReady data

/-- Transfer calls never have syscall number 60. -/
private theorem TransferSetup.ne60 (s : TransferSetup) : s.data.call.number ≠ 60 := by
  rcases s.ready.fnMatches with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega

/-- Instruction `k` of `s.data.ctx.instrs` matches `transferInstrs s.data.fnName`. -/
private theorem TransferSetup.instrAt (s : TransferSetup) (k : Nat) {i : Instr}
    (h : (transferInstrs s.data.fnName)[k]? = some i) : s.data.ctx.instrs[k]? = some i := by
  rw [s.ready.instrsEq]
  exact h

/-- State reached after the 9-instruction prologue of `transferInstrs`. This is proof-only
evidence. -/
private structure TransferPrologue (s : TransferSetup) (m : MachState) : Prop where
  /-- trace at instruction 9 after 9 steps -/
  trace : Trace ⟨s.data.ctx, s.data.rsp, 9, 9, m⟩
  /-- world state is unchanged -/
  world : m.world = s.data.call.state.world
  /-- `rsp` is lowered by 72 bytes -/
  rspEq : m.regs .rsp = some (s.data.rsp - 72)
  /-- `rbx` saves the buffer address -/
  rbxEq : m.regs .rbx = some s.data.buf
  /-- `r12` saves the transfer length -/
  r12Eq : m.regs .r12 = some s.data.len
  /-- `rcx` holds `(-10) - fd` for `GetStdHandle` -/
  rcxEq : m.regs .rcx = some (BitVec.ofNat 64 (2 ^ 64 - 10) - s.data.fd)
  /-- memory outside `[rsp - 128, rsp)` is kept -/
  kept : Kept s.data.call.state m (s.data.rsp.toNat - 128) s.data.rsp.toNat
  /-- saved `rbp` reads back from `rsp - 8` -/
  savedRbp : m.loadAt 8 (s.data.rsp.toNat - 8) = some (some s.data.rbp0)
  /-- saved `rbx` reads back from `rsp - 16` -/
  savedRbx : m.loadAt 8 (s.data.rsp.toNat - 16) = some (some s.data.rbx0)
  /-- saved `r12` reads back from `rsp - 24` -/
  savedR12 : m.loadAt 8 (s.data.rsp.toNat - 24) = some (some s.data.r120)
  /-- unmodified registers keep their entry values -/
  otherRegs :
    ∀ r, r ≠ .rcx → r ≠ .r12 → r ≠ .rbx → r ≠ .rsp → r ≠ .rbp → m.regs r = s.data.call.state.regs r
  /-- defined bytes remain defined -/
  undefPres : ∀ x, s.data.call.state.undef x = false → m.undef x = false

/-- State reached after the first 4 instructions of `transferInstrs` push `rbp`, link `rbp`, and
push `rbx` and `r12`. This is proof-only evidence. -/
private structure TransferPushesOut (s : TransferSetup) (s4 : MachState) : Prop where
  /-- trace at instruction 4 after 4 steps -/
  trace : Trace ⟨s.data.ctx, s.data.rsp, 4, 4, s4⟩
  /-- world state is unchanged -/
  world : s4.world = s.data.call.state.world
  /-- `rsp` is lowered by 24 bytes -/
  rspEq : s4.regs .rsp = some (s.data.rsp - 24)
  /-- memory outside `[rsp - 128, rsp)` is kept -/
  kept : Kept s.data.call.state s4 (s.data.rsp.toNat - 128) s.data.rsp.toNat
  /-- saved `rbp` reads back from `rsp - 8` -/
  savedRbp : s4.loadAt 8 (s.data.rsp.toNat - 8) = some (some s.data.rbp0)
  /-- saved `rbx` reads back from `rsp - 16` -/
  savedRbx : s4.loadAt 8 (s.data.rsp.toNat - 16) = some (some s.data.rbx0)
  /-- saved `r12` reads back from `rsp - 24` -/
  savedR12 : s4.loadAt 8 (s.data.rsp.toNat - 24) = some (some s.data.r120)
  /-- registers other than `rsp` and `rbp` match entry values -/
  otherRegs : ∀ r, r ≠ .rsp → r ≠ .rbp → s4.regs r = s.data.call.state.regs r
  /-- defined bytes remain defined -/
  undefPres : ∀ x, s.data.call.state.undef x = false → s4.undef x = false

/-- The first 4 instructions of `transferInstrs` push `rbp`, `rbx`, and `r12`. -/
private theorem transfer_prologue_pushes (s : TransferSetup) : ∃ s4, TransferPushesOut s s4 := by
  have hmin := s.ready.minAddr
  obtain ⟨s1, p1⟩ :=
    s.ready.trace0.pushSub (off := 0)
      ⟨s.instrAt 0 rfl, by simpa using s.ready.rspEq, s.ready.rbpEq, hmin, by decide, by
        dsimp only
        exact writable_sub s.ready.stackWritable (by omega) (by omega)⟩
  have hp1k : Kept s.data.call.state s1 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 0) := p1.kept
  have hk01 : Kept s.data.call.state s1 (s.data.rsp.toNat - 128) s.data.rsp.toNat := by
    simpa using hp1k
  have tr1 : Trace ⟨s.data.ctx, s.data.rsp, 1, 1, s1⟩ := p1.trace
  have tr2 : Trace ⟨s.data.ctx, s.data.rsp, 2, 2, _⟩ :=
    tr1.movRR ⟨s.instrAt 1 rfl, p1.rspEq, by decide⟩
  obtain ⟨s3, p3⟩ :=
    tr2.pushSub (off := 8)
      ⟨s.instrAt 2 rfl, by
        simp [setReg]
        exact p1.rspEq, by
        simp [setReg]
        rw [p1.otherRegs .rbx (by decide)]
        exact s.ready.rbxEq, hmin, by decide, by
        dsimp only
        exact hk01.writable (writable_sub s.ready.stackWritable (by omega) (by omega))⟩
  have hp3k : Kept _ s3 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 8) := p3.kept
  have hk03 : Kept s.data.call.state s3 (s.data.rsp.toNat - 128) s.data.rsp.toNat :=
    hk01.trans (Kept.widenHi ⟨hp3k.regions, hp3k.bytes, hp3k.undef⟩ (by omega))
  have tr3 : Trace ⟨s.data.ctx, s.data.rsp, 3, 3, s3⟩ := p3.trace
  obtain ⟨s4, p4⟩ :=
    tr3.pushSub (off := 16)
      ⟨s.instrAt 3 rfl, p3.rspEq, by
        rw [p3.otherRegs .r12 (by decide)]
        simp [setReg]
        rw [p1.otherRegs .r12 (by decide)]
        exact s.ready.r12Eq, hmin, by decide, by
        dsimp only
        exact hk03.writable (writable_sub s.ready.stackWritable (by omega) (by omega))⟩
  have hp4k : Kept s3 s4 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 16) := p4.kept
  refine
    ⟨s4, p4.trace, p4.world.trans (p3.world.trans p1.world), p4.rspEq,
      hk03.trans (hp4k.widenHi (by omega)),
      (hp4k.loadAt_apart (Or.inr (by omega))).trans
        ((Kept.loadAt_apart ⟨hp3k.regions, hp3k.bytes, hp3k.undef⟩ (Or.inr (by omega))).trans
          p1.loaded),
      (hp4k.loadAt_apart (Or.inr (by omega))).trans p3.loaded, p4.loaded, fun r hsp hbp => by
      rw [p4.otherRegs r hsp, p3.otherRegs r hsp]
      simp [setReg, hbp]
      exact p1.otherRegs r hsp, fun x hx => p4.undefPres x (p3.undefPres x (p1.undefPres x hx))⟩

/-- The 9-instruction prologue of `transferInstrs` establishes `TransferPrologue`. -/
private theorem transfer_prologue (s : TransferSetup) : ∃ m, TransferPrologue s m := by
  have hmin := s.ready.minAddr
  obtain ⟨s4, p4⟩ := transfer_prologue_pushes s
  have h72 : (s.data.rsp - 72).toNat = s.data.rsp.toNat - 72 := sub_toNat s.data.rsp 72 (by omega)
  have tr9 :=
    (((((p4.trace.aluRI_rsp (nextR := s.data.rsp - 72)
                      ⟨s.instrAt 4 rfl, p4.rspEq,
                        congrArg some (bv_sub_sub s.data.rsp 24 48 (by omega) (by omega)), by
                        dsimp only
                        rw [h72]
                        exact ⟨by omega, by omega⟩⟩).movRR
                  ⟨s.instrAt 5 rfl, by
                    simp [setReg]
                    exact (p4.otherRegs .rsi (by decide) (by decide)).trans s.ready.bufEq, by
                    decide⟩).movRR
              ⟨s.instrAt 6 rfl, by
                simp [setReg]
                exact (p4.otherRegs .rdx (by decide) (by decide)).trans s.ready.lenEq, by
                decide⟩).reg
          ⟨s.instrAt 7 rfl, rfl, rfl, by decide⟩).aluRR
      ⟨s.instrAt 8 rfl, by simp [setReg], by
        simp [setReg]
        exact (p4.otherRegs .rdi (by decide) (by decide)).trans s.ready.fdEq,
        (rfl :
          (AluOp.sub.eval (BitVec.ofNat 64 (2 ^ 64 - 10)) s.data.fd).value =
            some (BitVec.ofNat 64 (2 ^ 64 - 10) - s.data.fd)),
        by decide⟩)
  exact
    ⟨_, tr9, p4.world, by simp [setReg], by simp [setReg], by simp [setReg], by simp [setReg],
      ⟨p4.kept.regions, p4.kept.bytes, p4.kept.undef⟩, loadAt_eq_of rfl rfl p4.savedRbp,
      loadAt_eq_of rfl rfl p4.savedRbx, loadAt_eq_of rfl rfl p4.savedR12, fun _ h1 h2 h3 h4 h5 => by
      simp only [setReg, h1, h2, h3, h4, ↓reduceIte]
      exact p4.otherRegs _ h4 h5, p4.undefPres⟩

/-- State reached after calling `GetStdHandle` and loading the 5 arguments of `ReadFile` or
`WriteFile`. This is proof-only evidence. -/
private structure TransferArgsReady (s : TransferSetup) (m : MachState) : Prop where
  /-- trace at instruction 16 after 17 steps -/
  trace : Trace ⟨s.data.ctx, s.data.rsp, 16, 17, m⟩
  /-- memory outside `[rsp - 128, rsp)` is kept -/
  kept : Kept s.data.call.state m (s.data.rsp.toNat - 128) s.data.rsp.toNat
  /-- saved `rbp` reads back from `rsp - 8` -/
  savedRbp : m.loadAt 8 (s.data.rsp.toNat - 8) = some (some s.data.rbp0)
  /-- saved `rbx` reads back from `rsp - 16` -/
  savedRbx : m.loadAt 8 (s.data.rsp.toNat - 16) = some (some s.data.rbx0)
  /-- saved `r12` reads back from `rsp - 24` -/
  savedR12 : m.loadAt 8 (s.data.rsp.toNat - 24) = some (some s.data.r120)
  /-- the fifth stack argument `lpOverlapped` at `rsp - 40` is zero -/
  savedZero : m.loadAt 8 (s.data.rsp.toNat - 40) = some (some 0)
  /-- `rsp` holds `rsp - 72` -/
  rspEq : m.regs .rsp = some (s.data.rsp - 72)
  /-- `rcx` holds the standard handle `s.data.handleWord` -/
  rcxEq : m.regs .rcx = some s.data.handleWord
  /-- `rdx` holds the buffer address `s.data.buf` -/
  rdxEq : m.regs .rdx = some s.data.buf
  /-- `r8` holds the transfer length `s.data.len` -/
  r8Eq : m.regs .r8 = some s.data.len
  /-- `r9` holds the byte-count slot address `rsp - 32` -/
  r9Eq : m.regs .r9 = some (BitVec.ofNat 64 (s.data.rsp.toNat - 32))
  /-- callee-saved registers outside `rbx`, `r12`, `rbp` keep their entry values -/
  otherRegs :
    ∀ r,
      r ∉ win64Volatile →
        r ≠ .rax → r ≠ .rsp → r ≠ .r12 → r ≠ .rbx → r ≠ .rbp → m.regs r = s.data.call.state.regs r
  /-- world state is unchanged -/
  world : m.world = s.data.call.state.world
  /-- defined bytes outside the Win64 shadow space `[rsp - 72, rsp - 40)` stay defined -/
  undefPres :
    ∀ x,
      x < s.data.rsp.toNat - 72 ∨ s.data.rsp.toNat - 40 ≤ x →
        s.data.call.state.undef x = false → m.undef x = false

/-- Outcome of calling `GetStdHandle` from the prologue state `m9`. This is proof-only
evidence. -/
private structure GetStdDone (s : TransferSetup) (m9 s11 : MachState) : Prop where
  /-- trace at instruction 10 after 11 steps -/
  trace : Trace ⟨s.data.ctx, s.data.rsp, 10, 11, s11⟩
  /-- memory outside `[rsp - 128, rsp - 24)` agrees with `m9` -/
  kept : Kept m9 s11 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 24)
  /-- `rsp` holds `rsp - 72` -/
  rspEq : s11.regs .rsp = some (s.data.rsp - 72)
  /-- `rax` holds the standard handle `s.data.handleWord` -/
  raxEq : s11.regs .rax = some s.data.handleWord
  /-- non-volatile registers agree with `m9` -/
  nonVol : ∀ r, r ∉ win64Volatile → r ≠ .rax → r ≠ .rsp → s11.regs r = m9.regs r
  /-- world state agrees with `m9` -/
  world : s11.world = m9.world
  /-- defined bytes outside `[rsp - 72, rsp - 40)` stay defined -/
  undefPres :
    ∀ x,
      x < s.data.rsp.toNat - 72 ∨ s.data.rsp.toNat - 40 ≤ x →
        m9.undef x = false → s11.undef x = false

/-- Evaluates the `GetStdHandle` kernel32 thunk step from `s10` to `s11`. -/
private theorem transfer_getStd_step (s : TransferSetup) {m9 s10 : MachState}
    (hp : TransferPrologue s m9)
    (c10 : CallThunkOut ⟨s.data.ctx, s.data.rsp, 9, 9, m9⟩ "GetStdHandle" 72 s10) :
    s.data.ctx.step s10 =
      some
        (callS s10 s.data.handleWord (s.data.rsp - 72) (s.data.ctx.pcAddr 10)
          (s.data.rsp - 80).toNat) := by
  have hmin := s.ready.minAddr
  have halign := s.ready.rspAligned
  have h80 : (s.data.rsp - 80).toNat = s.data.rsp.toNat - 80 := sub_toNat s.data.rsp 80 (by omega)
  have hc10k : Kept m9 s10 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 72) := c10.kept
  exact
    c10.stepKernel.trans
      (k32_getStd s.data.ctx.env
        { rspHeld := by simpa using c10.rspEq
          aligned := by
            rw [h80]
            omega
          shadowWritable :=
            (hp.kept.trans (hc10k.widenHi (by omega))).writable
              (by
                rw [h80]
                exact writable_sub s.ready.stackWritable (by omega) (by omega))
          popEq := c10.popEq
          rcxHeld := (c10.otherRegs .rcx (by decide)).trans hp.rcxEq
          streamEq := stdStream_sub_ten s.ready.fdLt
          handleAt := by
            rw [s.ready.loadedEq]
            exact s.ready.handleAt
          nextRspEq := bv_sub_add s.data.rsp 80 8 (by omega) (by omega) })

/-- `call GetStdHandle` from the prologue state `m9` yields `GetStdDone`. -/
private theorem transfer_call_getStd (s : TransferSetup) {m9 : MachState}
    (hp : TransferPrologue s m9) : ∃ s11, GetStdDone s m9 s11 := by
  have hmin := s.ready.minAddr
  have h80 : (s.data.rsp - 80).toNat = s.data.rsp.toNat - 80 := sub_toNat s.data.rsp 80 (by omega)
  obtain ⟨s10, c10⟩ :=
    hp.trace.callThunkSub (off := 72)
      ⟨s.instrAt 9 rfl, hp.rspEq, hmin, by decide, by
        dsimp only
        exact hp.kept.writable (writable_sub s.ready.stackWritable (by omega) (by omega)),
        s.ready.thunks "GetStdHandle"⟩
  have hc10k : Kept m9 s10 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 72) := c10.kept
  have hrs10 : s10.regs .rsp = some (s.data.rsp - 80) := by simpa using c10.rspEq
  let s11 :=
    callS s10 s.data.handleWord (s.data.rsp - 72) (s.data.ctx.pcAddr 10) (s.data.rsp - 80).toNat
  have hwin11 : s.data.ctx.step s10 = some s11 := transfer_getStd_step s hp c10
  have hk91 :=
    (hc10k.widenHi (hi' := s.data.rsp.toNat - 24) (by omega)).trans
      (Kept.of_callS (s := s10) (rx := s.data.handleWord) (rs := s.data.rsp - 72) (rp :=
        s.data.ctx.pcAddr 10) (sh := (s.data.rsp - 80).toNat) (lo := s.data.rsp.toNat - 128) (hi :=
        s.data.rsp.toNat - 24)
        (by
          rw [h80]
          omega)
        (by
          rw [h80]
          omega))
  have hs11 : s11.regs .rsp = some (s.data.rsp - 72) := by simp [s11, callS, setReg]
  obtain ⟨hrun11, hsp11⟩ :=
    hp.trace.step2_sp
      ⟨c10.stepCall, hwin11, spIn_sub 80 hmin (by decide) hrs10, spIn_sub 72 hmin (by decide) hs11⟩
  refine
    ⟨s11,
      ⟨hrun11, by
        dsimp [s11, callS, MachState.forgetRegs, setReg]
        exact c10.exitStatus.trans hp.trace.running, c10.placed, by simp [s11, callS], hsp11⟩,
      hk91, hs11, by simp [s11, callS, setReg], fun _ h1 h2 h3 =>
      (callS_regs_ne ⟨h1, h2, h3⟩).trans (c10.otherRegs _ h3), c10.world, fun x hxRng hx => by
      simp only [s11, callS, markBytes]
      split <;>
        first
        | ( rw [h80] at *
            omega)
        | exact c10.undefPres x hx⟩

/-- The 6 argument-setup instructions following `GetStdHandle` run into `mid16`. -/
private theorem transfer_setup_args_trace (s : TransferSetup) {m9 s11 : MachState}
    (hp : TransferPrologue s m9) (g : GetStdDone s m9 s11)
    (hw40 : s11.mem.writable (s.data.rsp.toNat - 40) 8 = true) :
    Trace
      ⟨s.data.ctx, s.data.rsp, 16, 17,
        nx s.data.ctx 15
          ((((((s11.setReg .rcx s.data.handleWord).setReg .rdx s.data.buf).setReg .r8
                        s.data.len).setReg
                    .r9 (BitVec.ofNat 64 (s.data.rsp.toNat - (72 - 40)))).setReg
                .rax 0#64).stored
            8 (s.data.rsp.toNat - (72 - 32)) 0#64)⟩ := by
  have hmin := s.ready.minAddr
  have tr13 : Trace ⟨s.data.ctx, s.data.rsp, 13, 14, _⟩ :=
    ((g.trace.movRR ⟨s.instrAt 10 rfl, g.raxEq, by decide⟩).movRR
          ⟨s.instrAt 11 rfl, by
            simp [setReg]
            exact (g.nonVol .rbx (by decide) (by decide) (by decide)).trans hp.rbxEq, by
            decide⟩).movRR
      ⟨s.instrAt 12 rfl, by
        simp [setReg]
        exact (g.nonVol .r12 (by decide) (by decide) (by decide)).trans hp.r12Eq, by decide⟩
  have tr15 : Trace ⟨s.data.ctx, s.data.rsp, 15, 16, _⟩ :=
    (tr13.lea_rsp_sub (k := 72) (disp := 40)
          ⟨s.instrAt 13 rfl,
            ⟨by
              simp [setReg]
              exact g.rspEq, by
              dsimp only
              omega, by omega⟩,
            by decide⟩).reg
      ⟨s.instrAt 14 rfl, rfl, rfl, by decide⟩
  exact
    tr15.store64_rsp_sub (k := 72) (disp := 32)
      ⟨s.instrAt 15 rfl,
        ⟨by
          simp [setReg]
          exact g.rspEq, by
          dsimp only
          omega, by decide⟩,
        rfl, hw40⟩

/-- `GetStdHandle` and the following argument setup prepare all 5 arguments of `ReadFile` or
`WriteFile`. -/
private theorem transfer_getStdHandle (s : TransferSetup) {m9 : MachState}
    (hp : TransferPrologue s m9) : ∃ m, TransferArgsReady s m := by
  have hmin := s.ready.minAddr
  obtain ⟨s11, g⟩ := transfer_call_getStd s hp
  have hw40 : s11.mem.writable (s.data.rsp.toNat - 40) 8 = true :=
    (hp.kept.trans (g.kept.widenHi (by omega))).writable
      (writable_sub s.ready.stackWritable (by omega) (by omega))
  have tr17 := transfer_setup_args_trace s hp g hw40
  let mid16 :=
    nx s.data.ctx 15
      ((((((s11.setReg .rcx s.data.handleWord).setReg .rdx s.data.buf).setReg .r8 s.data.len).setReg
                .r9 (BitVec.ofNat 64 (s.data.rsp.toNat - (72 - 40)))).setReg
            .rax 0#64).stored
        8 (s.data.rsp.toNat - (72 - 32)) 0#64)
  have hk96 : Kept m9 mid16 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 24) :=
    g.kept.trans
      (Kept.of_stored (b := s11) (t := mid16) (c := 8) (a := s.data.rsp.toNat - 40) (v := 0#64)
        (lo := s.data.rsp.toNat - 128) (hi := s.data.rsp.toNat - 24) ⟨rfl, rfl, by omega, by omega⟩)
  refine
    ⟨mid16, tr17, hp.kept.trans (hk96.widenHi (by omega)),
      loadAt_eq_of rfl rfl ((hk96.loadAt_apart (Or.inr (by omega))).trans hp.savedRbp),
      loadAt_eq_of rfl rfl ((hk96.loadAt_apart (Or.inr (by omega))).trans hp.savedRbx),
      loadAt_eq_of rfl rfl ((hk96.loadAt_apart (Or.inr (by omega))).trans hp.savedR12),
      loadAt_eq_of rfl rfl (MachState.loadAt_stored_same8 s11 0#64 hw40), by
      simp [mid16, MachState.stored, markBytes, setReg, g.rspEq], by
      simp [mid16, MachState.stored, markBytes, setReg], by
      simp [mid16, MachState.stored, markBytes, setReg], by
      simp [mid16, MachState.stored, markBytes, setReg], by
      simp [mid16, MachState.stored, markBytes, setReg], fun r hnvol hnax hnsp hr12n hbxn hbpn =>
      ?_, g.world.trans hp.world, fun x hxRng hx => ?_⟩
  · have hrcx : r ≠ .rcx := by
      revert hnvol
      cases r <;> decide
    have hrdx : r ≠ .rdx := by
      revert hnvol
      cases r <;> decide
    have hr8 : r ≠ .r8 := by
      revert hnvol
      cases r <;> decide
    have hr9 : r ≠ .r9 := by
      revert hnvol
      cases r <;> decide
    simp only [mid16, MachState.stored, markBytes, setReg, hnax, hrcx, hrdx, hr8, hr9, ↓reduceIte]
    exact (g.nonVol r hnvol hnax hnsp).trans (hp.otherRegs r hrcx hr12n hbxn hnsp hbpn)
  · simp only [mid16, MachState.stored, markBytes, setReg]
    split <;>
      first
      | rfl
      | exact g.undefPres x hxRng (hp.undefPres x hx)

/-- State reached after calling `ReadFile` or `WriteFile`. This is proof-only evidence. -/
private structure TransferIoDone (s : TransferSetup) (m17 m : MachState) (out : CallOutcome 64)
    (ev : Event) : Prop where
  /-- trace at instruction 17 after 19 steps -/
  trace : Trace ⟨s.data.ctx, s.data.rsp, 17, 19, m⟩
  /-- `SyscallSpec.linux.perform` at entry yields `out` -/
  perf :
    SyscallSpec.linux.perform s.data.ctx.env.oracle s.data.call.state.world s.data.call.state.mem
        [BitVec.ofNat 64 s.data.call.number, (s.data.call.state.regs .rdi).getD 0, s.data.buf,
          s.data.len] =
      some out
  /-- `out.world` appends `[ev]` to entry world -/
  worldOut : out.world = s.data.call.state.world ++ [ev]
  /-- `m.world` equals `out.world` -/
  worldEv : m.world = out.world
  /-- `ev` is the syscall event for `s.data.call.number` -/
  evName : ev.call.name = .syscall s.data.call.number
  /-- memory regions match `m17` -/
  memRegions : m.mem.regions = m17.mem.regions
  /-- outside `[rsp - 128, rsp)`, bytes and definedness match `out` and `tTgt` -/
  keptAll :
    ∀ a,
      a < s.data.rsp.toNat - 128 ∨ s.data.rsp.toNat ≤ a →
        m.mem.bytes a = out.mem.bytes a ∧
          m.undef a =
            (tTgt s.data.call.state out.mem s.data.call.number s.data.buf s.data.len).undef a
  /-- the 32-bit byte count reads back from `rsp - 32` -/
  loadCount :
    m.loadAt 4 (s.data.rsp.toNat - 32) = some (some (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32)))
  /-- `rsp` holds `rsp - 72` -/
  rspEq : m.regs .rsp = some (s.data.rsp - 72)
  /-- non-volatile registers match `m17` -/
  otherRegs : ∀ r, r ∉ win64Volatile → r ≠ .rax → r ≠ .rsp → m.regs r = m17.regs r
  /-- the machine remains running -/
  exitNone : m.exitStatus = none
  /-- defined bytes outside `[rsp - 72, rsp - 40)` stay defined -/
  undefOutside :
    ∀ x,
      x < s.data.rsp.toNat - 72 ∨ s.data.rsp.toNat - 40 ≤ x →
        (∀ a, s.data.call.state.undef a = false) → m.undef x = false
  /-- saved callee-saved stack slots in `[rsp - 24, rsp)` are preserved -/
  loadSaved :
    ∀ {a : Nat} {v : BitVec 64},
      s.data.rsp.toNat - 24 ≤ a →
        a + 8 ≤ s.data.rsp.toNat → m17.loadAt 8 a = some (some v) → m.loadAt 8 a = some (some v)
  /-- the return address at `[rsp]` is preserved -/
  loadRet :
    ∀ {v : BitVec 64},
      s.data.call.state.loadAt 8 s.data.rsp.toNat = some (some v) →
        m.loadAt 8 s.data.rsp.toNat = some (some v)

/-- Data parameters for `transfer_ioLoadCon`. This is data. -/
private structure IoLoadConSite where
  /-- entry stack pointer word -/
  rsp : BitVec 64
  /-- transfer buffer address -/
  buf : BitVec 64
  /-- transfer length -/
  len : BitVec 64
  /-- state after the Linux system call -/
  called : MachState
  /-- state after storing the 32-bit byte count -/
  counted : MachState
  /-- state after returning from kernel32 -/
  s18 : MachState
  /-- state at the kernel32 thunk entry -/
  s17 : MachState

/-- Bundled preservation witnesses across the `ReadFile`/`WriteFile` kernel32 call. This is
proof-only evidence. -/
private structure IoLoadConReady (site : IoLoadConSite) : Prop where
  /-- the transfer buffer is empty or disjoint from `[rsp - 128, rsp + 8)` -/
  apart :
    site.len.toNat = 0 ∨
      site.buf.toNat + site.len.toNat ≤ site.rsp.toNat - 128 ∨ site.rsp.toNat + 8 ≤ site.buf.toNat
  /-- memory regions agree between `s18` and `s17` -/
  regions : site.s18.mem.regions = site.s17.mem.regions
  /-- storing the count only touched `[rsp - 128, rsp - 24)` -/
  keptCount : Kept site.called site.counted (site.rsp.toNat - 128) (site.rsp.toNat - 24)
  /-- returning from kernel32 only touched `[rsp - 128, rsp - 24)` -/
  keptRet : Kept site.counted site.s18 (site.rsp.toNat - 128) (site.rsp.toNat - 24)
  /-- bytes and definedness outside `[buf, buf + len)` agree between `called` and `s17` -/
  outsideBuf :
    ∀ a,
      ¬(site.buf.toNat ≤ a ∧ a < site.buf.toNat + site.len.toNat) →
        site.called.mem.bytes a = site.s17.mem.bytes a ∧ site.called.undef a = site.s17.undef a

/-- Query witnessing an 8-byte stack load in `[rsp - 24, rsp + 8)` before the I/O call. This is
proof-only evidence. -/
private structure IoLoadQuery (site : IoLoadConSite) (b : MachState) (a hi : Nat) (v : BitVec 64) :
    Prop where
  /-- memory outside `[rsp - 128, hi)` agrees between `b` and `s17` -/
  kept : Kept b site.s17 (site.rsp.toNat - 128) hi
  /-- `a` sits in `[rsp - 24, rsp + 8)` at or above `hi` -/
  bounds : site.rsp.toNat - 24 ≤ a ∧ hi ≤ a ∧ a + 8 ≤ site.rsp.toNat + 8
  /-- `b` holds `v` at `a` -/
  loaded : b.loadAt 8 a = some (some v)

/-- An 8-byte stack load in `[rsp - 24, rsp + 8)` is preserved across the I/O kernel32 call. -/
private theorem transfer_ioLoadCon {site : IoLoadConSite} {b : MachState} {a hi : Nat}
    {v : BitVec 64} (io : IoLoadConReady site) (q : IoLoadQuery site b a hi v) :
    site.s18.loadAt 8 a = some (some v) := by
  have haR : ∀ i < 8, ¬(site.buf.toNat ≤ a + i ∧ a + i < site.buf.toNat + site.len.toNat) := by
    intro i hi' ⟨_, _⟩
    have hb := q.bounds
    rcases io.apart with hz | hloB | hhiB <;> omega
  have hb := q.bounds
  exact
    (MachState.loadAt_congr (io.regions.trans q.kept.regions)
          (fun i hi' =>
            (io.keptRet.bytes _ (by omega)).trans <|
              (io.keptCount.bytes _ (by omega)).trans <|
              (io.outsideBuf _ (haR i hi')).1.trans (q.kept.bytes _ (by omega)))
          (fun i hi' =>
            (io.keptRet.undef _ (by omega)).trans <|
              (io.keptCount.undef _ (by omega)).trans <|
              (io.outsideBuf _ (haR i hi')).2.trans (q.kept.undef _ (by omega)))).trans
      q.loaded

/-- Witness data returned by `transfer_ioCall`. This is data. -/
private structure TransferIoOut where
  /-- machine state after returning from `ReadFile` or `WriteFile` -/
  final : MachState
  /-- Linux system call outcome -/
  outcome : CallOutcome 64
  /-- external event recorded in the world -/
  event : Event

/-- Intermediate witnesses from executing the `ReadFile`/`WriteFile` thunk and kernel32 body. This
is a mix: `s17`, `called`, `counted`, `s18`, `outcome`, and `event` are data, and the remaining
fields are proofs. -/
private structure TransferIoStep (s : TransferSetup) (m16 : MachState) where
  /-- thunk entry state -/
  s17 : MachState
  /-- state after `systemCall` -/
  called : MachState
  /-- state after storing the 32-bit byte count -/
  counted : MachState
  /-- state after returning from kernel32 -/
  s18 : MachState
  /-- Linux system call outcome -/
  outcome : CallOutcome 64
  /-- external event recorded in the world -/
  event : Event
  /-- thunk entry outcome from `callThunkSub` -/
  thunkCall : CallThunkOut ⟨s.data.ctx, s.data.rsp, 16, 17, m16⟩ s.data.fnName 72 s17
  /-- `rsp` at thunk entry equals `s.data.rsp - 80` -/
  rspEq : s17.regs .rsp = some (s.data.rsp - 80)
  /-- memory outside `[rsp - 128, rsp)` agrees between entry and `s17` -/
  kept : Kept s.data.call.state s17 (s.data.rsp.toNat - 128) s.data.rsp.toNat
  /-- Linux system call result at `s17` -/
  sys :
    TransferSysOut
      ⟨s.data.ctx.env, s.data.call.state, s17, s.data.rsp, s.data.fd, s.data.buf, s.data.len,
        s.data.call.number⟩
      outcome event called
  /-- the 4-byte count slot at `s.data.rsp - 32` is writable in `called` -/
  countSlotWritable : called.mem.writable (s.data.rsp - 32).toNat 4 = true
  /-- storing the count into `called` yields `counted` -/
  countStored : called.storeAt 4 (s.data.rsp - 32).toNat (called.regs .rax) = some counted
  /-- `counted` equals `called.stored 4 (s.data.rsp - 32).toNat ...` -/
  countedEq :
    counted = called.stored 4 (s.data.rsp - 32).toNat (BitVec.ofNat 64 event.answer.result)
  /-- `s18` equals `callS counted 1 (s.data.rsp - 72) (s.data.ctx.pcAddr 17) (s.data.rsp - 80).toNat` -/
  s18Eq : s18 = callS counted 1 (s.data.rsp - 72) (s.data.ctx.pcAddr 17) (s.data.rsp - 80).toNat
  /-- `kernel32Call` steps `s17` to `s18` -/
  k32Stepped : kernel32Call s.data.ctx.env s.data.ctx.loaded.stdHandles s.data.fnName s17 = some s18

/-- Preconditions for evaluating `kernel32Call` on `"ReadFile"` or `"WriteFile"` from thunk entry
`s17`. This is proof-only evidence. -/
private structure TransferIoEvalReady (s : TransferSetup) (m16 s17 : MachState)
    (res : TransferSysRes) : Prop where
  /-- argument setup output -/
  argsReady : TransferArgsReady s m16
  /-- thunk call output -/
  thunkCall : CallThunkOut ⟨s.data.ctx, s.data.rsp, 16, 17, m16⟩ s.data.fnName 72 s17
  /-- Linux system call output -/
  sys :
    TransferSysOut
      ⟨s.data.ctx.env, s.data.call.state, s17, s.data.rsp, s.data.fd, s.data.buf, s.data.len,
        s.data.call.number⟩
      res.outcome res.event res.called
  /-- byte-count output slot at `rsp - 32` is writable in `res.called` -/
  countSlotWritable : res.called.mem.writable (s.data.rsp - 32).toNat 4 = true

/-- Evaluates `kernel32Call` on `"ReadFile"` or `"WriteFile"` from thunk entry `s17` after
`transfer_systemCall` produces `res`. -/
private theorem transfer_io_eval_k32 {s : TransferSetup} {m16 s17 : MachState}
    {res : TransferSysRes} (ready : TransferIoEvalReady s m16 s17 res) :
    let counted :=
      res.called.stored 4 (s.data.rsp - 32).toNat (BitVec.ofNat 64 res.event.answer.result)
    let s18 := callS counted 1 (s.data.rsp - 72) (s.data.ctx.pcAddr 17) (s.data.rsp - 80).toNat
    res.called.storeAt 4 (s.data.rsp - 32).toNat (res.called.regs .rax) = some counted ∧
      kernel32Call s.data.ctx.env s.data.ctx.loaded.stdHandles s.data.fnName s17 = some s18 := by
  intro counted s18
  have hmin := s.ready.minAddr
  have halign := s.ready.rspAligned
  have hc17k : Kept m16 s17 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 72) := ready.thunkCall.kept
  have h80 : (s.data.rsp - 80).toNat = s.data.rsp.toNat - 80 := sub_toNat s.data.rsp 80 (by omega)
  have hrs17 : s17.regs .rsp = some (s.data.rsp - 80) := by simpa using ready.thunkCall.rspEq
  have hk17 := ready.argsReady.kept.trans (hc17k.widenHi (by omega))
  have hz17 : s17.loadAt 8 ((s.data.rsp - 80).toNat + 40) = some (some 0) := by
    rw [h80, show s.data.rsp.toNat - 80 + 40 = s.data.rsp.toNat - 40 by omega]
    exact (hc17k.loadAt_apart (Or.inr (by omega))).trans ready.argsReady.savedZero
  have hbv32 : BitVec.ofNat 64 (s.data.rsp.toNat - 32) = s.data.rsp - 32 :=
    BitVec.eq_of_toNat_eq
      (by
        have hlt := s.data.rsp.isLt
        simp [BitVec.toNat_sub]
        omega)
  have hst :
    res.called.storeAt 4 (s.data.rsp - 32).toNat (res.called.regs .rax) = some counted := by
    rw [ready.sys.raxEq]
    exact MachState.storeAt_some _ ready.countSlotWritable
  refine ⟨hst, ?_⟩
  exact
    k32_xfer (k :=
      ⟨s.data.ctx.env, s.data.ctx.loaded.stdHandles, s.data.fnName, s.data.call.number, s17, _,
        res.called, counted, s.data.rsp - 80, s.data.rsp - 72, s.data.ctx.pcAddr 17,
        s.data.handleWord, s.data.fd, s.data.buf, s.data.len, s.data.rsp - 32⟩)
      { symNum := s.ready.fnMatches.elim (fun h => Or.inl ⟨h.2, h.1⟩) fun h => Or.inr ⟨h.2, h.1⟩
        rspHeld := hrs17
        aligned := by
          rw [h80]
          omega
        shadowWritable := by
          rw [h80]
          exact hk17.writable (writable_sub s.ready.stackWritable (by omega) (by omega))
        popEq := ready.thunkCall.popEq
        rcxHeld := (ready.thunkCall.otherRegs .rcx (by decide)).trans ready.argsReady.rcxEq
        idxEq := by
          rw [s.ready.loadedEq]
          exact s.ready.handleIdx
        r8Held := (ready.thunkCall.otherRegs .r8 (by decide)).trans ready.argsReady.r8Eq
        lenLt := s.ready.lenLt
        overlappedZero := hz17
        rdxHeld := (ready.thunkCall.otherRegs .rdx (by decide)).trans ready.argsReady.rdxEq
        sysEq := ready.sys.sysEq
        r9Held :=
          (ready.thunkCall.otherRegs .r9 (by decide)).trans
            (by
              rw [← hbv32]
              exact ready.argsReady.r9Eq)
        storeEq := hst
        nextRspEq := bv_sub_add s.data.rsp 80 8 (by omega) (by omega) }

/-- Executing `call ReadFile` or `call WriteFile` into the thunk evaluates `kernel32Call` and yields
`TransferIoStep`. -/
private theorem transfer_io_kernel32 (s : TransferSetup) {m16 : MachState}
    (ha : TransferArgsReady s m16) : Nonempty (TransferIoStep s m16) := by
  have hmin := s.ready.minAddr
  obtain ⟨s17, c17⟩ :=
    ha.trace.callThunkSub (sym := s.data.fnName) (off := 72)
      ⟨by rcases s.ready.fnMatches with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [s.ready.instrsEq, h] <;> rfl,
        ha.rspEq, hmin, by decide, by
        dsimp only
        exact ha.kept.writable (writable_sub s.ready.stackWritable (by omega) (by omega)),
        s.ready.thunks s.data.fnName⟩
  have hc17k : Kept m16 s17 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 72) := c17.kept
  have hrs17 : s17.regs .rsp = some (s.data.rsp - 80) := by simpa using c17.rspEq
  have hk17 := ha.kept.trans (hc17k.widenHi (by omega))
  obtain ⟨res, sys⟩ :=
    transfer_systemCall (t :=
      ⟨s.data.ctx.env, s.data.call.state, s17, s.data.rsp, s.data.fd, s.data.buf, s.data.len,
        s.data.call.number⟩)
      { num01 := s.ready.fnMatches.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
        syscalls := s.data.ctx.syscalls
        readWritable := s.ready.readWritable
        writeReadable := s.ready.writeReadable
        apart := s.ready.bufApart
        worldEq := c17.world.trans ha.world
        kept := hk17 }
  have hwc2' : res.called.mem.writable (s.data.rsp - 32).toNat 4 = true := by
    have h32 : (s.data.rsp - 32).toNat = s.data.rsp.toNat - 32 := sub_toNat s.data.rsp 32 (by omega)
    rw [h32, (access_of_regions sys.regions _ _).2]
    exact hk17.writable (writable_sub s.ready.stackWritable (by omega) (by omega))
  obtain ⟨hst, hk2⟩ := transfer_io_eval_k32 ⟨ha, c17, sys, hwc2'⟩
  exact
    ⟨⟨s17, res.called,
        res.called.stored 4 (s.data.rsp - 32).toNat (BitVec.ofNat 64 res.event.answer.result),
        callS
          (res.called.stored 4 (s.data.rsp - 32).toNat (BitVec.ofNat 64 res.event.answer.result)) 1
          (s.data.rsp - 72) (s.data.ctx.pcAddr 17) (s.data.rsp - 80).toNat,
        res.outcome, res.event, c17, hrs17, hk17, sys, hwc2', hst, rfl, rfl, hk2⟩⟩

/-- Definedness outside `[rsp - 72, rsp - 40)` holds in `st.s18` when every entry byte is
defined. -/
private theorem transfer_io_undef {s : TransferSetup} {m16 : MachState}
    (ha : TransferArgsReady s m16) (st : TransferIoStep s m16)
    (hdef : ∀ a, s.data.call.state.undef a = false) :
    ∀ x, x < s.data.rsp.toNat - 72 ∨ s.data.rsp.toNat - 40 ≤ x → st.s18.undef x = false := by
  have hmin := s.ready.minAddr
  have h80 : (s.data.rsp - 80).toNat = s.data.rsp.toNat - 80 := sub_toNat s.data.rsp 80 (by omega)
  have hcalledDef :
    ∀ y, y < s.data.rsp.toNat - 72 ∨ s.data.rsp.toNat - 40 ≤ y → st.called.undef y = false := by
    intro y hy
    by_cases hb : s.data.buf.toNat ≤ y ∧ y < s.data.buf.toNat + s.data.len.toNat
    · have hxOut : y < s.data.rsp.toNat - 128 ∨ s.data.rsp.toNat ≤ y := by
        rcases s.ready.bufApart with hz | hlo | hhi <;> omega
      rw [st.sys.keptTgt.undef y hxOut]
      simp only [tTgt]
      split <;>
        first
        | simp
        | exact hdef y
    · exact (st.sys.outsideBuf y hb).2.trans (st.thunkCall.undefPres y (ha.undefPres y hy (hdef y)))
  intro x hx
  rw [st.s18Eq, st.countedEq]
  exact
    callS_undef (s :=
      st.called.stored 4 (s.data.rsp - 32).toNat (BitVec.ofNat 64 st.event.answer.result)) (rx := 1)
      (rs := s.data.rsp - 72) (rp := s.data.ctx.pcAddr 17) (sh := (s.data.rsp - 80).toNat)
      ⟨by
        rw [h80]
        omega, by
        rw [h80]
        omega⟩
      (stored_undef hcalledDef) x hx

/-- Preservation of memory outside `[rsp - 128, rsp - 40)` and count load after `transfer_io_kernel32`.
This is proof-only evidence. -/
private structure TransferIoKept (s : TransferSetup) {m16 : MachState} (st : TransferIoStep s m16) :
    Prop where
  /-- storing the count only modifies `[rsp - 128, rsp - 24)` -/
  keptCount : Kept st.called st.counted (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 24)
  /-- returning from kernel32 only modifies `[rsp - 128, rsp - 40)` -/
  keptCall : Kept st.counted st.s18 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 40)
  /-- memory kept across `systemCall` and count store -/
  memKept : SelTarget.MemKept st.s17.mem st.s18.mem
  /-- the 32-bit byte count reads back from `rsp - 32` -/
  loadCount :
    st.s18.loadAt 4 (s.data.rsp.toNat - 32) =
      some (some (BitVec.ofNat 64 (st.event.answer.result % 2 ^ 32)))

/-- `TransferIoStep` establishes memory preservation and byte-count readback. -/
private theorem transfer_io_kept {s : TransferSetup} {m16 : MachState} (st : TransferIoStep s m16) :
    TransferIoKept s st := by
  have hmin := s.ready.minAddr
  have h80 : (s.data.rsp - 80).toNat = s.data.rsp.toNat - 80 := sub_toNat s.data.rsp 80 (by omega)
  have h32 : (s.data.rsp - 32).toNat = s.data.rsp.toNat - 32 := sub_toNat s.data.rsp 32 (by omega)
  have hkC : Kept st.called st.counted (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 24) := by
    rw [st.countedEq]
    exact
      Kept.of_stored
        ⟨rfl, rfl, by
          rw [h32]
          omega, by
          rw [h32]
          omega⟩
  have hk40 : Kept st.counted st.s18 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 40) := by
    rw [st.s18Eq]
    exact
      Kept.of_callS (s := st.counted) (rx := 1) (rs := s.data.rsp - 72) (rp := s.data.ctx.pcAddr 17)
        (sh := (s.data.rsp - 80).toNat) (lo := s.data.rsp.toNat - 128) (hi := s.data.rsp.toNat - 40)
        (by
          rw [h80]
          omega)
        (by
          rw [h80]
          omega)
  have hmk18 : SelTarget.MemKept st.s17.mem st.s18.mem := by
    rw [st.s18Eq]
    exact (memKept_of_sys st.sys.sysEq).trans (MemKept.of_storeAt st.countStored).1
  refine ⟨hkC, hk40, hmk18, (hk40.loadAt_apart (Or.inr (by omega))).trans ?_⟩
  rw [st.countedEq, ← h32]
  simpa [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)] using
    loadAt_stored_same4 st.called (BitVec.ofNat 64 st.event.answer.result) st.countSlotWritable

/-- `call ReadFile` or `call WriteFile` from `m16` produces `TransferIoDone`. -/
private theorem transfer_ioCall (s : TransferSetup) {m16 : MachState}
    (ha : TransferArgsReady s m16) :
    ∃ res : TransferIoOut, TransferIoDone s m16 res.final res.outcome res.event := by
  have hmin := s.ready.minAddr
  obtain ⟨st⟩ := transfer_io_kernel32 s ha
  have kp := transfer_io_kept st
  have hk24 : Kept st.counted st.s18 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 24) :=
    kp.keptCall.widenHi (by omega)
  have hrsp18 : st.s18.regs .rsp = some (s.data.rsp - 72) := by simp [st.s18Eq, callS, setReg]
  obtain ⟨hrun19, hsp19⟩ :=
    ha.trace.step2_sp
      ⟨st.thunkCall.stepCall, st.thunkCall.stepKernel.trans st.k32Stepped,
        spIn_sub 80 hmin (by decide) st.rspEq, spIn_sub 72 hmin (by decide) hrsp18⟩
  have hsysTgt :
    Kept (tTgt s.data.call.state st.outcome.mem s.data.call.number s.data.buf s.data.len) st.called
      (s.data.rsp.toNat - 128) s.data.rsp.toNat :=
    st.sys.keptTgt
  have hfk := hsysTgt.trans ((kp.keptCount.trans hk24).widenHi (by omega))
  let ioSite : IoLoadConSite :=
    ⟨s.data.rsp, s.data.buf, s.data.len, st.called, st.counted, st.s18, st.s17⟩
  have hioRsp : ioSite.rsp.toNat = s.data.rsp.toNat := rfl
  have ioCon : IoLoadConReady ioSite :=
    ⟨s.ready.bufApart, kp.memKept.regions, kp.keptCount, hk24, st.sys.outsideBuf⟩
  have hc17k : Kept m16 st.s17 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 72) := st.thunkCall.kept
  have hk16 := hc17k.widenHi (by omega : s.data.rsp.toNat - 72 ≤ s.data.rsp.toNat - 24)
  exact
    ⟨⟨st.s18, st.outcome, st.event⟩,
      ⟨hrun19, by
        rw [st.s18Eq, st.countedEq]
        exact st.sys.exitNone, codePlaced_of_kept st.thunkCall.placed kp.memKept, by
        simp [st.s18Eq, callS], hsp19⟩,
      by simpa [s.ready.fdEq] using st.sys.perform, st.sys.worldOut, by
      rw [st.s18Eq, st.countedEq]
      exact st.sys.worldCalled, st.sys.evName, kp.memKept.regions.trans hc17k.regions, fun a ha' =>
      ⟨hfk.bytes a ha', hfk.undef a ha'⟩, kp.loadCount, hrsp18, fun r h1 h2 h3 => by
      rw [st.s18Eq, st.countedEq]
      exact
        (callS_regs_ne ⟨h1, h2, h3⟩).trans
          ((st.sys.otherRegs r h2).trans (st.thunkCall.otherRegs r h3)),
      by
      rw [st.s18Eq, st.countedEq]
      exact st.sys.exitNone, fun x hx hdef => transfer_io_undef ha st hdef x hx, fun hlo hhi hb =>
      transfer_ioLoadCon ioCon ⟨hk16, ⟨hlo, by omega, by omega⟩, hb⟩, fun hb =>
      transfer_ioLoadCon ioCon ⟨st.kept, ⟨by omega, Nat.le_refl _, by omega⟩, hb⟩⟩

/-- Preconditions for popping `r12`, `rbx`, `rbp` and executing `ret`. This is proof-only
evidence. -/
private structure PopSavedRetReady (ctx : RunCtx) (rsp r120 rbx0 rbp0 ra : BitVec 64)
    (m25 : MachState) : Prop where
  /-- trace at instruction 23 after 25 steps -/
  trace : Trace ⟨ctx, rsp, 23, 25, m25⟩
  /-- instruction 23 is `add rsp, 48` -/
  addRspAt : ctx.instrs[23]? = some (.aluRI .add .rsp 48)
  /-- instruction 24 is `pop r12` -/
  popR12At : ctx.instrs[24]? = some (.pop .r12)
  /-- instruction 25 is `pop rbx` -/
  popRbxAt : ctx.instrs[25]? = some (.pop .rbx)
  /-- instruction 26 is `pop rbp` -/
  popRbpAt : ctx.instrs[26]? = some (.pop .rbp)
  /-- instruction 27 is `ret` -/
  retAt : ctx.instrs[27]? = some .ret
  /-- `rsp` holds `rsp - 72` -/
  rspHeld : m25.regs .rsp = some (rsp - 72)
  /-- `rsp` has at least 128 bytes below it -/
  minAddr : 128 ≤ rsp.toNat
  /-- `rsp + 8` fits in 64 bits -/
  maxAddr : rsp.toNat + 8 < 2 ^ 64
  /-- saved `r12` reads back from `rsp - 24` -/
  loadR12 : m25.loadAt 8 (rsp.toNat - 24) = some (some r120)
  /-- saved `rbx` reads back from `rsp - 16` -/
  loadRbx : m25.loadAt 8 (rsp.toNat - 16) = some (some rbx0)
  /-- saved `rbp` reads back from `rsp - 8` -/
  loadRbp : m25.loadAt 8 (rsp.toNat - 8) = some (some rbp0)
  /-- return address reads back from `rsp` -/
  loadRet : m25.loadAt 8 rsp.toNat = some (some ra)

/-- Outcome of popping `r12`, `rbx`, `rbp` and returning to `ra`. This is proof-only evidence. -/
private structure PopSavedRetOut (ctx : RunCtx) (rsp r120 rbx0 rbp0 ra : BitVec 64)
    (m25 final : MachState) : Prop where
  /-- 30 Windows steps reach `final` -/
  run : ctx.run 30 ctx.base = some final
  /-- memory is unchanged -/
  mem : final.mem = m25.mem
  /-- world is unchanged -/
  world : final.world = m25.world
  /-- exit status is unchanged -/
  exitStatus : final.exitStatus = m25.exitStatus
  /-- undefinedness is unchanged -/
  undef : final.undef = m25.undef
  /-- `rip` jumps to `ra` -/
  rip : final.rip = ra
  /-- `rsp` advances to `rsp + 8` -/
  rspEq : final.regs .rsp = some (rsp + 8)
  /-- `rbp` regains `rbp0` -/
  rbpEq : final.regs .rbp = some rbp0
  /-- `rbx` regains `rbx0` -/
  rbxEq : final.regs .rbx = some rbx0
  /-- `r12` regains `r120` -/
  r12Eq : final.regs .r12 = some r120
  /-- all other registers are preserved from `m25` -/
  otherRegs : ∀ r, r ≠ .rsp → r ≠ .rbp → r ≠ .rbx → r ≠ .r12 → final.regs r = m25.regs r
  /-- every intermediate state keeps `rsp` inside `SpWin rsp` -/
  spIn : ∀ k mid, k ≤ 30 → ctx.run k ctx.base = some mid → SpWin rsp mid

/-- The final `add rsp, 48`, three pops, and `ret` of `transferInstrs` restore saved registers and
return. -/
private theorem Trace.pop_saved_ret {ctx : RunCtx} {rsp r120 rbx0 rbp0 ra : BitVec 64}
    {m25 : MachState} (ready : PopSavedRetReady ctx rsp r120 rbx0 rbp0 ra m25) :
    ∃ final : MachState, PopSavedRetOut ctx rsp r120 rbx0 rbp0 ra m25 final := by
  have hmin := ready.minAddr
  have hmax := ready.maxAddr
  have h24 : (rsp - 24).toNat = rsp.toNat - 24 := sub_toNat rsp 24 (by omega)
  have hretR : rsp - BitVec.ofNat 64 (8 - 8) = rsp := BitVec.sub_zero rsp
  have tr26 : Trace ⟨ctx, rsp, 24, 26, _⟩ :=
    ready.trace.aluRI_rsp (nextR := rsp - 24)
      ⟨ready.addRspAt, ready.rspHeld, congrArg some (bv_sub_add rsp 72 48 (by omega) (by omega)), by
        dsimp only
        rw [h24]
        exact ⟨by omega, by omega⟩⟩
  have tr27 : Trace ⟨ctx, rsp, 25, 27, _⟩ :=
    tr26.pop (d := .r12) (k := 24)
      ⟨ready.popR12At, by simp [setReg], hmin, ⟨by decide, by decide⟩,
        loadAt_eq_of rfl rfl ready.loadR12, by decide⟩
  have tr28 : Trace ⟨ctx, rsp, 26, 28, _⟩ :=
    tr27.pop (d := .rbx) (k := 16)
      ⟨ready.popRbxAt, by simp [setRegOpt, setReg], hmin, ⟨by decide, by decide⟩,
        loadAt_eq_of rfl rfl ready.loadRbx, by decide⟩
  have tr29 : Trace ⟨ctx, rsp, 27, 29, _⟩ :=
    tr28.pop (d := .rbp) (k := 8)
      ⟨ready.popRbpAt, by simp [setRegOpt, setReg], hmin, ⟨by decide, by decide⟩,
        loadAt_eq_of rfl rfl ready.loadRbp, by decide⟩
  obtain ⟨hrun, hsp⟩ :=
    tr29.ret (r := rsp)
      ⟨ready.retAt, by simp [setRegOpt, setReg, hretR], loadAt_eq_of rfl rfl ready.loadRet, by
        dsimp only
        rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hmax]
        exact ⟨by omega, by omega⟩⟩
  exact
    ⟨_, hrun, rfl, rfl, rfl, rfl, rfl, by simp [setRegOpt, setReg], by simp [setRegOpt, setReg], by
      simp [setRegOpt, setReg], by simp [setRegOpt, setReg], fun r h1 h2 h3 h4 => by
      simp [setRegOpt, setReg, h1, h2, h3, h4], hsp⟩

/-- Outcome of loading the byte count into `rax`, scrubbing the 32-byte Win64 shadow space, and
popping the saved registers and return address. This is proof-only evidence. -/
private structure TransferEpilogueStep (s : TransferSetup) (m16 s18 final : MachState)
    (ev : Event) : Prop where
  /-- 30 Windows steps reach `final` -/
  run : s.data.ctx.run 30 s.data.ctx.base = some final
  /-- every intermediate state keeps `rsp` inside `SpWin s.data.rsp` -/
  spIn : ∀ k mid, k ≤ 30 → s.data.ctx.run k s.data.ctx.base = some mid → SpWin s.data.rsp mid
  /-- memory outside `[rsp - 128, rsp - 40)` agrees with `s18` -/
  kept : Kept s18 final (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 40)
  /-- world state matches `s18` -/
  world : final.world = s18.world
  /-- exit status matches `s18` -/
  exitStatus : final.exitStatus = s18.exitStatus
  /-- `rip` jumps to `s.data.retAddr` -/
  rip : final.rip = s.data.retAddr
  /-- `rsp` advances to `s.data.rsp + 8` -/
  rspEq : final.regs .rsp = some (s.data.rsp + 8)
  /-- `rax` holds the low 32 bits of `ev.answer.result` -/
  raxEq : final.regs .rax = some (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32))
  /-- callee-saved registers and `rbp` regain their entry values -/
  calleeKept : ∀ reg ∈ Reg.rbp :: calleeSaved, final.regs reg = s.data.call.state.regs reg
  /-- bytes in the scrubbed shadow space `[rsp - 72, rsp - 40)` are defined -/
  undefRange : ∀ x, s.data.rsp.toNat - 72 ≤ x ∧ x < s.data.rsp.toNat - 40 → final.undef x = false
  /-- bytes defined in `s18` stay defined in `final` -/
  undefPres : ∀ x, s18.undef x = false → final.undef x = false

/-- Bundled epilogue preservation evidence for proving callee-saved register restoration. This is
proof-only evidence. -/
private structure EpilogueCalleeEvidence (s : TransferSetup) (m16 s18 m25 final : MachState)
    (out : CallOutcome 64) (ev : Event) : Prop where
  /-- argument setup output -/
  argsReady : TransferArgsReady s m16
  /-- kernel32 I/O call output -/
  ioDone : TransferIoDone s m16 s18 out ev
  /-- shadow-space scrubbing output -/
  scrubbed :
    ZeroSlotsOut s.data.ctx s.data.rsp 19 21 72 4
      (nx s.data.ctx 18
        ((nx s.data.ctx 17 (s18.setReg .rax (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32)))).setReg
          .rcx 0#64))
      m25
  /-- pop-and-return output -/
  popRet :
    PopSavedRetOut s.data.ctx s.data.rsp s.data.r120 s.data.rbx0 s.data.rbp0 s.data.retAddr m25
      final

/-- Callee-saved registers and `rbp` regain their entry values after the epilogue pops. -/
private theorem transfer_epilogue_callee {s : TransferSetup} {m16 s18 m25 final : MachState}
    {out : CallOutcome 64} {ev : Event} (e : EpilogueCalleeEvidence s m16 s18 m25 final out ev) :
    ∀ reg ∈ Reg.rbp :: calleeSaved, final.regs reg = s.data.call.state.regs reg := by
  intro reg hreg
  rcases
    (by
      revert reg hreg
      decide : reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ (reg = .r13 ∨ reg = .r14 ∨ reg = .r15)) with
    rfl | rfl | rfl | (rfl | rfl | rfl)
  · rw [e.popRet.rbpEq, s.ready.rbpEq]
  · rw [e.popRet.rbxEq, s.ready.rbxEq]
  · rw [e.popRet.r12Eq, s.ready.r12Eq]
  all_goals
    rw [e.popRet.otherRegs _ (by decide) (by decide) (by decide) (by decide),
      e.scrubbed.otherRegs _ (by decide)]
    simp only [setReg]
    rw [e.ioDone.otherRegs _ (by decide) (by decide) (by decide)]
    exact
      e.argsReady.otherRegs _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)

/-- Instructions 17 through 22 load the byte count into `rax`, zero `rcx`, and scrub the 32-byte
Win64 shadow space. -/
private theorem transfer_epilogue_scrub (s : TransferSetup) {m16 s18 : MachState}
    {out : CallOutcome 64} {ev : Event} (ha : TransferArgsReady s m16)
    (hd : TransferIoDone s m16 s18 out ev) :
    ∃ m25,
      ZeroSlotsOut s.data.ctx s.data.rsp 19 21 72 4
        (nx s.data.ctx 18
          ((nx s.data.ctx 17 (s18.setReg .rax (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32)))).setReg
            .rcx 0#64))
        m25 := by
  have hmin := s.ready.minAddr
  have tr20 :
    Trace
      ⟨s.data.ctx, s.data.rsp, 18, 20,
        nx s.data.ctx 17 (s18.setReg .rax (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32)))⟩ :=
    hd.trace.load32_rsp_sub (d := .rax) (k := 72) (disp := 40)
      ⟨s.instrAt 17 rfl,
        ⟨hd.rspEq, by
          dsimp only
          omega, by decide⟩,
        hd.loadCount, by decide⟩
  have tr21 :
    Trace
      ⟨s.data.ctx, s.data.rsp, 19, 21,
        nx s.data.ctx 18
          ((nx s.data.ctx 17 (s18.setReg .rax (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32)))).setReg
            .rcx 0#64)⟩ :=
    tr20.reg (d := .rcx) ⟨s.instrAt 18 rfl, rfl, rfl, by decide⟩
  exact
    Trace.zeroSlots_rsp_sub (k := 72) (n := 4)
      { trace := tr21
        kBounds := ⟨by omega, by omega⟩
        slotRange := fun _ _ => ⟨by omega, by omega⟩
        nLe := Nat.le_refl _
        instrsAt := fun i hi => by
          have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> exact s.instrAt _ rfl
        rspHeld := by
          simp [setReg]
          exact hd.rspEq
        rcxZero := by simp [setReg]
        writable := fun i hi => by
          dsimp only [nx, setReg]
          rw [(access_of_regions (hd.memRegions.trans ha.kept.regions) _ _).2]
          exact writable_sub s.ready.stackWritable (by omega) (by omega) }

/-- The epilogue instructions load the byte count, scrub the 32-byte shadow space, restore saved
registers, and return. -/
private theorem transfer_epilogue_step (s : TransferSetup) {m16 s18 : MachState}
    {out : CallOutcome 64} {ev : Event} (ha : TransferArgsReady s m16)
    (hd : TransferIoDone s m16 s18 out ev) : ∃ final, TransferEpilogueStep s m16 s18 final ev := by
  have hmin := s.ready.minAddr
  obtain ⟨m25, z25⟩ := transfer_epilogue_scrub s ha hd
  have hk25 : Kept s18 m25 (s.data.rsp.toNat - 128) (s.data.rsp.toNat - 40) :=
    ⟨z25.kept.regions, z25.kept.bytes, z25.kept.undef⟩
  obtain ⟨final, pf⟩ :=
    Trace.pop_saved_ret
      { trace := z25.trace
        addRspAt := s.instrAt 23 rfl, popR12At := s.instrAt 24 rfl, popRbxAt := s.instrAt 25 rfl
        popRbpAt := s.instrAt 26 rfl, retAt := s.instrAt 27 rfl
        rspHeld := z25.rspEq, minAddr := hmin, maxAddr := s.ready.maxAddr
        loadR12 :=
          (hk25.loadAt_apart (Or.inr (by omega))).trans
            (hd.loadSaved (a := s.data.rsp.toNat - 24) (by omega) (by omega) ha.savedR12)
        loadRbx :=
          (hk25.loadAt_apart (Or.inr (by omega))).trans
            (hd.loadSaved (a := s.data.rsp.toNat - 16) (by omega) (by omega) ha.savedRbx)
        loadRbp :=
          (hk25.loadAt_apart (Or.inr (by omega))).trans
            (hd.loadSaved (a := s.data.rsp.toNat - 8) (by omega) (by omega) ha.savedRbp)
        loadRet := (hk25.loadAt_apart (Or.inr (by omega))).trans (hd.loadRet s.ready.retLoaded) }
  exact
    ⟨final, pf.run, pf.spIn,
      ⟨by
        rw [pf.mem]
        exact hk25.regions, fun a ha' => by simpa [pf.mem] using hk25.bytes a ha', fun a ha' => by
        simpa [pf.undef] using hk25.undef a ha'⟩,
      pf.world.trans z25.world, pf.exitStatus.trans z25.exitStatus, pf.rip, pf.rspEq, by
      rw [pf.otherRegs .rax (by decide) (by decide) (by decide) (by decide),
        z25.otherRegs .rax (by decide)]
      simp [setReg], transfer_epilogue_callee ⟨ha, hd, z25, pf⟩, fun x hx => by
      rw [pf.undef]
      exact z25.undefRange x (by omega), fun x hx => by
      rw [pf.undef]
      exact z25.undefPres x hx⟩

/-- The epilogue of `transferInstrs` concludes `RuntimeCall.Realised`. -/
private theorem transfer_epilogue (s : TransferSetup) {m16 s18 : MachState} {out : CallOutcome 64}
    {ev : Event} (ha : TransferArgsReady s m16) (hd : TransferIoDone s m16 s18 out ev) :
    ∃ res : RuntimeCall.RealisedOut,
      windowsRun (withC s.data.call.env s.data.cEntries) s.data.call.loaded res.steps
            s.data.call.state =
          some res.final ∧
        RuntimeCall.Realised
          ⟨s.data.call.number, withC s.data.call.env s.data.cEntries, s.data.call.loaded,
            s.data.call.placement, s.data.call.state⟩
          res.steps res.final res.outcome res.event := by
  have hmin := s.ready.minAddr
  have hne60 := s.ne60
  obtain ⟨final, ep⟩ := transfer_epilogue_step s ha hd
  have hrunT :
    windowsRun (withC s.data.call.env s.data.cEntries) s.data.call.loaded 30 s.data.call.state =
      some final := by
    have h := ep.run
    change windowsRun s.data.ctx.env s.data.ctx.loaded 30 s.data.ctx.base = some final at h
    rw [s.ready.envEq, s.ready.loadedEq, s.ready.baseEq] at h
    exact h
  have hspT' :
    ∀ k mid,
      k ≤ 30 →
        windowsRun (withC s.data.call.env s.data.cEntries) s.data.call.loaded k s.data.call.state =
          some mid →
        SpWin s.data.rsp mid :=
    fun k mid hk hr' =>
    ep.spIn k mid hk (by rwa [← s.ready.envEq, ← s.ready.loadedEq, ← s.ready.baseEq] at hr')
  have hrG : ((s.data.call.state.regs .rsp).getD 0).toNat = s.data.rsp.toNat := by
    simp [s.ready.rspEq]
  have hfk25 := ep.kept.widenHi (by omega : s.data.rsp.toNat - 40 ≤ s.data.rsp.toNat)
  have hperf' :
    SyscallSpec.linux.perform (withC s.data.call.env s.data.cEntries).oracle s.data.call.state.world
        s.data.call.state.mem
        (BitVec.ofNat 64 s.data.call.number ::
          if s.data.call.number = 60 then [(s.data.call.state.regs .rdi).getD 0]
          else
            [(s.data.call.state.regs .rdi).getD 0, (s.data.call.state.regs .rsi).getD 0,
              (s.data.call.state.regs .rdx).getD 0]) =
      some out := by
    rw [← s.ready.envEq]
    simpa [hne60, s.ready.bufEq, s.ready.lenEq] using hd.perf
  refine
    ⟨⟨30, final, out, ev⟩, hrunT, Nat.le_refl _, fun k m hk hr' => by
      rw [hrG]
      exact hspT' k m hk hr', hperf', hd.worldOut, ep.world.trans hd.worldEv, hd.evName,
      ep.kept.regions.trans (hd.memRegions.trans ha.kept.regions), fun a ha' => by
      rw [hrG] at ha'
      exact (hfk25.bytes a ha').trans (hd.keptAll a ha').1, fun a ha' => by
      rw [hrG] at ha'
      exact
        (hfk25.undef a ha').trans
          ((hd.keptAll a ha').2.trans (by simp [tTgt, s.ready.bufEq, s.ready.lenEq])),
      fun _ hdef a => by
      by_cases hrng : s.data.rsp.toNat - 72 ≤ a ∧ a < s.data.rsp.toNat - 40
      · exact ep.undefRange a hrng
      · exact ep.undefPres a (hd.undefOutside a (by omega) hdef), ?_⟩
  simp only [hne60, ↓reduceIte]
  exact
    ⟨ep.exitStatus.trans hd.exitNone, by
      rw [hrG, ep.rip]
      exact s.ready.retLoaded, by simp [s.ready.rspEq, ep.rspEq], fun hsmall => by
      rw [ep.raxEq]
      simp [Nat.mod_eq_of_lt hsmall], ep.calleeKept⟩

/-- A runtime code witness for `read` or `write` has instructions equal to `transferInstrs tf`. -/
private theorem transfer_code_instrs {call : RuntimeCall} {cw : RuntimeCall.CodeWitness}
    {tf : String} (code : call.CodeReady cw)
    (htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")) :
    cw.instrs = transferInstrs tf := by
  rcases runtimeFns_spec code.service code.runtimeFn with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h60, _⟩ <;>
    rcases htf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    first
    | exact h
    | omega

/-- A runtime entry satisfying `RuntimeRealiseReq` for `ReadFile` or `WriteFile` yields
`TransferSetup`. -/
private theorem transfer_setup_of {call : RuntimeCall} {cEntries : List CEntry} {tf : String}
    (req : RuntimeRealiseReq call cEntries)
    (htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")) :
    Nonempty { s : TransferSetup // s.data.call = call ∧ s.data.cEntries = cEntries } := by
  have hne60 : call.number ≠ 60 := by rcases htf with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
  obtain ⟨cw, code⟩ := req.entered.code
  have hinstrs := transfer_code_instrs code htf
  obtain ⟨rsp, ra, stk⟩ := req.entered.stack
  obtain ⟨tw, targs⟩ := req.entered.args.transfer hne60
  have hap :
    tw.length.toNat = 0 ∨
      tw.buf.toNat + tw.length.toNat ≤ rsp.toNat - 128 ∨ rsp.toNat + 8 ≤ tw.buf.toNat :=
    if hz : tw.length.toNat = 0 then Or.inl hz
    else Or.inr (targs.disjoint rsp stk.rspEq (Nat.pos_of_ne_zero hz))
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (req.entered.saved .rbp (by simp))
  obtain ⟨rbx0, hrbx0⟩ :=
    Option.isSome_iff_exists.mp (req.entered.saved .rbx (by simp [calleeSaved]))
  obtain ⟨r120, hr120⟩ :=
    Option.isSome_iff_exists.mp (req.entered.saved .r12 (by simp [calleeSaved]))
  have hlen3 := req.entered.handles.lengthEq
  have hfdLt := targs.fdLt
  let ctx : RunCtx :=
    ⟨withC call.env cEntries, call.loaded, call.placement, call.state, cw.instrs, cw.asm, cw.bytes,
      code.assembled, cw.asm.layout_of_holds cw.instrs (assemble_holds _ cw.asm code.assembled),
      (patchedBytes_eq call.placement code.assembled).trans code.patched, code.noWrap,
      code.noImport, req.noC, req.entered.machine.syscalls⟩
  let h := BitVec.ofNat 64 call.loaded.stdHandles[tw.fd.toNat]
  have hhN : h.toNat = call.loaded.stdHandles[tw.fd.toNat] := by
    have hlt := req.entered.handles.lt64 _ (List.getElem_mem (n := tw.fd.toNat) (by omega))
    simp [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine
    ⟨⟨{   data :=
            { call, cEntries, fnName := tf, ctx, rsp, fd := tw.fd, buf := tw.buf, len := tw.length,
              rbp0, rbx0, r120, retAddr := ra, handleWord := h }
          ready :=
            { fnMatches := htf, instrsEq := hinstrs, envEq := rfl, loadedEq := rfl, baseEq := rfl
              trace0 :=
                Trace.mk0 (ctx := ctx)
                  ⟨req.entered.machine.running, code.bytesAt, code.executable, code.readOnly,
                    code.rip, stk.rspEq⟩
              rspEq := stk.rspEq, rspAligned := stk.aligned, minAddr := stk.minAddr
              maxAddr := stk.maxAddr, stackWritable := stk.writable, retLoaded := stk.retLoaded
              fdEq := targs.fdEq, fdLt := hfdLt, bufEq := targs.bufEq, lenEq := targs.lenEq
              lenLt := targs.lenLt, readWritable := targs.readWritable
              writeReadable := targs.writeReadable, bufApart := hap, rbpEq := hrbp0, rbxEq := hrbx0
              r12Eq := hr120
              handleAt := by
                rw [hhN]
                exact
                  List.getElem?_eq_getElem
                    (by
                      dsimp
                      omega)
              handleIdx := by
                rw [hhN]
                exact
                  list_idxOf?_getElem call.loaded.stdHandles tw.fd.toNat req.entered.handles.nodup
                    (by omega)
              thunks := req.entered.thunks } },
        rfl, rfl⟩⟩

/-- `__mp_read` and `__mp_write` satisfy `RuntimeCall.Realised`. -/
private theorem transfer_realises {call : RuntimeCall} {cEntries : List CEntry} {tf : String}
    (req : RuntimeRealiseReq call cEntries)
    (htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")) :
    ∃ res : RuntimeCall.RealisedOut,
      windowsRun (withC call.env cEntries) call.loaded res.steps call.state = some res.final ∧
        RuntimeCall.Realised
          ⟨call.number, withC call.env cEntries, call.loaded, call.placement, call.state⟩ res.steps
          res.final res.outcome res.event := by
  obtain ⟨⟨setup, hcall, hcEntries⟩⟩ := transfer_setup_of req htf
  have hrun := transfer_prologue setup
  obtain ⟨_, hp9⟩ := hrun
  obtain ⟨_, ha16⟩ := transfer_getStdHandle setup hp9
  obtain ⟨res, hd18⟩ := transfer_ioCall setup ha16
  simpa [hcall, hcEntries] using transfer_epilogue setup ha16 hd18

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
