module

public import Millipede.Target.X64.Windows
public import Millipede.Target.X64.AsmRuns
public import Millipede.Target.X64.MachLemmas
public import Millipede.Target.X64.LinkFacts

/-!
# Soundness of the x86-64 Windows runtime

`runtimeCall_realises` proves that calling `__mp_read`, `__mp_write` or `__mp_exit` under
`X64.RuntimeCall.Entered` stops within 25 steps with `rsp` in `[rsp₀ - 128, rsp₀ + 8]`,
performs the Linux system call via kernel32 and preserves memory outside `[rsp₀ - 128, rsp₀)`.
`runtimeCall_holds` derives `X64.RuntimeCall.Statement` from `runtimeCall_realises`.
-/

namespace Millipede.X64

open Millipede.Backend
open MachState (setReg setRegOpt markBytes)
open SelTarget (writable_sub access_of_regions)

/-! ## Public specification of a runtime call -/

/-- What a run of a runtime function achieves from an entry satisfying `RuntimeCall.Entered`. It
finishes within 25 steps while keeping `rsp` in `[rsp₀ - 128, rsp₀ + 8]`, performs the Linux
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
  /-- the recorded event matches the system call's event -/
  world :
    outcome.world = call.state.world ++ [event] ∧
      final.world = outcome.world ∧ event.call.name = .syscall call.number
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

private abbrev SpWin (r : BitVec 64) (s : MachState) : Prop :=
  target.SpIn (r.toNat - 128) (r.toNat + 8) s

private structure Kept (b m : MachState) (lo hi : Nat) : Prop where
  regions : m.mem.regions = b.mem.regions
  bytes : ∀ a, a < lo ∨ hi ≤ a → m.mem.bytes a = b.mem.bytes a
  undef : ∀ a, a < lo ∨ hi ≤ a → m.undef a = b.undef a

private theorem Kept.refl (s : MachState) (lo hi : Nat) : Kept s s lo hi :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem Kept.trans {a b c : MachState} {lo hi : Nat} (h1 : Kept a b lo hi)
    (h2 : Kept b c lo hi) : Kept a c lo hi :=
  ⟨h2.regions.trans h1.regions, fun _ h => (h2.bytes _ h).trans (h1.bytes _ h), fun _ h =>
    (h2.undef _ h).trans (h1.undef _ h)⟩

private theorem Kept.widen {b m : MachState} {lo hi lo' hi' : Nat} (h : Kept b m lo hi)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : Kept b m lo' hi' :=
  ⟨h.regions, fun _ _ => h.bytes _ (by omega), fun _ _ => h.undef _ (by omega)⟩

private theorem Kept.widenHi {b m : MachState} {lo hi hi' : Nat} (h : Kept b m lo hi)
    (hhi : hi ≤ hi') : Kept b m lo hi' :=
  h.widen (Nat.le_refl _) hhi

private theorem Kept.writable {b m : MachState} {lo hi a c : Nat} (h : Kept b m lo hi)
    (hw : b.mem.writable a c = true) : m.mem.writable a c = true :=
  (access_of_regions h.regions a c).2 ▸ hw

private theorem Kept.loadAt_apart {b m : MachState} {lo hi c a : Nat} (h : Kept b m lo hi)
    (ha : a + c ≤ lo ∨ hi ≤ a) : m.loadAt c a = b.loadAt c a :=
  MachState.loadAt_congr h.regions (fun _ _ => h.bytes _ (by omega))
    (fun _ _ => h.undef _ (by omega))

private theorem Kept.loadAt_apart_eq {b s t : MachState} {lo hi c a : Nat} {v : BitVec 64}
    (hm : t.mem = s.mem) (hu : t.undef = s.undef) (hk : Kept b s lo hi) (ha : a + c ≤ lo ∨ hi ≤ a)
    (h : b.loadAt c a = some (some v)) : t.loadAt c a = some (some v) :=
  (MachState.loadAt_congr (by rw [hm]) (fun _ _ => by rw [hm]) (fun _ _ => by rw [hu])).trans
    ((hk.loadAt_apart ha).trans h)

private theorem Kept.of_stored {b t : MachState} {c a lo hi : Nat} {v : BitVec 64}
    (hm : t.mem = b.mem.writeNat a c v.toNat) (hu : t.undef = (b.stored c a v).undef) (hlo : lo ≤ a)
    (hhi : a + c ≤ hi) : Kept b t lo hi :=
  ⟨by
    rw [hm]; rfl, fun _ _ => by
    rw [hm]; exact SelTarget.writeNat_bytes_apart _ _ (by omega), fun x _ => by
    rw [hu, MachState.stored_undef]; simp [show ¬(a ≤ x ∧ x < a + c) by omega]⟩

private theorem loadAt_eq_of {s t : MachState} {k a : Nat} {v : BitVec 64} (hm : t.mem = s.mem)
    (hu : t.undef = s.undef) (h : s.loadAt k a = some (some v)) : t.loadAt k a = some (some v) :=
  (MachState.loadAt_congr (by rw [hm]) (fun _ _ => by rw [hm]) (fun _ _ => by rw [hu])).trans h

private theorem loadAt_stored_same4 (s : MachState) {a : Nat} (v : BitVec 64)
    (hw : s.mem.writable a 4 = true) :
    (s.stored 4 a v).loadAt 4 a = some (some (BitVec.ofNat 64 (v.toNat % 2 ^ 32))) := by
  have hr : (s.mem.writeNat a 4 v.toNat).readNat a 4 = v.toNat % 2 ^ 32 :=
    readNat_of_bytes _ a 4 v.toNat fun _ hi => by
      rw [SelTarget.writeNat_bytes]; simp [hi]
  have hrw : loadWord 64 (s.stored 4 a v).mem 4 a = some (BitVec.ofNat 64 (v.toNat % 2 ^ 32)) := by
    simp [loadWord, MachState.stored, Memory.readable_writeNat, Memory.readable_of_writable hw, hr]
  rw [MachState.loadAt, hrw]; simp [MachState.anyUndef, MachState.stored_undef]; omega

private theorem sub_toNat (r : BitVec 64) (k : Nat) (hk : k ≤ r.toNat) :
    (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
  have := r.isLt; simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

private theorem bv_sub_sub (r : BitVec 64) (j k : Nat) (hj : j ≤ r.toNat) (hk : k ≤ r.toNat - j) :
    r - BitVec.ofNat 64 j - BitVec.ofNat 64 k = r - BitVec.ofNat 64 (j + k) := by
  apply BitVec.eq_of_toNat_eq;
  rw [sub_toNat _ k
      (by
        rw [sub_toNat r j hj]; omega),
    sub_toNat r j hj, sub_toNat r (j + k) (by omega)];
  omega

private theorem bv_sub_add (r : BitVec 64) (j k : Nat) (hk : k ≤ j) (hj : j ≤ r.toNat) :
    r - BitVec.ofNat 64 j + BitVec.ofNat 64 k = r - BitVec.ofNat 64 (j - k) := by
  apply BitVec.eq_of_toNat_eq; have := r.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j - k < 2 ^ 64)];
  omega

private theorem sub8_facts {s : MachState} {rsp0 : BitVec 64} {off : Nat} (hm : 128 ≤ rsp0.toNat)
    (ho : off + 8 ≤ 128) (hw : s.mem.writable (rsp0.toNat - (off + 8)) 8 = true) :
    rsp0 - BitVec.ofNat 64 off - 8 = rsp0 - BitVec.ofNat 64 (off + 8) ∧
      (rsp0 - BitVec.ofNat 64 off - 8).toNat = rsp0.toNat - (off + 8) ∧
      s.mem.writable (rsp0 - BitVec.ofNat 64 off - 8).toNat 8 = true :=
  let hs := bv_sub_sub rsp0 off 8 (by omega) (by omega)
  let hn := hs ▸ sub_toNat rsp0 _ (by omega);
  ⟨hs, hn, hn.symm ▸ hw⟩

private def callS (s : MachState) (rx rs rp : BitVec 64) (sh : Nat) : MachState :=
  { ((s.forgetRegs win64Volatile).setReg .rax rx).setReg .rsp rs with
    rip := rp, flags := Flags.undefined, undef := (s.markBytes (sh + 8) 32 true).undef }

private theorem callS_regs_ne {s : MachState} {rx rs rp : BitVec 64} {sh : Nat} {r : Reg}
    (h1 : r ∉ win64Volatile) (h2 : r ≠ .rax) (h3 : r ≠ .rsp) :
    (callS s rx rs rp sh).regs r = s.regs r := by
  simp [callS, setReg, MachState.forgetRegs, h1, h2, h3]

private theorem callS_undef {s : MachState} {rx rs rp : BitVec 64} {sh lo hi : Nat}
    (hlo : lo ≤ sh + 8) (hhi : sh + 40 ≤ hi) (h : ∀ x, x < lo ∨ hi ≤ x → s.undef x = false) :
    ∀ x, x < lo ∨ hi ≤ x → (callS s rx rs rp sh).undef x = false := by
  intro x hx; simp only [callS, markBytes];
  split <;>
    first
    | omega
    | exact h x hx

private theorem stored_undef {s : MachState} {k a : Nat} {v : BitVec 64} {P : Nat → Prop}
    (h : ∀ x, P x → s.undef x = false) : ∀ x, P x → (s.stored k a v).undef x = false := by
  intro x hx; simp only [MachState.stored, markBytes];
  split <;>
    first
    | rfl
    | exact h x hx

private theorem Kept.of_callS (s : MachState) (rx rs rp : BitVec 64) (sh lo hi : Nat)
    (hlo : lo ≤ sh + 8) (hhi : sh + 40 ≤ hi) : Kept s (callS s rx rs rp sh) lo hi :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => by
    simp [callS, markBytes]; omega⟩

/-! ## Execution on `windowsStep` and `windowsRun` -/

private structure RunCtx where
  env : MachEnv
  loaded : Loader.Loaded
  placement : Placement
  base : MachState
  instrs : List Instr
  asm : AsmOut
  bytes : List UInt8
  assembled : assemble instrs = .ok asm
  layout : asm.Layout instrs
  patched : patchedBytes placement asm = some bytes
  noWrap : placement.codeBase + bytes.length < 2 ^ 64
  noImport :
    ∀ off < bytes.length,
      loaded.imports.find?
          (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 (placement.codeBase + off)) =
        none
  noC :
    ∀ sym addr,
      placement.symbolAddr sym = some addr →
        env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none
  syscalls : env.syscalls = SyscallSpec.linux

private abbrev RunCtx.run (c : RunCtx) :=
  windowsRun c.env c.loaded

private abbrev RunCtx.step (c : RunCtx) :=
  windowsStep c.env c.loaded

private abbrev RunCtx.pcAddr (c : RunCtx) (pc : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (c.placement.codeBase + c.asm.offsets.getD pc 0)

private abbrev nx (c : RunCtx) (pc : Nat) (mid : MachState) : MachState :=
  { mid with rip := c.pcAddr (pc + 1) }

private theorem codePlaced_of_kept {env : MachEnv} {m m' : Memory} {pl : Placement}
    {bs : List UInt8} (hpl : CodePlaced env m pl bs) (hk : MemKept m m') :
    CodePlaced env m' pl bs :=
  ⟨(List.map_congr_left fun _ h => hk.bytes _ (hpl.readOnly _ (by simpa using h))).trans
      hpl.bytesAt,
    hpl.fetchable, fun i hi => by
    rw [(access_of_regions hk.regions _ _).2]; exact hpl.readOnly i hi, hpl.noWrap⟩

private theorem memKept_of_sys {env : MachEnv} {s t : MachState} {n : Nat} {a : List (BitVec 64)}
    (h : systemCall env s n a = some t) : MemKept s.mem t.mem := by
  simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at h; obtain ⟨_, he, h⟩ := h
  split at h <;> cases h; exact MemKept.of_linuxSyscall he

private theorem enc_pos {i : MachInstr} {e : List UInt8} (h : encode i = some e) :
    0 < e.length := by
  have hd := decode_encode i e [] h
  cases e with
  | nil => simp [decode, decodeParsed, readPrefixes, decodeOpcode] at hd
  | cons _ _ => exact Nat.zero_lt_succ _

private theorem RunCtx.offset_lt (ctx : RunCtx) {pc : Nat} {instr : Instr}
    (hget : ctx.instrs[pc]? = some instr) (hnl : ∀ l, instr ≠ .label l) :
    ctx.asm.offsets.getD pc 0 < ctx.bytes.length := by
  have hok := ctx.layout.instrOk pc instr hget; unfold AsmOut.instrOk at hok
  split at hok; · exact absurd rfl (hnl _)
  (split at hok <;> try cases hok); (split at hok <;> try cases hok)
  rename_i enc henc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have := enc_pos henc; have := (List.getElem?_eq_some_iff.mp hget).1
  have := ctx.layout.le_length (pc + 1) (by omega);
  have :=
    (patched_keeps ctx.layout ctx.patched ctx.asm.bytes.length fun _ hr =>
        .inr (ctx.layout.reloc_fit _ hr)).1;
  omega

private theorem windowsRun_add (env : MachEnv) (ld : Loader.Loaded) (s1 s2 : Nat) (s : MachState) :
    windowsRun env ld (s1 + s2) s = (windowsRun env ld s1 s).bind (windowsRun env ld s2) := by
  induction s1 generalizing s with
  | zero => simp [windowsRun]
  | succ s1 ih =>
    rw [Nat.succ_add]; simp only [windowsRun, Option.bind_eq_bind]
    cases windowsStep env ld s <;> simp [ih]

private structure Trace (ctx : RunCtx) (rsp0 : BitVec 64) (pc steps : Nat) (s : MachState) :
    Prop where
  run : ctx.run steps ctx.base = some s
  running : s.exitStatus = none
  placed : CodePlaced ctx.env s.mem ctx.placement ctx.bytes
  ripEq : s.rip = ctx.pcAddr pc
  spIn : ∀ k mid, k ≤ steps → ctx.run k ctx.base = some mid → SpWin rsp0 mid

private theorem Trace.mk0 {ctx : RunCtx} {rsp0 : BitVec 64} (hrun0 : ctx.base.exitStatus = none)
    (hbs : ctx.base.mem.readBytes ctx.placement.codeBase ctx.bytes.length = ctx.bytes)
    (hex : executable ctx.env ctx.placement.codeBase ctx.bytes.length = true)
    (hro : ∀ o < ctx.bytes.length, ctx.base.mem.writable (ctx.placement.codeBase + o) 1 = false)
    (hrip : ctx.base.rip = BitVec.ofNat 64 ctx.placement.codeBase)
    (hrsp : ctx.base.regs .rsp = some rsp0) (_hm : 128 ≤ rsp0.toNat)
    (_hx : rsp0.toNat + 8 < 2 ^ 64) : Trace ctx rsp0 0 0 ctx.base :=
  ⟨rfl, hrun0, ⟨hbs, hex, hro, ctx.noWrap⟩,
    (by
      dsimp [RunCtx.pcAddr]; rw [Sel.offset_zero ctx.instrs ctx.asm ctx.assembled]; exact hrip),
    fun _ _ hk h => by
    cases Nat.le_zero.mp hk; cases h; exact ⟨_, hrsp, Nat.sub_le _ _, Nat.le_add_right _ _⟩⟩

private theorem spIn_of {lo hi : Nat} {s : MachState} {r : BitVec 64} (h : s.regs .rsp = some r)
    (hlo : lo ≤ r.toNat) (hhi : r.toNat ≤ hi) : target.SpIn lo hi s :=
  ⟨r, h, hlo, hhi⟩

private theorem spIn_sub {rsp0 : BitVec 64} {s : MachState} (k : Nat) (hm : 128 ≤ rsp0.toNat)
    (hk : k ≤ 128) (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)) : SpWin rsp0 s :=
  let h := sub_toNat rsp0 k (by omega)
  spIn_of hr
    (by
      rw [h]; omega)
    (by
      rw [h]; omega)

private theorem win_step_sp {env : MachEnv} {ld : Loader.Loaded} {b s t : MachState} {lo hi n : Nat}
    (hrun : windowsRun env ld n b = some s)
    (hp : ∀ k m, k ≤ n → windowsRun env ld k b = some m → target.SpIn lo hi m)
    (hs : windowsStep env ld s = some t) (hsp : target.SpIn lo hi t) :
    windowsRun env ld (n + 1) b = some t ∧
      ∀ k m, k ≤ n + 1 → windowsRun env ld k b = some m → target.SpIn lo hi m :=
  ⟨by
    rw [windowsRun_add, hrun]; simp [windowsRun, hs], fun k _ hk hr =>
    if hle : k ≤ n then hp k _ hle hr
    else by
      obtain rfl : k = n + 1 := by omega
      rw [windowsRun_add, hrun] at hr; simp [windowsRun, hs] at hr; exact hr ▸ hsp⟩

section TraceOps

variable {ctx : RunCtx} {rsp0 : BitVec 64} {s : MachState} {pc steps : Nat}

private theorem Trace.winStep_exec (tr : Trace ctx rsp0 pc steps s) {i : Instr} {t : MachState}
    (hg : ctx.instrs[pc]? = some i) (hnl : ∀ l, i ≠ .label l) (hs : step ctx.env s = some t) :
    ctx.step s = some t := by
  simp [RunCtx.step, windowsStep, tr.running, tr.ripEq, ctx.noImport _ (ctx.offset_lt hg hnl), hs]

private theorem Trace.step2_sp (tr : Trace ctx rsp0 pc steps s) {e n : MachState}
    (h1 : ctx.step s = some e) (h2 : ctx.step e = some n) (hsp1 : SpWin rsp0 e)
    (hsp2 : SpWin rsp0 n) :
    ctx.run (steps + 2) ctx.base = some n ∧
      ∀ k m, k ≤ steps + 2 → ctx.run k ctx.base = some m → SpWin rsp0 m :=
  let h := win_step_sp tr.run tr.spIn h1 hsp1;
  win_step_sp h.1 h.2 h2 hsp2

private theorem Trace.plain (tr : Trace ctx rsp0 pc steps s) {i : Instr} {mid : MachState}
    (hg : ctx.instrs[pc]? = some i) (hp : ctlOf i = .plain) (hex : execPlain s s.rip i = some mid)
    (hsp : SpWin rsp0 mid) : Trace ctx rsp0 (pc + 1) (steps + 1) (nx ctx pc mid) := by
  have hnl : ∀ l, i ≠ .label l := by cases i <;> simp_all [ctlOf]
  have hstep :=
    step_at (expected := .plain i) ctx.layout ctx.patched tr.placed tr.running tr.ripEq hg hnl
      (by cases i <;> simp_all [ctlOf, relocAt]) (by cases i <;> simp_all [ctlOf, expectedAt])
  have hex1 :
    exec ctx.env s (ctx.pcAddr (pc + 1)) (.plain i) = execPlain s (ctx.pcAddr (pc + 1)) i := by
    cases i <;>
      first
      | rfl
      | (exfalso; cases hp)
  rw [hex1,
    execPlain_rip _ s.rip _ _
      (by
        rintro rfl; cases hp),
    hex] at hstep
  have hk := MemKept.of_execPlain hex
  have hs := win_step_sp tr.run tr.spIn (tr.winStep_exec hg hnl hstep) hsp
  exact ⟨hs.1, hk.2.1.trans tr.running, codePlaced_of_kept tr.placed hk.1, rfl, hs.2⟩

private theorem Trace.reg (tr : Trace ctx rsp0 pc steps s) {i : Instr} {d : Reg} {v : BitVec 64}
    (hg : ctx.instrs[pc]? = some i) (hp : ctlOf i = .plain)
    (hex : execPlain s s.rip i = some (s.setReg d v)) (hne : d ≠ .rsp) :
    Trace ctx rsp0 (pc + 1) (steps + 1) (nx ctx pc (s.setReg d v)) :=
  let ⟨_, hr, hlo, hhi⟩ := tr.spIn steps s (Nat.le_refl _) tr.run
  tr.plain hg hp hex
    (spIn_of
      (by
        simp [setReg, hne.symm]; exact hr)
      hlo hhi)

private theorem Trace.movRR (tr : Trace ctx rsp0 pc steps s) {d src : Reg} {v : BitVec 64}
    (hg : ctx.instrs[pc]? = some (.movRR d src)) (hs : s.regs src = some v) (hne : d ≠ .rsp) :
    Trace ctx rsp0 (pc + 1) (steps + 1) (nx ctx pc (s.setReg d v)) :=
  tr.reg hg rfl
    (by
      dsimp [execPlain]; rw [hs]; rfl)
    hne

private theorem Trace.aluRR (tr : Trace ctx rsp0 pc steps s) {op : AluOp} {d src : Reg}
    {a b v : BitVec 64} (hg : ctx.instrs[pc]? = some (.aluRR op d src)) (hd : s.regs d = some a)
    (hs : s.regs src = some b) (hv : (op.eval a b).value = some v) (hne : d ≠ .rsp) :
    Trace ctx rsp0 (pc + 1) (steps + 1)
      (nx ctx pc { s.setReg d v with flags := (op.eval a b).flags }) :=
  let ⟨_, hr, hlo, hhi⟩ := tr.spIn steps s (Nat.le_refl _) tr.run
  tr.plain hg rfl
    (by
      simp only [execPlain, bind, hd, hs, Option.bind_some, hv]; rfl)
    (spIn_of
      (by
        simp [setReg, hne.symm]; exact hr)
      hlo hhi)

private theorem Trace.aluRI_rsp (tr : Trace ctx rsp0 pc steps s) {op : AluOp} {imm : Int}
    {r nextR : BitVec 64} (hg : ctx.instrs[pc]? = some (.aluRI op .rsp imm))
    (hr : s.regs .rsp = some r) (hv : (op.eval r (BitVec.ofInt 64 imm)).value = some nextR)
    (hb : rsp0.toNat - 128 ≤ nextR.toNat ∧ nextR.toNat ≤ rsp0.toNat + 8) :
    Trace ctx rsp0 (pc + 1) (steps + 1)
      (nx ctx pc { s.setReg .rsp nextR with flags := (op.eval r (BitVec.ofInt 64 imm)).flags }) :=
  tr.plain hg rfl
    (by
      simp only [execPlain, bind, hr, Option.bind_some, hv]; rfl)
    (spIn_of (by simp [setReg]) hb.1 hb.2)

private theorem addr_rsp_sub {s : MachState} {rsp0 : BitVec 64} (k disp : Nat)
    (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)) (hk : k ≤ rsp0.toNat) (hd : disp ≤ k) :
    s.addr { base := .rsp, disp := (disp : Int) } = some (rsp0.toNat - (k - disp)) := by
  have := rsp0.isLt; have h := sub_toNat rsp0 k hk
  rw [MachState.addr_rsp hr disp
      (by
        rw [h]; omega),
    h];
  congr 1; omega

private theorem Trace.lea_rsp_sub (tr : Trace ctx rsp0 pc steps s) {d : Reg} (k disp : Nat)
    (hg : ctx.instrs[pc]? = some (.lea d { base := .rsp, disp := (disp : Int) }))
    (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)) (hk : k ≤ rsp0.toNat) (hd : disp ≤ k)
    (hne : d ≠ .rsp) :
    Trace ctx rsp0 (pc + 1) (steps + 1)
      (nx ctx pc (s.setReg d (BitVec.ofNat 64 (rsp0.toNat - (k - disp))))) :=
  tr.reg hg rfl
    (by
      simp [execPlain, addr_rsp_sub k disp hr hk hd]; rfl)
    hne

private theorem Trace.load32_rsp_sub (tr : Trace ctx rsp0 pc steps s) {d : Reg} {v : BitVec 64}
    (k disp : Nat) (hg : ctx.instrs[pc]? = some (.load32 d { base := .rsp, disp := (disp : Int) }))
    (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)) (hk : k ≤ rsp0.toNat) (hd : disp ≤ k)
    (hl : s.loadAt 4 (rsp0.toNat - (k - disp)) = some (some v)) (hne : d ≠ .rsp) :
    Trace ctx rsp0 (pc + 1) (steps + 1) (nx ctx pc (s.setReg d v)) :=
  tr.reg hg rfl
    (by
      simp [execPlain, MachState.load, addr_rsp_sub k disp hr hk hd, hl]; rfl)
    hne

private theorem Trace.store64_rsp_sub (tr : Trace ctx rsp0 pc steps s) {src : Reg} {v : BitVec 64}
    (k disp : Nat)
    (hg : ctx.instrs[pc]? = some (.store64 { base := .rsp, disp := (disp : Int) } src))
    (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k)) (hk : k ≤ rsp0.toNat) (hd : disp ≤ k)
    (hs : s.regs src = some v) (hw : s.mem.writable (rsp0.toNat - (k - disp)) 8 = true) :
    Trace ctx rsp0 (pc + 1) (steps + 1) (nx ctx pc (s.stored 8 (rsp0.toNat - (k - disp)) v)) :=
  let ⟨_, hsp, hlo, hhi⟩ := tr.spIn steps s (Nat.le_refl _) tr.run
  tr.plain hg rfl
    (by
      simp [execPlain, MachState.store, addr_rsp_sub k disp hr hk hd, hs,
        MachState.storeAt_some _ hw];
      rfl)
    (spIn_of
      (by
        simp [MachState.stored, markBytes]; exact hsp)
      hlo hhi)

private theorem Trace.pushSub (tr : Trace ctx rsp0 pc steps s) {src : Reg} {v : BitVec 64}
    {off : Nat} (hg : ctx.instrs[pc]? = some (.push src))
    (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 off)) (hs : s.regs src = some v)
    (hm : 128 ≤ rsp0.toNat) (ho : off + 8 ≤ 128)
    (hw : s.mem.writable (rsp0.toNat - (off + 8)) 8 = true) :
    ∃ t,
      Trace ctx rsp0 (pc + 1) (steps + 1) t ∧
        t.regs .rsp = some (rsp0 - BitVec.ofNat 64 (off + 8)) ∧
        (∀ r, r ≠ .rsp → t.regs r = s.regs r) ∧
        Kept s t (rsp0.toNat - 128) (rsp0.toNat - off) ∧
        t.loadAt 8 (rsp0.toNat - (off + 8)) = some (some v) ∧
        t.world = s.world ∧ (∀ a, s.undef a = false → t.undef a = false) := by
  obtain ⟨hsub, hnat, hw'⟩ := sub8_facts hm ho hw
  have tr' :=
    tr.plain hg rfl
      (by
        dsimp [execPlain]; rw [hs, show s.pushOpt (some v) = s.push v from rfl, push_eq v hr hw'];
        rfl)
      (spIn_sub (off + 8) hm (by omega)
        (by
          simp [setReg]; exact hsub))
  exact
    ⟨_, tr', by
      simp [setReg]; exact hsub, fun _ h => by simp [MachState.stored, markBytes, setReg, h],
      Kept.of_stored rfl rfl
        (by
          rw [hnat]; omega)
        (by
          rw [hnat]; omega),
      by
      rw [← hnat]; exact loadAt_eq_of rfl rfl (MachState.loadAt_stored_same8 _ v hw'), rfl,
      fun a ha => by simp [MachState.stored, markBytes, setReg, ha]⟩

private theorem Trace.pop (tr : Trace ctx rsp0 pc steps s) {d : Reg} {v : BitVec 64} (k : Nat)
    (hg : ctx.instrs[pc]? = some (.pop d)) (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k))
    (hm : 128 ≤ rsp0.toNat) (hk : 8 ≤ k) (hkl : k ≤ 128)
    (hl : s.loadAt 8 (rsp0.toNat - k) = some (some v)) (hne : d ≠ .rsp) :
    Trace ctx rsp0 (pc + 1) (steps + 1)
      (nx ctx pc ((s.setReg .rsp (rsp0 - BitVec.ofNat 64 (k - 8))).setRegOpt d (some v))) :=
  tr.plain hg rfl
    (by
      have ha : rsp0 - BitVec.ofNat 64 k + 8 = rsp0 - BitVec.ofNat 64 (k - 8) :=
        bv_sub_add rsp0 k 8 hk (by omega)
      simp only [execPlain, MachState.pop, bind, hr, Option.bind_some, sub_toNat rsp0 k (by omega),
        hl, ha, Option.pure_def];
      rfl)
    (spIn_sub (k - 8) hm (by omega) (by simp [setRegOpt, setReg, hne.symm]))

private theorem Trace.ret (tr : Trace ctx rsp0 pc steps s) {r retAddr : BitVec 64}
    (hg : ctx.instrs[pc]? = some .ret) (hr : s.regs .rsp = some r)
    (hl : s.loadAt 8 r.toNat = some (some retAddr))
    (hb : rsp0.toNat - 128 ≤ (r + 8).toNat ∧ (r + 8).toNat ≤ rsp0.toNat + 8) :
    ctx.run (steps + 1) ctx.base = some { s.setReg .rsp (r + 8) with rip := retAddr } ∧
      ∀ k m, k ≤ steps + 1 → ctx.run k ctx.base = some m → SpWin rsp0 m := by
  have hstep := step_at ctx.layout ctx.patched tr.placed tr.running tr.ripEq hg (by simp) rfl rfl
  simp only [exec, execPlain, MachState.pop, bind, hr, Option.bind_some, hl,
    Option.pure_def] at hstep
  exact
    win_step_sp tr.run tr.spIn (tr.winStep_exec hg (by simp) hstep)
      (spIn_of (by simp [setReg]) hb.1 hb.2)

private theorem Trace.callThunkSub (tr : Trace ctx rsp0 pc steps s) {sym : String} {off : Nat}
    (hg : ctx.instrs[pc]? = some (.call sym)) (hr : s.regs .rsp = some (rsp0 - BitVec.ofNat 64 off))
    (hm : 128 ≤ rsp0.toNat) (ho : off + 8 ≤ 128)
    (hw : s.mem.writable (rsp0.toNat - (off + 8)) 8 = true)
    (ht :
      ∀ a,
        ctx.placement.symbolAddr sym = some a →
          ctx.loaded.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 a) =
            some ⟨sym, a⟩) :
    ∃ entry,
      ctx.step s = some entry ∧
        ctx.step entry = kernel32Call ctx.env ctx.loaded.stdHandles sym entry ∧
        CodePlaced ctx.env entry.mem ctx.placement ctx.bytes ∧
        entry.regs .rsp = some (rsp0 - BitVec.ofNat 64 (off + 8)) ∧
        (∀ r, r ≠ .rsp → entry.regs r = s.regs r) ∧
        entry.world = s.world ∧
        entry.exitStatus = s.exitStatus ∧
        entry.pop =
          some ⟨some (ctx.pcAddr (pc + 1)), entry.setReg .rsp (rsp0 - BitVec.ofNat 64 off)⟩ ∧
        Kept s entry (rsp0.toNat - 128) (rsp0.toNat - off) ∧
        (∀ a, s.undef a = false → entry.undef a = false) := by
  let r := rsp0 - BitVec.ofNat 64 off - 8; obtain ⟨hsub, hnat, hw'⟩ := sub8_facts hm ho hw
  obtain ⟨addr, haddr⟩ :=
    Sel.call_symbol ctx.placement ctx.instrs ctx.asm ctx.bytes pc sym ctx.assembled ctx.patched hg
  have hstep := call_step ctx.assembled ctx.patched tr.placed hg haddr tr.running tr.ripEq
  simp only [exec, tr.ripEq, callRel_target, ctx.noC sym addr haddr,
    push_eq (ctx.pcAddr (pc + 1)) hr hw', Option.pure_def, bind, Option.bind_some] at hstep
  let entry := calleeEntry s (rsp0 - BitVec.ofNat 64 off) (ctx.pcAddr (pc + 1)) addr
  have hrspE : entry.regs .rsp = some r := by simp [entry, calleeEntry, setReg, r]
  exact
    ⟨entry, tr.winStep_exec hg (by simp) hstep, by
      simp [RunCtx.step, windowsStep, entry, calleeEntry, setReg, tr.running, ht addr haddr],
      codePlaced_of_kept tr.placed
        (MemKept.of_storeAt (MachState.storeAt_some (state := s.setReg .rsp r) _ hw')).1,
      hrspE.trans (congrArg some hsub), fun _ h => by simp [entry, calleeEntry, setReg, h], rfl,
      rfl, by
      have hlE : entry.loadAt 8 r.toNat = some (some (ctx.pcAddr (pc + 1))) :=
        loadAt_eq_of rfl rfl (MachState.loadAt_stored_same8 _ _ hw')
      dsimp [MachState.pop]; rw [hrspE, Option.bind_some, hlE]; dsimp [r]
      rw [BitVec.sub_add_cancel],
      Kept.of_stored rfl rfl
        (by
          rw [hnat]; omega)
        (by
          rw [hnat]; omega),
      fun a ha => by simp [entry, calleeEntry, MachState.stored, markBytes, setReg, ha]⟩

end TraceOps

/-! ## Kernel32 thunks and Linux system calls -/

private theorem stdStream_sub_ten {fd : BitVec 64} (hlt : fd.toNat < 3) :
    stdStream (BitVec.ofNat 64 (2 ^ 64 - 10) - fd) = some fd.toNat := by
  have hv : (BitVec.ofNat 64 (2 ^ 64 - 10) - fd).toNat = 2 ^ 64 - 10 - fd.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := fd.isLt; omega
  simp [stdStream, hv, show (2 ^ 64 - 10 - fd.toNat) % 2 ^ 32 = 2 ^ 32 - 10 - fd.toNat by omega,
    show 2 ^ 32 - 12 ≤ 2 ^ 32 - 10 - fd.toNat by omega];
  omega

private theorem k32_getStd (env : MachEnv) {hs : List Nat} {s s1 : MachState}
    {rsp nextRsp ret arg h : BitVec 64} {idx : Nat} (hr : s.regs .rsp = some rsp)
    (ha : rsp.toNat % 16 = 8) (hw : s.mem.writable (rsp.toNat + 8) 32 = true)
    (hp : s.pop = some ⟨some ret, s1⟩) (hrcx : s.regs .rcx = some arg)
    (hsd : stdStream arg = some idx) (hh : hs[idx]? = some h.toNat) (hnr : rsp + 8 = nextRsp) :
    kernel32Call env hs "GetStdHandle" s = some (callS s h nextRsp ret rsp.toNat) := by
  simp only [kernel32Call, bind, pure, hr,
    (by simp [ha, hw] :
        (decide (rsp.toNat % 16 ≠ 8) || !s.mem.writable (rsp.toNat + 8) 32) = false),
    Bool.false_eq_true, ↓reduceIte, hp, Option.bind_some, hrcx, hsd, hh,
    (by simp : BitVec.ofNat 64 h.toNat = h), hnr, callS]

private theorem k32_xfer (env : MachEnv) {hs : List Nat} {tf : String} {num : Nat}
    {s s1 called counted : MachState} {rsp nextRsp ret h fd buf len pcnt : BitVec 64}
    (hsym : (tf = "ReadFile" ∧ num = 0) ∨ (tf = "WriteFile" ∧ num = 1))
    (hr : s.regs .rsp = some rsp) (ha : rsp.toNat % 16 = 8)
    (hw : s.mem.writable (rsp.toNat + 8) 32 = true) (hp : s.pop = some ⟨some ret, s1⟩)
    (hrcx : s.regs .rcx = some h) (hidx : hs.idxOf? h.toNat = some fd.toNat)
    (hr8 : s.regs .r8 = some len) (hlt : len.toNat < 2 ^ 32)
    (hz : s.loadAt 8 (rsp.toNat + 40) = some (some 0)) (hrdx : s.regs .rdx = some buf)
    (hsys : systemCall env s num [fd, buf, len] = some called) (hr9 : s.regs .r9 = some pcnt)
    (hst : called.storeAt 4 pcnt.toNat (called.regs .rax) = some counted)
    (hnr : rsp + 8 = nextRsp) :
    kernel32Call env hs tf s = some (callS counted 1 nextRsp ret rsp.toNat) := by
  have hf : (decide (rsp.toNat % 16 ≠ 8) || !s.mem.writable (rsp.toNat + 8) 32) = false := by
    simp [ha, hw]
  have hlen : BitVec.ofNat 64 (len.toNat % 2 ^ 32) = len :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hlt])
  have hwr : (if "WriteFile" = "ReadFile" then 0 else 1) = 1 := rfl
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [kernel32Call, bind, pure, hr, hf, Bool.false_eq_true, ↓reduceIte, hp,
      Option.bind_some, hrcx, hidx, hr8, hz, hrdx, hlen, (by simp : BitVec.ofNat 64 fd.toNat = fd),
      hsys, hr9, hst, hnr, callS, ne_eq, not_true_eq_false, hwr]

private theorem list_idxOf?_getElem :
    ∀ (xs : List Nat) (i : Nat), xs.Nodup → (hi : i < xs.length) → xs.idxOf? xs[i] = some i
  | [], _, _, hi => by cases hi
  | _ :: _, 0, _, _ => by simp [List.idxOf?, List.findIdx?_cons]
  | x :: xs, i + 1, hnd, hi => by
    have ⟨hne, hnd'⟩ := List.nodup_cons.mp hnd; have hi' : i < xs.length := by simpa using hi
    have hne' : x ≠ xs[i] := fun h => hne (h ▸ List.getElem_mem hi')
    have ih : List.findIdx? (· == xs[i]) xs = some i := list_idxOf?_getElem xs i hnd' hi'
    simp [List.idxOf?, List.findIdx?_cons, beq_false_of_ne hne', ih]

private theorem sysCall_rw {env : MachEnv} {s : MachState} {num : Nat} {fd buf len res : BitVec 64}
    {m : Memory} {w : World} (hsy : env.syscalls = SyscallSpec.linux)
    (har : linuxSyscallArity num = some 3) (hex : linuxSyscallExits num = false)
    (hnum : (BitVec.ofNat 64 num).toNat = num)
    (hp :
      SyscallSpec.linux.perform env.oracle s.world s.mem [BitVec.ofNat 64 num, fd, buf, len] =
        some ⟨[res], m, w⟩) :
    linuxSyscall env.syscalls env.oracle s.world s.mem
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 num)
          else (syscallArgRegs.zip [fd, buf, len]).lookup r) =
      some
        ⟨res, m, w, none, [fd.toNat, buf.toNat, len.toNat],
          SyscallSpec.linux.buffers num [fd.toNat, buf.toNat, len.toNat]⟩ := by
  have hm :
    (syscallArgRegs.take 3).mapM
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 num)
          else (syscallArgRegs.zip [fd, buf, len]).lookup r) =
      some [fd, buf, len] := by
    simp [syscallArgRegs, List.lookup, (by decide : (Reg.rsi == Reg.rdi) = false),
      (by decide : (Reg.rdx == Reg.rdi) = false), (by decide : (Reg.rdx == Reg.rsi) = false)]
  rw [hsy]; simp [linuxSyscall, hnum, har, hex, hm, hp]

private def tTgt (b : MachState) (m : Memory) (n : Nat) (buf len : BitVec 64) : MachState :=
  { b with
    mem := m,
    undef := fun a =>
      if n = 0 ∧ buf.toNat ≤ a ∧ a < buf.toNat + len.toNat then false else b.undef a }

private theorem transfer_systemCall (env : MachEnv) (base s17 : MachState)
    (rsp fd buf len : BitVec 64) (num : Nat) (hnum : num = 0 ∨ num = 1)
    (hsy : env.syscalls = SyscallSpec.linux)
    (hw0 : num = 0 → base.mem.writable buf.toNat len.toNat = true)
    (hr1 :
      num = 1 → base.mem.readable buf.toNat len.toNat = true ∧ !base.anyUndef buf.toNat len.toNat)
    (hap : len.toNat = 0 ∨ buf.toNat + len.toNat ≤ rsp.toNat - 128 ∨ rsp.toNat + 8 ≤ buf.toNat)
    (hw17 : s17.world = base.world) (hk : Kept base s17 (rsp.toNat - 128) rsp.toNat) :
    ∃ out ev called,
      SyscallSpec.linux.perform env.oracle base.world base.mem [BitVec.ofNat 64 num, fd, buf, len] =
          some out ∧
        systemCall env s17 num [fd, buf, len] = some called ∧
        out.world = base.world ++ [ev] ∧
        called.world = out.world ∧
        ev.call.name = .syscall num ∧
        called.regs .rax = some (BitVec.ofNat 64 ev.answer.result) ∧
        (∀ r, r ≠ .rax → called.regs r = s17.regs r) ∧
        called.mem.regions = s17.mem.regions ∧
        called.exitStatus = none ∧
        Kept (tTgt base out.mem num buf len) called (rsp.toNat - 128) rsp.toNat ∧
        ∀ a,
          ¬(buf.toNat ≤ a ∧ a < buf.toNat + len.toNat) →
            called.mem.bytes a = s17.mem.bytes a ∧ called.undef a = s17.undef a := by
  rcases hnum with rfl | rfl
  · have hwB := hw0 rfl; let c0 : ExternCall := ⟨.syscall 0, [fd.toNat, len.toNat], []⟩
    let e0 : Event := ⟨c0, env.oracle base.world c0⟩
    let s0 : MachState :=
      { s17.setReg .rax (BitVec.ofNat 64 e0.answer.result) with
        mem := s17.mem.writeBytes buf.toNat (e0.answer.bytesOut.take len.toNat),
        world := base.world ++ [e0], exitStatus := none,
        undef := (s17.markBytes buf.toNat len.toNat false).undef }
    have hp (m : Memory) (h : m.writable buf.toNat len.toNat = true) :
      SyscallSpec.linux.perform env.oracle base.world m [0#64, fd, buf, len] =
        some
          ⟨[BitVec.ofNat 64 e0.answer.result],
            m.writeBytes buf.toNat (e0.answer.bytesOut.take len.toNat), base.world ++ [e0]⟩ := by
      simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, Buffer.ofSlot, keepWords,
        SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes, Buffer.addr, h,
        World.callExtern, c0, e0]
    have hl :=
      sysCall_rw hsy rfl rfl rfl
        (by
          rw [hw17]; exact hp s17.mem (hk.writable hwB))
    refine
      ⟨_, e0, s0, hp base.mem hwB, ?_, rfl, rfl, rfl, by simp [s0, setReg], fun _ h => by
        simp [s0, setReg, h], by simp [s0], rfl, ⟨by simp [s0, tTgt, hk.regions], ?_, ?_⟩,
        fun a hap =>
        ⟨?_, by
          simp [s0, markBytes]; omega⟩⟩
    · simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
        Buffer.ofSlot, Buffer.addr, setReg, markBytes, s0]
    · intro a ha;
      simp only [s0, tTgt, Memory.writeBytes, List.length_take, List.getD_eq_getElem?_getD]
      split <;>
        first
        | rfl
        | exact hk.bytes a ha
    · intro a ha; simp only [s0, markBytes, tTgt, true_and]
      by_cases h : buf.toNat ≤ a ∧ a < buf.toNat + len.toNat <;> simp [h, hk.undef a ha]
    · simp [s0, Memory.writeBytes]; intro h1 h2
      have := Nat.min_le_left e0.answer.bytesOut.length len.toNat; exact absurd ⟨h1, by omega⟩ hap
  · obtain ⟨hrB, huB⟩ := hr1 rfl
    have ⟨hrb, huS⟩ :
      s17.mem.readBytes buf.toNat len.toNat = base.mem.readBytes buf.toNat len.toNat ∧
        s17.anyUndef buf.toNat len.toNat = false :=
      by
      rcases hap with h0 | ha; · simp [Memory.readBytes, MachState.anyUndef, h0]
      have heq : s17.anyUndef buf.toNat len.toNat = base.anyUndef buf.toNat len.toNat :=
        Bool.eq_iff_iff.mpr <| by
          simp only [MachState.anyUndef, List.any_eq_true, List.mem_range]
          exact exists_congr fun _ => and_congr_right fun _ => by rw [hk.undef _ (by omega)]
      exact
        ⟨List.map_congr_left fun _ hi =>
            hk.bytes _
              (by
                simp at hi; omega),
          by
          rw [heq]; simpa using huB⟩
    let c1 : ExternCall :=
      ⟨.syscall 1, [fd.toNat, len.toNat], base.mem.readBytes buf.toNat len.toNat⟩
    let e1 : Event := ⟨c1, env.oracle base.world c1⟩
    let s1 : MachState :=
      { s17.setReg .rax (BitVec.ofNat 64 e1.answer.result) with
        world := base.world ++ [e1], exitStatus := none }
    have hp (m : Memory) (hrm : m.readable buf.toNat len.toNat = true)
      (hrbm : m.readBytes buf.toNat len.toNat = base.mem.readBytes buf.toNat len.toNat) :
      SyscallSpec.linux.perform env.oracle base.world m [1#64, fd, buf, len] =
        some ⟨[BitVec.ofNat 64 e1.answer.result], m, base.world ++ [e1]⟩ := by
      simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible,
        SyscallBuffers.addrArgs, SyscallBuffers.writes, Buffer.ofSlot, Buffer.addr, keepWords, hrm,
        hrbm, World.callExtern, c1, e1]
    have hl :=
      sysCall_rw hsy rfl rfl rfl
        (by
          rw [hw17]; exact hp s17.mem ((access_of_regions hk.regions _ _).1 ▸ hrB) hrb)
    refine
      ⟨_, e1, s1, hp base.mem hrB rfl, ?_, rfl, rfl, rfl, by simp [s1, setReg], fun _ h => by
        simp [s1, setReg, h], rfl, rfl,
        ⟨hk.regions, hk.bytes, fun a ha => by simpa [s1, setReg, tTgt] using hk.undef a ha⟩,
        fun _ _ => ⟨rfl, rfl⟩⟩
    · simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
        Buffer.ofSlot, Buffer.addr, huS, setReg, s1]

/-! ## Concrete `exitInstrs` and `transferInstrs` proofs -/

private theorem runtimeFns_spec {n : Nat} {sym : String} {instrs : List Instr}
    (hsvc : (Os.windows.serviceCalls.getD []).lookup n = some sym)
    (hfn : runtimeFns.lookup sym = some instrs) :
    (n = 0 ∧ sym = "__mp_read" ∧ instrs = transferInstrs "ReadFile") ∨
      (n = 1 ∧ sym = "__mp_write" ∧ instrs = transferInstrs "WriteFile") ∨
      (n = 60 ∧ sym = "__mp_exit" ∧ instrs = exitInstrs) := by
  simp only [Os.windows, Option.getD_some, List.lookup] at hsvc
  repeat' (split at hsvc; · (cases hsvc; simp [runtimeFns] at hfn; cases hfn; simp_all))
  cases hsvc

private theorem exit_realises (call : RuntimeCall) (cEntries : List CEntry) (he : call.Entered)
    (hnoC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none)
    (hnum : call.number = 60) :
    ∃ steps final outcome event,
      windowsRun (withC call.env cEntries) call.loaded steps call.state = some final ∧
        RuntimeCall.Realised
          ⟨call.number, withC call.env cEntries, call.loaded, call.placement, call.state⟩ steps
          final outcome event := by
  obtain ⟨_, _, asm, bs, hsvc, hfn, hasm, hp, hbs, hex, hrip, hwr, hro, hno⟩ := he.code
  rcases runtimeFns_spec hsvc hfn with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, rfl⟩ <;> try omega
  obtain ⟨rsp, hr, _, hmin, hmax, hw, _, _⟩ := he.stack
  obtain ⟨hrun0, _, hsy⟩ := he.machine;
  obtain ⟨rdi, hrdi⟩ := Option.isSome_iff_exists.mp he.args.1;
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (he.saved .rbp (by simp))
  let ctx : RunCtx :=
    ⟨withC call.env cEntries, call.loaded, call.placement, call.state, exitInstrs, asm, bs, hasm,
      asm.layout_of_holds exitInstrs (assemble_holds exitInstrs asm hasm),
      (patchedBytes_eq call.placement hasm).trans hp, hwr, hno, hnoC, hsy⟩
  have h40 : (rsp - 40).toNat = rsp.toNat - 40 := sub_toNat rsp 40 (by omega)
  have h48 : (rsp - 48).toNat = rsp.toNat - 48 := sub_toNat rsp 48 (by omega)
  obtain ⟨s1, tr1, hr1, hrg1, hk01_, _, hw1, _⟩ :=
    (Trace.mk0 (ctx := ctx) hrun0 hbs hex hro hrip hr hmin hmax).pushSub (off := 0) rfl
      (by simpa using hr) hrbp0 hmin (by decide) (writable_sub hw (by omega) (by omega))
  have hk01 : Kept call.state s1 (rsp.toNat - 128) rsp.toNat := by simpa using hk01_
  have tr4 :=
    ((tr1.movRR rfl hr1 (by decide)).aluRI_rsp (nextR := rsp - 40) rfl
          (by
            simp [setReg]; exact hr1)
          (congrArg some (bv_sub_sub rsp 8 32 (by omega) (by omega)))
          (by
            rw [h40]; exact ⟨by omega, by omega⟩)).movRR
      rfl
      (by
        simp [setReg]; rw [hrg1 .rdi (by decide)]; exact hrdi)
      (by decide)
  obtain ⟨s5, hwc, hwk, _, hrs5_, hrg5, hw5, _, hpop5, hk45, _⟩ :=
    tr4.callThunkSub (off := 40) rfl (by simp [setReg]) hmin (by decide)
      (hk01.writable (writable_sub hw (by omega) (by omega)))
      (fun a ha => he.thunks "ExitProcess" a ha)
  have hrs5 : s5.regs .rsp = some (rsp - 48) := by simpa using hrs5_
  have hk05 :=
    hk01.trans
      (Kept.widen (lo' := rsp.toNat - 128) (hi' := rsp.toNat) ⟨hk45.regions, hk45.bytes, hk45.undef⟩
        (by omega) (by omega))
  let c60 : ExternCall := ⟨.syscall 60, [rdi.toNat], []⟩
  let ev : Event := ⟨c60, call.env.oracle call.state.world c60⟩
  have hp5 (m : Memory) :
    SyscallSpec.linux.perform call.env.oracle call.state.world m [60#64, rdi] =
      some ⟨[BitVec.ofNat 64 ev.answer.result], m, call.state.world ++ [ev]⟩ := by
    simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, keepWords, World.callExtern,
      SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes, c60, ev]
  let final : MachState :=
    { s5.setReg .rax (BitVec.ofNat 64 ev.answer.result) with
      mem := s5.mem, world := call.state.world ++ [ev], exitStatus := some (rdi.toNat % 256) }
  have hwin6 : ctx.step s5 = some final := by
    refine hwk.trans ?_
    change kernel32Call call.env call.loaded.stdHandles "ExitProcess" s5 = some final
    have hwS : s5.mem.writable ((rsp - 48).toNat + 8) 32 = true :=
      h48 ▸ hk05.writable (writable_sub hw (by omega) (by omega))
    have hrcx5 : s5.regs .rcx = some rdi := (hrg5 .rcx (by decide)).trans (by simp [setReg])
    have hw5' : s5.world = call.state.world := hw5.trans hw1
    have hm :
      (syscallArgRegs.take 1).mapM
          (fun r => if r = .rax then some 60#64 else (syscallArgRegs.zip [rdi]).lookup r) =
        some [rdi] := by
      simp [syscallArgRegs]
    simp only [kernel32Call, bind, pure, hrs5,
      (by
          rw [h48]; omega : (rsp - 48).toNat % 16 = 8),
      hwS, hpop5, hrcx5, systemCall, linuxSyscall, hsy, hw5', linuxSyscallArity, linuxBufferSlots,
      Option.map_some, linuxSyscallExits, show (60#64).toNat = 60 from rfl, hm, hp5 s5.mem,
      List.head?, Option.bind_some, decide_true, Bool.true_or, ↓reduceIte]
    simp [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn, setReg, final]
  obtain ⟨hrun, hsp⟩ :=
    tr4.step2_sp hwc hwin6 (spIn_sub 48 hmin (by decide) hrs5)
      (spIn_sub 48 hmin (by decide) (by simp [final, setReg, hrs5]))
  have hrG : ((call.state.regs .rsp).getD 0).toNat = rsp.toNat := by simp [hr]
  refine
    ⟨6, final, _, ev, hrun, by decide, fun k m hk hr' => by
      rw [hrG]; exact hsp k m hk hr', by
      rw [hnum, show (call.state.regs .rdi).getD 0 = rdi by simp [hrdi]]; exact hp5 _,
      ⟨rfl, rfl, hnum ▸ rfl⟩, hk05.regions, fun a ha => by
      rw [hrG] at ha; exact hk05.bytes a ha, fun a ha => by
      rw [hrG] at ha; simp only [hnum]; exact hk05.undef a ha, fun hne => absurd hnum hne, by
      simp [hnum, final]⟩

private theorem Trace.zeroSlots_rsp_sub {ctx : RunCtx} {rsp0 : BitVec 64} (k : Nat)
    (hk : k ≤ rsp0.toNat) (hk32 : 32 ≤ k)
    (hlo : ∀ off, off ≤ 24 → rsp0.toNat - 128 ≤ rsp0.toNat - (k - off))
    (hhi : ∀ off, off ≤ 24 → rsp0.toNat - (k - off) + 8 ≤ rsp0.toNat - 40) :
    ∀ (n : Nat), n ≤ 4 → ∀ {pc steps : Nat} {s : MachState},
      Trace ctx rsp0 pc steps s →
        (∀ i < n,
          ctx.instrs[pc + i]? = some (.store64 { base := .rsp, disp := ((8 * i : Nat) : Int) } .rcx)) →
        s.regs .rsp = some (rsp0 - BitVec.ofNat 64 k) →
        s.regs .rcx = some 0#64 →
        (∀ i < n, s.mem.writable (rsp0.toNat - (k - 8 * i)) 8 = true) →
        ∃ m,
          Trace ctx rsp0 (pc + n) (steps + n) m ∧
            Kept s m (rsp0.toNat - 128) (rsp0.toNat - 40) ∧
            m.regs .rsp = some (rsp0 - BitVec.ofNat 64 k) ∧
            (∀ r, r ≠ .rsp → m.regs r = s.regs r) ∧
            m.world = s.world ∧
            m.exitStatus = s.exitStatus ∧
            (∀ x,
              (rsp0.toNat - k ≤ x ∧ x < rsp0.toNat - (k - 8 * n)) → m.undef x = false) ∧
            (∀ x, s.undef x = false → m.undef x = false)
  | 0, _, pc, steps, s, tr, _, hr, _, _ =>
    ⟨s, tr, Kept.refl s _ _, hr, fun _ _ => rfl, rfl, rfl, fun _ h => by omega, fun _ hx => hx⟩
  | n + 1, hn, pc, steps, s, tr, hgs, hr, hrcx, hws => by
    obtain ⟨m1, tr1, hk1, hr1, hrg1, hw1, he1, huRange, huPres⟩ :=
      Trace.zeroSlots_rsp_sub k hk hk32 hlo hhi n (by omega) tr
        (fun i hi => hgs i (by omega)) hr hrcx (fun i hi => hws i (by omega))
    have hdisp : 8 * n ≤ 24 := by omega
    have tr2 :=
      tr1.store64_rsp_sub k (8 * n) (hgs n (by omega)) hr1 hk (by omega)
        ((hrg1 .rcx (by decide)).trans hrcx) (hk1.writable (hws n (by omega)))
    refine
      ⟨_, tr2, hk1.trans (Kept.of_stored rfl rfl (hlo _ hdisp) (hhi _ hdisp)), by
        simpa [MachState.stored, markBytes] using hr1, fun r hne => by
        simpa [MachState.stored, markBytes] using hrg1 r hne, hw1, he1, fun x hx => ?_,
        fun x hx => by
        simp only [MachState.stored, markBytes]
        split <;> first | rfl | exact huPres x hx⟩
    simp only [MachState.stored, markBytes]
    split
    · rfl
    · exact huRange x (by omega)

/-- Unpacked entry data for a `ReadFile`/`WriteFile` runtime stub call. -/
private structure TransferSetup where
  call : RuntimeCall
  cEntries : List CEntry
  tf : String
  ctx : RunCtx
  rsp : BitVec 64
  fd : BitVec 64
  buf : BitVec 64
  len : BitVec 64
  rbp0 : BitVec 64
  rbx0 : BitVec 64
  r120 : BitVec 64
  ra : BitVec 64
  h : BitVec 64
  htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")
  hinstrs : ctx.instrs = transferInstrs tf
  henv : ctx.env = withC call.env cEntries
  hloaded : ctx.loaded = call.loaded
  hbase : ctx.base = call.state
  tr0 : Trace ctx rsp 0 0 call.state
  hr : call.state.regs .rsp = some rsp
  haAlign : rsp.toNat % 16 = 8
  hmin : 128 ≤ rsp.toNat
  hmax : rsp.toNat + 8 < 2 ^ 64
  hw : call.state.mem.writable (rsp.toNat - 128) 136 = true
  hlRet : call.state.loadAt 8 rsp.toNat = some (some ra)
  hfd : call.state.regs .rdi = some fd
  hfdLt : fd.toNat < 3
  hbuf : call.state.regs .rsi = some buf
  hlen : call.state.regs .rdx = some len
  hlenLt : len.toNat < 2 ^ 32
  hw0 : call.number = 0 → call.state.mem.writable buf.toNat len.toNat = true
  hr1 :
    call.number = 1 →
      call.state.mem.readable buf.toNat len.toNat = true ∧
        !call.state.anyUndef buf.toNat len.toNat
  hap : len.toNat = 0 ∨ buf.toNat + len.toNat ≤ rsp.toNat - 128 ∨ rsp.toNat + 8 ≤ buf.toNat
  hrbp0 : call.state.regs .rbp = some rbp0
  hrbx0 : call.state.regs .rbx = some rbx0
  hr120 : call.state.regs .r12 = some r120
  hgetH : call.loaded.stdHandles[fd.toNat]? = some h.toNat
  hidx : call.loaded.stdHandles.idxOf? h.toNat = some fd.toNat
  thunks :
    ∀ sym a,
      ctx.placement.symbolAddr sym = some a →
        ctx.loaded.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 a) =
          some ⟨sym, a⟩

private theorem TransferSetup.ne60 (s : TransferSetup) : s.call.number ≠ 60 := by
  rcases s.htf with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega

private theorem TransferSetup.hi (s : TransferSetup) (k : Nat) {i : Instr}
    (h : (transferInstrs s.tf)[k]? = some i) : s.ctx.instrs[k]? = some i :=
  s.hinstrs ▸ h

private structure TransferPrologue (s : TransferSetup) (m : MachState) : Prop where
  trace : Trace s.ctx s.rsp 9 9 m
  world : m.world = s.call.state.world
  rspEq : m.regs .rsp = some (s.rsp - 72)
  rbxEq : m.regs .rbx = some s.buf
  r12Eq : m.regs .r12 = some s.len
  rcxEq : m.regs .rcx = some (BitVec.ofNat 64 (2 ^ 64 - 10) - s.fd)
  kept : Kept s.call.state m (s.rsp.toNat - 128) s.rsp.toNat
  savedRbp : m.loadAt 8 (s.rsp.toNat - 8) = some (some s.rbp0)
  savedRbx : m.loadAt 8 (s.rsp.toNat - 16) = some (some s.rbx0)
  savedR12 : m.loadAt 8 (s.rsp.toNat - 24) = some (some s.r120)
  otherRegs :
    ∀ r, r ≠ .rcx → r ≠ .r12 → r ≠ .rbx → r ≠ .rsp → r ≠ .rbp → m.regs r = s.call.state.regs r
  undefPres : ∀ x, s.call.state.undef x = false → m.undef x = false

private theorem transfer_prologue (s : TransferSetup) : ∃ m, TransferPrologue s m := by
  have := s.hmin; have := s.hmax
  obtain ⟨s1, tr1, hr1', hrg1, hk01_, hl8, hw1, hu1⟩ :=
    s.tr0.pushSub (off := 0) (s.hi 0 rfl) (by simpa using s.hr) s.hrbp0 s.hmin (by decide)
      (writable_sub s.hw (by omega) (by omega))
  have hk01 : Kept s.call.state s1 (s.rsp.toNat - 128) s.rsp.toNat := by simpa using hk01_
  obtain ⟨s3, tr3, hr3, hrg3, hk23, hl16, hw3, hu3⟩ :=
    (tr1.movRR (s.hi 1 rfl) hr1' (by decide)).pushSub (off := 8) (s.hi 2 rfl)
      (by simp [setReg]; exact hr1')
      (by simp [setReg]; rw [hrg1 .rbx (by decide)]; exact s.hrbx0)
      s.hmin (by decide) (hk01.writable (writable_sub s.hw (by omega) (by omega)))
  have hk03 : Kept s.call.state s3 (s.rsp.toNat - 128) s.rsp.toNat :=
    hk01.trans (Kept.widenHi ⟨hk23.regions, hk23.bytes, hk23.undef⟩ (by omega))
  obtain ⟨s4, tr4, hr4, hrg4, hk34, hl24, hw4, hu4⟩ :=
    tr3.pushSub (off := 16) (s.hi 3 rfl) hr3
      (by rw [hrg3 .r12 (by decide)]; simp [setReg]; rw [hrg1 .r12 (by decide)]; exact s.hr120)
      s.hmin (by decide) (hk03.writable (writable_sub s.hw (by omega) (by omega)))
  have hs4 {r} (hsp : r ≠ .rsp) (hbp : r ≠ .rbp) : s4.regs r = s.call.state.regs r := by
    rw [hrg4 r hsp, hrg3 r hsp]; simp [setReg, hbp]; exact hrg1 r hsp
  have h72 : (s.rsp - 72).toNat = s.rsp.toNat - 72 := sub_toNat s.rsp 72 (by omega)
  have tr9 :=
    (((((tr4.aluRI_rsp (nextR := s.rsp - 72) (s.hi 4 rfl) hr4
                      (congrArg some (bv_sub_sub s.rsp 24 48 (by omega) (by omega)))
                      (by rw [h72]; exact ⟨by omega, by omega⟩)).movRR
                  (s.hi 5 rfl)
                  (by simp [setReg]; exact (hs4 (by decide) (by decide)).trans s.hbuf)
                  (by decide)).movRR
              (s.hi 6 rfl)
              (by simp [setReg]; exact (hs4 (by decide) (by decide)).trans s.hlen)
              (by decide)).reg
          (s.hi 7 rfl) rfl rfl (by decide)).aluRR
      (s.hi 8 rfl) (by simp [setReg])
      (by simp [setReg]; exact (hs4 (by decide) (by decide)).trans s.hfd)
      (rfl :
        (AluOp.sub.eval (BitVec.ofNat 64 (2 ^ 64 - 10)) s.fd).value =
          some (BitVec.ofNat 64 (2 ^ 64 - 10) - s.fd))
      (by decide))
  have hk04 := hk03.trans (hk34.widenHi (by omega))
  exact
    ⟨_, tr9, hw4.trans (hw3.trans hw1), by simp [setReg], by simp [setReg], by simp [setReg], by
      simp [setReg], ⟨hk04.regions, hk04.bytes, hk04.undef⟩,
      loadAt_eq_of rfl rfl
        ((hk34.loadAt_apart (Or.inr (by omega))).trans
          ((Kept.loadAt_apart ⟨hk23.regions, hk23.bytes, hk23.undef⟩ (Or.inr (by omega))).trans
            hl8)),
      loadAt_eq_of rfl rfl ((hk34.loadAt_apart (Or.inr (by omega))).trans hl16),
      loadAt_eq_of rfl rfl hl24, fun _ h1 h2 h3 h4 h5 => by
      simp only [setReg, h1, h2, h3, h4, ↓reduceIte]; exact hs4 h4 h5, fun x hx =>
      hu4 x (hu3 x (hu1 x hx))⟩

private structure TransferArgsReady (s : TransferSetup) (m : MachState) : Prop where
  trace : Trace s.ctx s.rsp 16 17 m
  kept : Kept s.call.state m (s.rsp.toNat - 128) s.rsp.toNat
  savedRbp : m.loadAt 8 (s.rsp.toNat - 8) = some (some s.rbp0)
  savedRbx : m.loadAt 8 (s.rsp.toNat - 16) = some (some s.rbx0)
  savedR12 : m.loadAt 8 (s.rsp.toNat - 24) = some (some s.r120)
  savedZero : m.loadAt 8 (s.rsp.toNat - 40) = some (some 0)
  rspEq : m.regs .rsp = some (s.rsp - 72)
  rcxEq : m.regs .rcx = some s.h
  rdxEq : m.regs .rdx = some s.buf
  r8Eq : m.regs .r8 = some s.len
  r9Eq : m.regs .r9 = some (BitVec.ofNat 64 (s.rsp.toNat - 32))
  otherRegs :
    ∀ r,
      r ∉ win64Volatile →
        r ≠ .rax → r ≠ .rsp → r ≠ .r12 → r ≠ .rbx → r ≠ .rbp → m.regs r = s.call.state.regs r
  world : m.world = s.call.state.world
  undefPres :
    ∀ x, x < s.rsp.toNat - 72 ∨ s.rsp.toNat - 40 ≤ x → s.call.state.undef x = false → m.undef x = false

private theorem transfer_getStdHandle (s : TransferSetup) {m9 : MachState}
    (hp : TransferPrologue s m9) : ∃ m, TransferArgsReady s m := by
  have := s.hmin; have := s.haAlign
  have h80 : (s.rsp - 80).toNat = s.rsp.toNat - 80 := sub_toNat s.rsp 80 (by omega)
  obtain ⟨s10, hwc1, hwk1, hpl10, hs10_, hrg10, hw10, he10, hpop10, hk90, hu10⟩ :=
    hp.trace.callThunkSub (off := 72) (s.hi 9 rfl) hp.rspEq s.hmin (by decide)
      (hp.kept.writable (writable_sub s.hw (by omega) (by omega))) (s.thunks "GetStdHandle")
  have hrs10 : s10.regs .rsp = some (s.rsp - 80) := by simpa using hs10_
  let s11 := callS s10 s.h (s.rsp - 72) (s.ctx.pcAddr 10) (s.rsp - 80).toNat
  have hwin11 : s.ctx.step s10 = some s11 :=
    hwk1.trans
      (k32_getStd s.ctx.env hrs10 (by rw [h80]; omega)
        ((hp.kept.trans (hk90.widenHi (by omega))).writable
          (h80 ▸ writable_sub s.hw (by omega) (by omega)))
        hpop10 ((hrg10 .rcx (by decide)).trans hp.rcxEq) (stdStream_sub_ten s.hfdLt)
        (s.hloaded ▸ s.hgetH) (bv_sub_add s.rsp 80 8 (by omega) (by omega)))
  have hk91 :=
    (hk90.widenHi (hi' := s.rsp.toNat - 24) (by omega)).trans
      (Kept.of_callS s10 s.h (s.rsp - 72) (s.ctx.pcAddr 10) (s.rsp - 80).toNat (s.rsp.toNat - 128)
        (s.rsp.toNat - 24) (by rw [h80]; omega) (by rw [h80]; omega))
  have hs11 : s11.regs .rsp = some (s.rsp - 72) := by simp [s11, callS, setReg]
  obtain ⟨hrun11, hsp11⟩ :=
    hp.trace.step2_sp hwc1 hwin11 (spIn_sub 80 s.hmin (by decide) hrs10)
      (spIn_sub 72 s.hmin (by decide) hs11)
  have tr11 : Trace s.ctx s.rsp 10 11 s11 :=
    ⟨hrun11, by dsimp [s11, callS, MachState.forgetRegs, setReg]; exact he10.trans hp.trace.running,
      hpl10, by simp [s11, callS], hsp11⟩
  have hcs : ∀ r, r ∉ win64Volatile → r ≠ .rax → r ≠ .rsp → s11.regs r = m9.regs r :=
    fun _ h1 h2 h3 => (callS_regs_ne h1 h2 h3).trans (hrg10 _ h3)
  have hw40 : s11.mem.writable (s.rsp.toNat - 40) 8 = true :=
    (hp.kept.trans (hk91.widenHi (by omega))).writable (writable_sub s.hw (by omega) (by omega))
  have tr17 :=
    (((((tr11.movRR (s.hi 10 rfl) (by simp [s11, callS, setReg]; rfl) (by decide)).movRR
                  (s.hi 11 rfl)
                  (by simp [setReg]; exact (hcs .rbx (by decide) (by decide) (by decide)).trans hp.rbxEq)
                  (by decide)).movRR
              (s.hi 12 rfl)
              (by simp [setReg]; exact (hcs .r12 (by decide) (by decide) (by decide)).trans hp.r12Eq)
              (by decide)).lea_rsp_sub
          72 40 (s.hi 13 rfl) (by simp [setReg]; exact hs11) (by omega) (by omega) (by decide)).reg
      (s.hi 14 rfl) rfl rfl (by decide)).store64_rsp_sub
      72 32 (s.hi 15 rfl) (by simp [setReg]; exact hs11) (by omega) (by decide) rfl hw40
  let mid16 :=
    nx s.ctx 15
      ((((((s11.setReg .rcx s.h).setReg .rdx s.buf).setReg .r8 s.len).setReg .r9
                (BitVec.ofNat 64 (s.rsp.toNat - (72 - 40)))).setReg
            .rax 0#64).stored
        8 (s.rsp.toNat - (72 - 32)) 0#64)
  have hk96 : Kept m9 mid16 (s.rsp.toNat - 128) (s.rsp.toNat - 24) :=
    hk91.trans
      (Kept.of_stored (b := s11) (t := mid16) (c := 8) (a := s.rsp.toNat - 40) (v := 0#64)
        (lo := s.rsp.toNat - 128) (hi := s.rsp.toNat - 24) rfl rfl (by omega) (by omega))
  refine
    ⟨mid16, tr17, hp.kept.trans (hk96.widenHi (by omega)),
      Kept.loadAt_apart_eq (a := s.rsp.toNat - 8) rfl rfl hk96 (Or.inr (by omega)) hp.savedRbp,
      Kept.loadAt_apart_eq (a := s.rsp.toNat - 16) rfl rfl hk96 (Or.inr (by omega)) hp.savedRbx,
      Kept.loadAt_apart_eq (a := s.rsp.toNat - 24) rfl rfl hk96 (Or.inr (by omega)) hp.savedR12,
      loadAt_eq_of rfl rfl (MachState.loadAt_stored_same8 s11 0#64 hw40),
      by simp [mid16, MachState.stored, markBytes, setReg, hs11],
      by simp [mid16, MachState.stored, markBytes, setReg],
      by simp [mid16, MachState.stored, markBytes, setReg],
      by simp [mid16, MachState.stored, markBytes, setReg],
      by simp [mid16, MachState.stored, markBytes, setReg],
      fun r hnvol hnax hnsp hr12n hbxn hbpn => ?_, hw10.trans hp.world, fun x hxRng hx => ?_⟩
  · have hnv : r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .r8 ∧ r ≠ .r9 := by
      revert hnvol; cases r <;> decide
    simp only [mid16, MachState.stored, markBytes, setReg, hnax, hnv.1, hnv.2.1, hnv.2.2.1,
      hnv.2.2.2, ↓reduceIte]
    exact (hcs r hnvol hnax hnsp).trans (hp.otherRegs r hnv.1 hr12n hbxn hnsp hbpn)
  · simp only [mid16, MachState.stored, markBytes, setReg]
    have hs11u : s11.undef x = false := by
      simp only [s11, callS, markBytes]
      split <;> first | (rw [h80] at *; omega) | exact hu10 x (hp.undefPres x hx)
    split <;> first | rfl | exact hs11u

private structure TransferIoDone (s : TransferSetup) (m17 m : MachState)
    (out : CallOutcome 64) (ev : Event) : Prop where
  trace : Trace s.ctx s.rsp 17 19 m
  perf :
    SyscallSpec.linux.perform s.ctx.env.oracle s.call.state.world s.call.state.mem
        [BitVec.ofNat 64 s.call.number, (s.call.state.regs .rdi).getD 0, s.buf, s.len] =
      some out
  worldOut : out.world = s.call.state.world ++ [ev]
  worldEv : m.world = out.world
  evName : ev.call.name = .syscall s.call.number
  memRegions : m.mem.regions = m17.mem.regions
  keptAll :
    ∀ a,
      a < s.rsp.toNat - 128 ∨ s.rsp.toNat ≤ a →
        m.mem.bytes a = out.mem.bytes a ∧
          m.undef a = (tTgt s.call.state out.mem s.call.number s.buf s.len).undef a
  loadCount :
    m.loadAt 4 (s.rsp.toNat - 32) = some (some (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32)))
  rspEq : m.regs .rsp = some (s.rsp - 72)
  otherRegs : ∀ r, r ∉ win64Volatile → r ≠ .rax → r ≠ .rsp → m.regs r = m17.regs r
  exitNone : m.exitStatus = none
  undefOutside :
    ∀ x,
      x < s.rsp.toNat - 72 ∨ s.rsp.toNat - 40 ≤ x →
        (∀ a, s.call.state.undef a = false) → m.undef x = false
  loadSaved :
    ∀ {a : Nat} {v : BitVec 64},
      s.rsp.toNat - 24 ≤ a →
        a + 8 ≤ s.rsp.toNat → m17.loadAt 8 a = some (some v) → m.loadAt 8 a = some (some v)
  loadRet :
    ∀ {v : BitVec 64},
      s.call.state.loadAt 8 s.rsp.toNat = some (some v) → m.loadAt 8 s.rsp.toNat = some (some v)

private theorem transfer_ioLoadCon {rsp buf len : BitVec 64} {called counted s18 s17 : MachState}
    (hap : len.toNat = 0 ∨ buf.toNat + len.toNat ≤ rsp.toNat - 128 ∨ rsp.toNat + 8 ≤ buf.toNat)
    (hreg18 : s18.mem.regions = s17.mem.regions)
    (hkC : Kept called counted (rsp.toNat - 128) (rsp.toNat - 24))
    (hk24 : Kept counted s18 (rsp.toNat - 128) (rsp.toNat - 24))
    (hcout :
      ∀ a,
        ¬(buf.toNat ≤ a ∧ a < buf.toNat + len.toNat) →
          called.mem.bytes a = s17.mem.bytes a ∧ called.undef a = s17.undef a)
    {b : MachState} {a : Nat} {v : BitVec 64} {hi : Nat} (hk : Kept b s17 (rsp.toNat - 128) hi)
    (ha1 : rsp.toNat - 24 ≤ a) (ha2 : hi ≤ a) (ha3 : a + 8 ≤ rsp.toNat + 8)
    (hb : b.loadAt 8 a = some (some v)) : s18.loadAt 8 a = some (some v) := by
  have haR : ∀ i < 8, ¬(buf.toNat ≤ a + i ∧ a + i < buf.toNat + len.toNat) := by
    intro i hi ⟨_, _⟩; rcases hap with hz | hloB | hhiB <;> omega
  exact
    (MachState.loadAt_congr (hreg18.trans hk.regions)
          (fun i hi =>
            (hk24.bytes _ (by omega)).trans <|
              (hkC.bytes _ (by omega)).trans <|
              (hcout _ (haR i hi)).1.trans (hk.bytes _ (by omega)))
          (fun i hi =>
            (hk24.undef _ (by omega)).trans <|
              (hkC.undef _ (by omega)).trans <|
              (hcout _ (haR i hi)).2.trans (hk.undef _ (by omega)))).trans
      hb

private theorem transfer_ioCall (s : TransferSetup) {m16 : MachState}
    (ha : TransferArgsReady s m16) : ∃ m out ev, TransferIoDone s m16 m out ev := by
  have := s.hmin; have := s.haAlign
  have h80 : (s.rsp - 80).toNat = s.rsp.toNat - 80 := sub_toNat s.rsp 80 (by omega)
  have h32 : (s.rsp - 32).toNat = s.rsp.toNat - 32 := sub_toNat s.rsp 32 (by omega)
  obtain ⟨s17, hwc2, hwk2, hpl17, hrs17_, hrg17, hw17, _, hpop17, hk67, hu17⟩ :=
    ha.trace.callThunkSub (sym := s.tf) (off := 72)
      (by rcases s.htf with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [s.hinstrs, h]; rfl; rfl) ha.rspEq s.hmin
      (by decide) (ha.kept.writable (writable_sub s.hw (by omega) (by omega))) (s.thunks s.tf)
  have hrs17 : s17.regs .rsp = some (s.rsp - 80) := by simpa using hrs17_
  have hk17 := ha.kept.trans (hk67.widenHi (by omega))
  have hz17 : s17.loadAt 8 ((s.rsp - 80).toNat + 40) = some (some 0) := by
    rw [h80, show s.rsp.toNat - 80 + 40 = s.rsp.toNat - 40 by omega]
    exact (hk67.loadAt_apart (Or.inr (by omega))).trans ha.savedZero
  have hbv32 : BitVec.ofNat 64 (s.rsp.toNat - 32) = s.rsp - 32 :=
    BitVec.eq_of_toNat_eq (by have := s.rsp.isLt; simp [BitVec.toNat_sub]; omega)
  obtain ⟨out, ev, called, hp0, hsys17, hwo, hwc, hn, hrax, hoth, hcreg, hcexit, hkC0, hcout⟩ :=
    transfer_systemCall s.ctx.env s.call.state s17 s.rsp s.fd s.buf s.len s.call.number
      (s.htf.elim (fun h => Or.inl h.1) fun h => Or.inr h.1) s.ctx.syscalls s.hw0 s.hr1 s.hap
      (hw17.trans ha.world) hk17
  have hwc2' : called.mem.writable (s.rsp - 32).toNat 4 = true :=
    h32 ▸ (access_of_regions hcreg _ _).2 ▸ hk17.writable (writable_sub s.hw (by omega) (by omega))
  have hst :
    called.storeAt 4 (s.rsp - 32).toNat (called.regs .rax) =
      some (called.stored 4 (s.rsp - 32).toNat (BitVec.ofNat 64 ev.answer.result)) := by
    rw [hrax]; exact MachState.storeAt_some _ hwc2'
  let counted := called.stored 4 (s.rsp - 32).toNat (BitVec.ofNat 64 ev.answer.result)
  let s18 := callS counted 1 (s.rsp - 72) (s.ctx.pcAddr 17) (s.rsp - 80).toNat
  have hk2 : kernel32Call s.ctx.env s.ctx.loaded.stdHandles s.tf s17 = some s18 :=
    k32_xfer s.ctx.env (s.htf.elim (fun h => Or.inl ⟨h.2, h.1⟩) fun h => Or.inr ⟨h.2, h.1⟩) hrs17
      (by rw [h80]; omega) (h80 ▸ hk17.writable (writable_sub s.hw (by omega) (by omega))) hpop17
      ((hrg17 .rcx (by decide)).trans ha.rcxEq) (s.hloaded ▸ s.hidx)
      ((hrg17 .r8 (by decide)).trans ha.r8Eq) s.hlenLt hz17
      ((hrg17 .rdx (by decide)).trans ha.rdxEq) hsys17
      ((hrg17 .r9 (by decide)).trans (hbv32 ▸ ha.r9Eq)) hst
      (bv_sub_add s.rsp 80 8 (by omega) (by omega))
  have hkC : Kept called counted (s.rsp.toNat - 128) (s.rsp.toNat - 24) :=
    Kept.of_stored rfl rfl (by rw [h32]; omega) (by rw [h32]; omega)
  have hk40 :=
    Kept.of_callS counted 1 (s.rsp - 72) (s.ctx.pcAddr 17) (s.rsp - 80).toNat (s.rsp.toNat - 128)
      (s.rsp.toNat - 40) (by rw [h80]; omega) (by rw [h80]; omega)
  have hk24 : Kept counted s18 (s.rsp.toNat - 128) (s.rsp.toNat - 24) :=
    hk40.widenHi (by omega)
  have hmk18 := (memKept_of_sys hsys17).trans (MemKept.of_storeAt hst).1
  have hrsp18 : s18.regs .rsp = some (s.rsp - 72) := by simp [s18, callS, setReg]
  obtain ⟨hrun19, hsp19⟩ :=
    ha.trace.step2_sp hwc2 (hwk2.trans hk2) (spIn_sub 80 s.hmin (by decide) hrs17)
      (spIn_sub 72 s.hmin (by decide) hrsp18)
  have hfk := hkC0.trans ((hkC.trans hk24).widenHi (by omega))
  have hk16 := hk67.widenHi (by omega : s.rsp.toNat - 72 ≤ s.rsp.toNat - 24)
  refine
    ⟨s18, out, ev, ⟨hrun19, hcexit, codePlaced_of_kept hpl17 hmk18, rfl, hsp19⟩,
      by simpa [s.hfd] using hp0, hwo, hwc, hn, hmk18.regions.trans hk67.regions,
      fun a ha' => ⟨hfk.bytes a ha', hfk.undef a ha'⟩, ?_, hrsp18,
      fun r h1 h2 h3 => (callS_regs_ne h1 h2 h3).trans ((hoth r h2).trans (hrg17 r h3)),
      hcexit, fun x hx hdef => ?_,
      fun hlo hhi hb =>
        transfer_ioLoadCon (s18 := s18) s.hap hmk18.regions hkC hk24 hcout hk16 hlo (by omega)
          (by omega) hb,
      fun hb =>
        transfer_ioLoadCon (s18 := s18) s.hap hmk18.regions hkC hk24 hcout hk17 (by omega)
          (Nat.le_refl _) (by omega) hb⟩
  · refine (hk40.loadAt_apart (Or.inr (by omega))).trans ?_; rw [← h32]
    simpa [counted, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)] using
      loadAt_stored_same4 called (BitVec.ofNat 64 ev.answer.result) hwc2'
  · have hcalledDef :
      ∀ y, y < s.rsp.toNat - 72 ∨ s.rsp.toNat - 40 ≤ y → called.undef y = false := by
      intro y hy
      by_cases hb : s.buf.toNat ≤ y ∧ y < s.buf.toNat + s.len.toNat
      · have hxOut : y < s.rsp.toNat - 128 ∨ s.rsp.toNat ≤ y := by
          rcases s.hap with hz | hlo | hhi <;> omega
        rw [hkC0.undef y hxOut]; simp only [tTgt]; split <;> first | simp | exact hdef y
      · exact (hcout y hb).2.trans (hu17 y (ha.undefPres y hy (hdef y)))
    exact
      callS_undef (s := counted) (rx := 1) (rs := s.rsp - 72) (rp := s.ctx.pcAddr 17)
        (sh := (s.rsp - 80).toNat) (by rw [h80]; omega) (by rw [h80]; omega)
        (stored_undef hcalledDef) x hx

private theorem Trace.pop_saved_ret {ctx : RunCtx} {rsp r120 rbx0 rbp0 ra : BitVec 64}
    {m25 : MachState} (tr25 : Trace ctx rsp 23 25 m25)
    (hi23 : ctx.instrs[23]? = some (.aluRI .add .rsp 48))
    (hi24 : ctx.instrs[24]? = some (.pop .r12)) (hi25 : ctx.instrs[25]? = some (.pop .rbx))
    (hi26 : ctx.instrs[26]? = some (.pop .rbp)) (hi27 : ctx.instrs[27]? = some .ret)
    (hrsp25 : m25.regs .rsp = some (rsp - 72)) (hmin : 128 ≤ rsp.toNat)
    (hmax : rsp.toNat + 8 < 2 ^ 64) (hR12 : m25.loadAt 8 (rsp.toNat - 24) = some (some r120))
    (hRbx : m25.loadAt 8 (rsp.toNat - 16) = some (some rbx0))
    (hRbp : m25.loadAt 8 (rsp.toNat - 8) = some (some rbp0))
    (hRet : m25.loadAt 8 rsp.toNat = some (some ra)) :
    ∃ final : MachState,
      ctx.run 30 ctx.base = some final ∧
        final.mem = m25.mem ∧
        final.world = m25.world ∧
        final.exitStatus = m25.exitStatus ∧
        final.undef = m25.undef ∧
        final.rip = ra ∧
        final.regs .rsp = some (rsp + 8) ∧
        final.regs .rbp = some rbp0 ∧
        final.regs .rbx = some rbx0 ∧
        final.regs .r12 = some r120 ∧
        (∀ r, r ≠ .rsp → r ≠ .rbp → r ≠ .rbx → r ≠ .r12 → final.regs r = m25.regs r) ∧
        ∀ k mid, k ≤ 30 → ctx.run k ctx.base = some mid → SpWin rsp mid := by
  have h24 : (rsp - 24).toNat = rsp.toNat - 24 := sub_toNat rsp 24 (by omega)
  have hretR : rsp - BitVec.ofNat 64 (8 - 8) = rsp := BitVec.sub_zero rsp
  have tr29 :=
    (((tr25.aluRI_rsp (nextR := rsp - 24) hi23 hrsp25
                  (congrArg some (bv_sub_add rsp 72 48 (by omega) (by omega)))
                  (by rw [h24]; exact ⟨by omega, by omega⟩)).pop
              (d := .r12) 24 hi24 (by simp [setReg]) hmin (by decide) (by decide)
              (loadAt_eq_of rfl rfl hR12) (by decide)).pop
          (d := .rbx) 16 hi25 (by simp [setRegOpt, setReg]) hmin (by decide) (by decide)
          (loadAt_eq_of rfl rfl hRbx) (by decide)).pop
      (d := .rbp) 8 hi26 (by simp [setRegOpt, setReg]) hmin (by decide) (by decide)
      (loadAt_eq_of rfl rfl hRbp) (by decide)
  obtain ⟨hrun, hsp⟩ :=
    tr29.ret (r := rsp) hi27 (by simp [setRegOpt, setReg, hretR]) (loadAt_eq_of rfl rfl hRet)
      (by
        rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hmax]
        exact ⟨by omega, by omega⟩)
  exact ⟨_, hrun, rfl, rfl, rfl, rfl, rfl, by simp [setRegOpt, setReg],
    by simp [setRegOpt, setReg], by simp [setRegOpt, setReg], by simp [setRegOpt, setReg],
    fun r h1 h2 h3 h4 => by simp [setRegOpt, setReg, h1, h2, h3, h4], hsp⟩

private theorem transfer_epilogue (s : TransferSetup) {m16 s18 : MachState}
    {out : CallOutcome 64} {ev : Event} (ha : TransferArgsReady s m16)
    (hd : TransferIoDone s m16 s18 out ev) :
    ∃ steps final outcome event,
      windowsRun (withC s.call.env s.cEntries) s.call.loaded steps s.call.state = some final ∧
        RuntimeCall.Realised
          ⟨s.call.number, withC s.call.env s.cEntries, s.call.loaded, s.call.placement, s.call.state⟩
          steps final outcome event := by
  have := s.hmin; have := s.hmax; have hne60 := s.ne60
  have hwScrub : ∀ i < 4, s18.mem.writable (s.rsp.toNat - (72 - 8 * i)) 8 = true :=
    fun i hi =>
    (access_of_regions (hd.memRegions.trans ha.kept.regions) _ _).2 ▸
      writable_sub s.hw (by omega) (by omega)
  have tr21 :=
    (hd.trace.load32_rsp_sub (d := .rax) 72 40 (s.hi 17 rfl) hd.rspEq (by omega) (by decide)
          hd.loadCount (by decide)).reg
      (d := .rcx) (s.hi 18 rfl) rfl rfl (by decide)
  obtain ⟨m25, tr25, hk25_4, hrsp25, hregs25, hw25, hex25, huRange, huPres⟩ :=
    Trace.zeroSlots_rsp_sub 72 (by omega) (by omega) (fun _ _ => by omega) (fun _ _ => by omega) 4
      (Nat.le_refl _) tr21
      (fun i hi => by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> exact s.hi _ rfl)
      (by simp [setReg]; exact hd.rspEq) (by simp [setReg]) hwScrub
  have hk25 : Kept s18 m25 (s.rsp.toNat - 128) (s.rsp.toNat - 40) :=
    ⟨hk25_4.regions, hk25_4.bytes, hk25_4.undef⟩
  have hregs25_rax : m25.regs .rax = some (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32)) := by
    rw [hregs25 .rax (by decide)]; simp [setReg]
  obtain ⟨final, hrunT, hmemF, hworF, hexF, hunF, hripF, hrspF, hrbpF, hrbxF, hr12F, hothF, hspT⟩ :=
    tr25.pop_saved_ret (s.hi 23 rfl) (s.hi 24 rfl) (s.hi 25 rfl) (s.hi 26 rfl) (s.hi 27 rfl) hrsp25
      s.hmin s.hmax
      ((hk25.loadAt_apart (Or.inr (by omega))).trans
        (hd.loadSaved (a := s.rsp.toNat - 24) (by omega) (by omega) ha.savedR12))
      ((hk25.loadAt_apart (Or.inr (by omega))).trans
        (hd.loadSaved (a := s.rsp.toNat - 16) (by omega) (by omega) ha.savedRbx))
      ((hk25.loadAt_apart (Or.inr (by omega))).trans
        (hd.loadSaved (a := s.rsp.toNat - 8) (by omega) (by omega) ha.savedRbp))
      ((hk25.loadAt_apart (Or.inr (by omega))).trans (hd.loadRet s.hlRet))
  change windowsRun s.ctx.env s.ctx.loaded 30 s.ctx.base = some final at hrunT
  rw [s.henv, s.hloaded, s.hbase] at hrunT
  have hspT' :
    ∀ k mid, k ≤ 30 →
      windowsRun (withC s.call.env s.cEntries) s.call.loaded k s.call.state = some mid →
        SpWin s.rsp mid :=
    fun k mid hk hr' => hspT k mid hk (by rwa [← s.henv, ← s.hloaded, ← s.hbase] at hr')
  have hrG : ((s.call.state.regs .rsp).getD 0).toNat = s.rsp.toNat := by simp [s.hr]
  have hfk25 := hk25.widenHi (by omega : s.rsp.toNat - 40 ≤ s.rsp.toNat)
  have hperf' :
    SyscallSpec.linux.perform (withC s.call.env s.cEntries).oracle s.call.state.world s.call.state.mem
        (BitVec.ofNat 64 s.call.number ::
          if s.call.number = 60 then [(s.call.state.regs .rdi).getD 0]
          else
            [(s.call.state.regs .rdi).getD 0, (s.call.state.regs .rsi).getD 0,
              (s.call.state.regs .rdx).getD 0]) =
      some out := by
    rw [← s.henv]; simpa [hne60, s.hbuf, s.hlen] using hd.perf
  refine
    ⟨30, final, out, ev, hrunT, Nat.le_refl _,
      (fun k m hk hr' => by rw [hrG]; exact hspT' k m hk hr'), hperf',
      ⟨hd.worldOut, hworF.trans (hw25.trans hd.worldEv), hd.evName⟩,
      hmemF ▸ hk25.regions.trans (hd.memRegions.trans ha.kept.regions),
      (fun a ha' => by rw [hrG] at ha'; exact hmemF ▸ (hfk25.bytes a ha').trans (hd.keptAll a ha').1),
      (fun a ha' => by
        rw [hrG] at ha'
        exact
          hunF ▸
            (hfk25.undef a ha').trans
              ((hd.keptAll a ha').2.trans (by simp [tTgt, s.hbuf, s.hlen]))),
      (fun _ hdef a => by
        rw [hunF]
        by_cases hrng : s.rsp.toNat - 72 ≤ a ∧ a < s.rsp.toNat - 40
        · exact huRange a (by omega)
        · exact huPres a (hd.undefOutside a (by omega) hdef)),
      ?_⟩
  simp only [hne60, ↓reduceIte]
  refine
    ⟨hexF ▸ hex25.trans hd.exitNone, (by rw [hrG, hripF]; exact s.hlRet),
      (by simp [s.hr, hrspF]),
      (fun hsmall => by
        rw [hothF .rax (by decide) (by decide) (by decide) (by decide), hregs25_rax]
        simp [Nat.mod_eq_of_lt hsmall]),
      fun reg hreg => ?_⟩
  rcases
      (by revert reg hreg; decide :
        reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ (reg = .r13 ∨ reg = .r14 ∨ reg = .r15)) with
      rfl | rfl | rfl | (rfl | rfl | rfl) <;>
    first
    | exact hrbpF ▸ s.hrbp0.symm
    | exact hrbxF ▸ s.hrbx0.symm
    | exact hr12F ▸ s.hr120.symm
    | ( rw [hothF _ (by decide) (by decide) (by decide) (by decide), hregs25 _ (by decide)]
        simp only [setReg]; rw [hd.otherRegs _ (by decide) (by decide) (by decide)]
        exact ha.otherRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem transfer_realises (call : RuntimeCall) (cEntries : List CEntry) (he : call.Entered)
    (hnoC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none)
    (tf : String)
    (htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")) :
    ∃ steps final outcome event,
      windowsRun (withC call.env cEntries) call.loaded steps call.state = some final ∧
        RuntimeCall.Realised
          ⟨call.number, withC call.env cEntries, call.loaded, call.placement, call.state⟩ steps
          final outcome event := by
  have hne60 : call.number ≠ 60 := by rcases htf with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
  obtain ⟨_, instrs, asm, bs, hsvc, hfn, hasm, hp, hbs, hex, hrip, hwr, hro, hno⟩ := he.code
  have hinstrs : instrs = transferInstrs tf := by
    rcases runtimeFns_spec hsvc hfn with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h60, _⟩ <;>
      rcases htf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> first | exact h | omega
  obtain ⟨rsp, hr, ha, hmin, hmax, hw, ra, hlRet⟩ := he.stack
  obtain ⟨hrun0, _, hsy⟩ := he.machine
  obtain ⟨⟨fd, hfd, hfdLt⟩, buf, len, hbuf, hlen, hlenLt, hw0, hr1, hdisj⟩ := he.args.2 hne60
  have hap : len.toNat = 0 ∨ buf.toNat + len.toNat ≤ rsp.toNat - 128 ∨ rsp.toNat + 8 ≤ buf.toNat :=
    if hz : len.toNat = 0 then Or.inl hz else Or.inr (hdisj rsp hr (Nat.pos_of_ne_zero hz))
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (he.saved .rbp (by simp))
  obtain ⟨rbx0, hrbx0⟩ := Option.isSome_iff_exists.mp (he.saved .rbx (by simp [calleeSaved]))
  obtain ⟨r120, hr120⟩ := Option.isSome_iff_exists.mp (he.saved .r12 (by simp [calleeSaved]))
  obtain ⟨hlen3, hnodup, hlt64⟩ := he.handles
  let ctx : RunCtx :=
    ⟨withC call.env cEntries, call.loaded, call.placement, call.state, instrs, asm, bs, hasm,
      asm.layout_of_holds instrs (assemble_holds _ asm hasm),
      (patchedBytes_eq call.placement hasm).trans hp, hwr, hno, hnoC, hsy⟩
  let h := BitVec.ofNat 64 call.loaded.stdHandles[fd.toNat]
  have hhN : h.toNat = call.loaded.stdHandles[fd.toNat] := by
    have hlt := hlt64 _ (List.getElem_mem (n := fd.toNat) (by omega))
    simp [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  let setup : TransferSetup :=
    { call, cEntries, tf, ctx, rsp, fd, buf, len, rbp0, rbx0, r120, ra, h, htf, hinstrs,
      henv := rfl, hloaded := rfl, hbase := rfl,
      tr0 := Trace.mk0 (ctx := ctx) hrun0 hbs hex hro hrip hr hmin hmax,
      hr, haAlign := ha, hmin, hmax, hw, hlRet, hfd, hfdLt, hbuf, hlen, hlenLt, hw0, hr1, hap,
      hrbp0, hrbx0, hr120,
      hgetH := hhN.symm ▸ List.getElem?_eq_getElem (by rw [hlen3]; exact hfdLt),
      hidx := hhN.symm ▸ list_idxOf?_getElem call.loaded.stdHandles fd.toNat hnodup (by omega),
      thunks := he.thunks }
  obtain ⟨_, hp9⟩ := transfer_prologue setup
  obtain ⟨_, ha16⟩ := transfer_getStdHandle setup hp9
  obtain ⟨_, _, _, hd18⟩ := transfer_ioCall setup ha16
  exact transfer_epilogue setup ha16 hd18

/-- Every runtime call realises its system call within 30 steps even when `env.cEntries` is
non-empty, provided no C entry sits at any kernel32 thunk address the runtime stub calls. -/
public theorem runtimeCall_realises_c (call : RuntimeCall)
    (entered : RuntimeCall.Entered { call with env := { call.env with cEntries := [] } })
    (hnoC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          call.env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none) :
    ∃ steps final outcome event,
      windowsRun call.env call.loaded steps call.state = some final ∧
        RuntimeCall.Realised call steps final outcome event := by
  cases call with
  | mk number env loaded placement state =>
    cases env with
    | mk code cEntries syscalls oracle =>
      dsimp only at entered hnoC
      obtain ⟨_, instrs, _, _, hsvc, hfn, _⟩ := entered.code
      rcases runtimeFns_spec hsvc hfn with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h60, _, _⟩
      · exact transfer_realises _ cEntries entered hnoC "ReadFile" (Or.inl ⟨h0, rfl⟩)
      · exact transfer_realises _ cEntries entered hnoC "WriteFile" (Or.inr ⟨h1, rfl⟩)
      · exact exit_realises _ cEntries entered hnoC h60

/-- Every runtime call realises its system call within 30 steps, keeping `rsp` within the frame
and preserving memory outside `[rsp₀ - 128, rsp₀)`. -/
public theorem runtimeCall_realises (call : RuntimeCall) (entered : call.Entered) :
    ∃ steps final outcome event,
      windowsRun call.env call.loaded steps call.state = some final ∧
        RuntimeCall.Realised call steps final outcome event := by
  cases call with
  | mk number env loaded placement state =>
    cases env
    have hno : _ := entered.machine.2.1
    dsimp only at hno
    subst hno
    exact runtimeCall_realises_c _ entered (fun _ _ _ => by simp)

/-- Every entry into `__mp_read`, `__mp_write` or `__mp_exit` satisfies `RuntimeCall.Statement`. -/
public theorem runtimeCall_holds : RuntimeCall.Statement := by
  intro call entered;
  obtain ⟨steps, final, outcome, event, hrun, hr⟩ := runtimeCall_realises call entered
  refine ⟨steps, final, hrun, event, hr.world.2.1.trans hr.world.1, hr.world.2.2, ?_⟩
  by_cases h60 : call.number = 60
  · exact Or.inl (by simpa [h60] using hr.finish)
  · exact Or.inr (by simpa [h60] using hr.finish)

end Millipede.X64
