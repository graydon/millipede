module

public import Millipede.Target.A64.MacLib
public import Millipede.Target.A64.SelectProof

@[expose] public section

/-!
# Runs of the macOS system-call routine and the model of libSystem

A call of `mp_mac_sys` runs the routine and the model functions of `libPage` from memory. Most of
their instructions fall through and keep `sp`, so the run is composed of stretches of such
instructions joined by the branches `bl`, `ret x16` and `ret x30`. `go` executes a stretch and
fails unless every instruction falls through with `sp` unchanged, and `go_leg` turns a stretch
that `go` completes into machine steps, given its bytes at `pc`.

The routine stores registers in `mp_mac_save` before the model code makes its system call, so the
call is made from a memory that differs from the caller's on the bytes of that region.
`trap_agree` shows that the call then has the caller's result and world, and the caller's memory
up to those bytes, when its buffer lies outside them.

The model functions run as stretches from their first instruction when `sp` is a multiple of 16.
`go_fileIo` runs `write` or `read` up to its `ret`, which leaves `-1` in `x0` and stores the error
number in `errno` when the Linux call returns an error word, and `go_error` and `go_exit` run
`__error` and `_exit`.
-/

namespace Millipede.A64.MacLib

open Sel (wa word Region)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa W

/-- The machine of macOS through libSystem. -/
abbrev Mm : Sem := Sel.M (A := arch) macos

/-- Executes `is` from `s`, provided that the world has not halted before an instruction and that
every instruction falls through to `pc + 4` and keeps `sp`. -/
def go (ω : Oracle) : List Instr → State → Option State
  | [], s => some s
  | i :: is, s =>
    if s.world.halted then none else
    match exec (macos.trap ω) i 4 s with
    | some s₁ => if s₁.regs.pc = s.regs.pc + 4 ∧ s₁.regs.x 31 = s.regs.x 31 then go ω is s₁ else none
    | none => none

@[simp] theorem go_nil (ω : Oracle) (s : State) : go ω [] s = some s := rfl

theorem go_cons {ω : Oracle} {i : Instr} {is : List Instr} {s s₁ : State}
    (hh : s.world.halted = false) (hx : exec (macos.trap ω) i 4 s = some s₁)
    (hpc : s₁.regs.pc = s.regs.pc + 4) (hsp : s₁.regs.x 31 = s.regs.x 31) :
    go ω (i :: is) s = go ω is s₁ := by
  simp only [go, hh, hx, Bool.false_eq_true, ite_false]
  exact ite_eq_left_iff.mpr fun h => absurd ⟨hpc, hsp⟩ h

theorem go_append (ω : Oracle) : ∀ (xs ys : List Instr) (s : State),
    go ω (xs ++ ys) s = (go ω xs s).bind (go ω ys)
  | [], _, _ => rfl
  | x :: xs, ys, s => by
    simp only [List.cons_append, go]
    split
    · rfl
    · cases exec (macos.trap ω) x 4 s with
      | none => rfl
      | some s₁ =>
        simp only
        split
        · exact go_append ω xs ys s₁
        · rfl

/-- One machine step executes the valid instruction whose bytes are at `pc`. -/
theorem step_one {ω : Oracle} {s s' : State} {i : Instr} {c : Nat} (hh : s.world.halted = false)
    (hv : i.valid = true) (hc : s.mem.CodeAt s.regs.pc (bytes i))
    (hx : exec (macos.trap ω) i 4 s = some s') : Mm.step ω (s, c) = some (s', c + 1) :=
  Sel.step_exec (A := arch) macos laws hh (show isa.encode i = some (bytes i) by simp [hv])
    hc (by rw [bytes_length]; exact hx)

/-- A branch or any other single instruction at `pc` that keeps `sp` is a leg of one step. -/
theorem leg_one {ω : Oracle} {s s' : State} {i : Instr} {c : Nat} (hh : s.world.halted = false)
    (hv : i.valid = true) (hc : s.mem.CodeAt s.regs.pc (bytes i))
    (hx : exec (macos.trap ω) i 4 s = some s') (hsp : s'.regs.x 31 = s.regs.x 31) :
    Sel.Leg (A := arch) macos ω (fun x => x.regs.x 31 = s.regs.x 31) s c 1 s' ∧
      Memory.Frame s.mem s'.mem :=
  ⟨Sel.Leg.one (step_one hh hv hc hx) rfl hsp,
    (exec_respects (macos.trap ω) i 4 s s' (macos.trap_respects ω) hx).1⟩

/-- A stretch that `go` completes, whose valid instructions are at `pc` in W^X memory, is a leg of
one step per instruction, which changes memory only by stores and ends after the stretch. -/
theorem go_leg {ω : Oracle} : ∀ {is : List Instr} {s s' : State} (c : Nat),
    (∀ i ∈ is, i.valid = true) → s.mem.WxorX → s.mem.CodeAt s.regs.pc (is.flatMap bytes) →
    go ω is s = some s' →
    Sel.Leg (A := arch) macos ω (fun x => x.regs.x 31 = s.regs.x 31) s c is.length s' ∧
      Memory.Frame s.mem s'.mem ∧ s'.regs.pc = s.regs.pc + UInt64.ofNat (4 * is.length)
  | [], s, s', c, _, _, _, h => by
    cases h
    exact ⟨⟨rfl, Sel.RunAll.zero rfl⟩, Memory.Frame.refl _, by simp⟩
  | i :: is, s, s', c, hv, hwx, hc, h => by
    simp only [go] at h
    split at h
    · cases h
    · rename_i hh
      cases hx : exec (macos.trap ω) i 4 s with
      | none => rw [hx] at h; cases h
      | some s₁ =>
        rw [hx] at h
        simp only at h
        split at h
        · rename_i hps
          obtain ⟨hpc, hsp⟩ := hps
          rw [List.flatMap_cons] at hc
          obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hc
          have hh' : s.world.halted = false := by simpa using hh
          have hst := step_one (c := c) hh' (hv i List.mem_cons_self) hc₁ hx
          have hF := (exec_respects (macos.trap ω) i 4 s s₁ (macos.trap_respects ω) hx).1
          obtain ⟨hL, hF', hpc'⟩ := go_leg (c := c + 1) (fun j hj => hv j (List.mem_cons_of_mem _ hj))
            (hF.wxorx hwx) (by rw [hpc]; exact Sel.codeAt_frame hwx hF _ _ (by simpa [bytes_length] using hc₂)) h
          refine ⟨?_, hF.trans hF', ?_⟩
          · rw [List.length_cons, Nat.add_comm]
            exact Sel.Leg.trans (n₁ := 1)
              (Sel.Leg.one (Q := fun x : State => x.regs.x 31 = s.regs.x 31) hst rfl hsp)
              (hL.mono fun x hx => hx.trans hsp)
          rw [hpc', hpc, List.length_cons, UInt64.add_assoc]
          congr 1
          rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, ← UInt64.ofNat_add]
          congr 1; omega
        · cases h

/-! ## Memories that differ on a set of bytes -/

/-- `m'` has the page size and permissions of `m` and its bytes outside `S`. -/
def Agree (S : UInt64 → Prop) (m m' : Memory) : Prop :=
  m'.pageBits = m.pageBits ∧ m'.perm = m.perm ∧ ∀ a, ¬ S a → m'.bytes a = m.bytes a

namespace Agree

variable {S : UInt64 → Prop}

theorem refl (m : Memory) : Agree S m m := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem trans {m₁ m₂ m₃ : Memory} (h₁ : Agree S m₁ m₂) (h₂ : Agree S m₂ m₃) : Agree S m₁ m₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun a ha => (h₂.2.2 a ha).trans (h₁.2.2 a ha)⟩

theorem permAt {m m' : Memory} (h : Agree S m m') (a : UInt64) : m'.permAt a = m.permAt a := by
  unfold Memory.permAt Memory.page; rw [h.1, h.2.1]

theorem set {m m' : Memory} (h : Agree S m m') (a : UInt64) (b : UInt8) :
    Agree S (m.set a b) (m'.set a b) :=
  ⟨h.1, h.2.1, fun x hx => by
    simp only [Memory.set]; split
    · rfl
    · exact h.2.2 x hx⟩

/-- The same store succeeds in both memories and keeps them in agreement. -/
theorem write : ∀ {m m' : Memory}, Agree S m m' → ∀ (bs : List UInt8) (a : UInt64) (m₁ : Memory),
    m.write a bs = some m₁ → ∃ m₁', m'.write a bs = some m₁' ∧ Agree S m₁ m₁'
  | _, _, h, [], _, _, e => by cases e; exact ⟨_, rfl, h⟩
  | m, m', h, b :: bs, a, m₁, e => by
    simp only [Memory.write] at e ⊢
    have hw : m'.writable a = m.writable a := by unfold Memory.writable; rw [h.permAt]
    rw [hw]
    split at e
    · rename_i hw'
      simp only [hw', ite_true]
      exact write (h.set a b) bs (a + 1) m₁ e
    · cases e

theorem writeAll : ∀ {m m' : Memory}, Agree S m m' → ∀ (as : List UInt64) (bss : List (List UInt8))
    (m₁ : Memory), m.writeAll as bss = some m₁ → ∃ m₁', m'.writeAll as bss = some m₁' ∧ Agree S m₁ m₁'
  | m, m', h, a :: as, bs :: bss, m₁, e => by
    simp only [Memory.writeAll] at e ⊢
    obtain ⟨m₂, h₂, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨m₂', h₂', hA⟩ := write h bs a m₂ h₂
    rw [h₂', Option.bind_some]
    exact writeAll hA as bss m₁ e
  | _, _, h, [], _, _, e => by cases e; exact ⟨_, rfl, h⟩
  | _, _, h, _ :: _, [], _, e => by cases e; exact ⟨_, rfl, h⟩

/-- A read of bytes outside `S` gives the same bytes in both memories. -/
theorem read {m m' : Memory} (h : Agree S m m') : ∀ (n : Nat) (a : UInt64),
    (∀ i, i < n → ¬ S (a + UInt64.ofNat i)) → m'.read a n = m.read a n
  | 0, _, _ => rfl
  | n + 1, a, hS => by
    simp only [Memory.read]
    have hr : m'.readable a = m.readable a := by unfold Memory.readable; rw [h.permAt]
    have h0 : m'.bytes a = m.bytes a := h.2.2 a (by simpa using hS 0 (by omega))
    rw [hr, h0, read h n (a + 1) fun i hi => by
      have := hS (i + 1) (by omega)
      have e : a + 1 + UInt64.ofNat i = a + UInt64.ofNat (i + 1) := by
        rw [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat i), ← UInt64.add_assoc]; rfl
      rwa [e]]

end Agree

/-! ## The system call that the model code makes -/

/-- A system call depends on `x8`, the arguments `x0` to `x2`, the world and, for `read` and
`write`, the bytes of the buffer. Made from a state `u` whose memory agrees with that of `t` outside
`S`, where the buffer lies outside `S`, it has the result, the world and, up to `S`, the memory of
the call made from `t`. -/
theorem trap_agree {ω : Oracle} {S : UInt64 → Prop} {t u : State} {v : UInt64} {mem' : Memory}
    {w' : World} (h : macos.trap ω t = some ⟨t.regs.set 0 v, mem', w'⟩) (hw : u.world = t.world)
    (hx : ∀ k : Reg, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 8 → u.regs.x k = t.regs.x k)
    (hm : Agree S t.mem u.mem)
    (hbuf : ∀ i, i < (t.regs.x 2).toNat → ¬ S (t.regs.x 1 + UInt64.ofNat i)) :
    ∃ mem'', macos.trap ω u = some ⟨u.regs.set 0 v, mem'', w'⟩ ∧ Agree S mem' mem'' := by
  have e0 := hx 0 (by simp); have e1 := hx 1 (by simp); have e2 := hx 2 (by simp)
  have e8 := hx 8 (by simp)
  have hrd := hm.read (t.regs.x 2).toNat (t.regs.x 1) hbuf
  have hc : macos.sysCall u = macos.sysCall t := by
    show (if u.regs.x 8 = 93 then _ else _) = (if t.regs.x 8 = 93 then _ else _)
    simp only [show (BitVec.ofNat 5 0 : Reg) = 0 from rfl, show (BitVec.ofNat 5 1 : Reg) = 1 from rfl,
      show (BitVec.ofNat 5 2 : Reg) = 2 from rfl, e0, e1, e2, e8, hrd]
  have ho : macos.sysOut u = macos.sysOut t := by
    show (if u.regs.x 8 = 63 then _ else _) = (if t.regs.x 8 = 63 then _ else _)
    simp only [show (BitVec.ofNat 5 1 : Reg) = 1 from rfl, e1, e8]
  unfold Abi.trap at h ⊢
  rw [hc, ho, hw]
  split at h
  · obtain ⟨m, hm', he⟩ := Option.map_eq_some_iff.mp h
    simp only [MState.mk.injEq] at he
    obtain ⟨hr, rfl, rfl⟩ := he
    obtain ⟨m'', h'', hA⟩ := hm.writeAll _ _ m hm'
    refine ⟨m'', ?_, hA⟩
    simp only [h'', Option.map_some, Option.some.injEq, MState.mk.injEq, and_true]
    have : ((t.regs.set 0 _ : Regs)).x 0 = (t.regs.set 0 v).x 0 := congrArg (fun r : Regs => r.x 0) hr
    simp only [Regs.set_x, ite_true] at this
    show u.regs.set 0 _ = u.regs.set 0 v
    rw [this]
  · cases h

/-! ## The alignment check of the model functions -/

theorem pc_add (p c : UInt64) (h : p % 4 = 0) (hc : c % 4 = 0) : (p + c) % 4 = 0 := by
  have h1 := congrArg UInt64.toNat h; have h2 := congrArg UInt64.toNat hc
  apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add] at h1 h2 ⊢; omega

@[simp] theorem wid_true (v : UInt64) : wid true v = v := rfl

/-- `ubfm d, n, #0, #3` keeps the low four bits. -/
theorem low4 (a : UInt64) : bin true (fun w x _ => bfmVal false w x 0 3) a 0 = a % 16 := by
  apply UInt64.toNat_inj.mp
  have := a.toNat_lt
  simp [bin, bfmVal, BitVec.extractLsb'_toNat]; omega

/-- With `sp` a multiple of 16, the check that starts a model function falls through with `x9`
zero. -/
theorem go_aligned {ω : Oracle} {u : State} (hh : u.world.halted = false) (hp : u.regs.pc % 4 = 0)
    (hsp : u.regs.x 31#5 % 16 = 0) (off : Nat) (body : List Instr) :
    go ω (alignPre off ++ body) u =
      go ω body { u with regs := { u.regs.set 9 0 with pc := u.regs.pc + 12 } } := by
  simp [alignPre, go, exec, hh, hp, pc_add, State.goto, Regs.setZ, low4, addSub_add, hsp,
    UInt64.add_assoc]
  congr 3
  funext k
  by_cases e : k = 9#5 <;> simp [e]

/-! ## The model functions -/

/-- The registers that `clobber` sets: `x1` to `x17`. -/
def Clob (k : Reg) : Prop := 1 ≤ k.toNat ∧ k.toNat ≤ 17

theorem clob_eq {k : Reg} (hk : ¬ Clob k) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 17) :
    (k = BitVec.ofNat 5 n) = False := by
  simp only [eq_iff_iff, iff_false]; rintro rfl
  simp only [Clob, BitVec.toNat_ofNat] at hk; omega

theorem go_clobber {ω : Oracle} {u : State} (hh : u.world.halted = false) (hp : u.regs.pc % 4 = 0) :
    ∃ u', go ω clobber u = some u' ∧ u'.mem = u.mem ∧ u'.world = u.world ∧
      u'.regs.pc = u.regs.pc + 72 ∧ ∀ k, ¬ Clob k → u'.regs.x k = u.regs.x k := by
  simp [clobber, go, exec, hh, hp, pc_add, State.goto, Regs.setZ, UInt64.add_assoc, List.range, List.range.loop]
  intro k hk
  simp [clob_eq hk]

/-- `__error` from its first instruction: `x0` holds the address of `errno`, `x1` to `x17` are
overwritten, and memory, world and every other register are kept. -/
theorem go_error {ω : Oracle} {u : State} (hh : u.world.halted = false) (hp : u.regs.pc = libAddr 3) :
    ∃ u', go ω errorBody u = some u' ∧ u'.mem = u.mem ∧ u'.world = u.world ∧
      u'.regs.pc = u.regs.pc + 76 ∧ u'.regs.x 0 = errnoAddr ∧
      ∀ k, k ≠ 0 → ¬ Clob k → u'.regs.x k = u.regs.x k := by
  have hp4 : u.regs.pc % 4 = 0 := by rw [hp]; decide
  obtain ⟨u', h, hm, hw, hpc, hk⟩ := go_clobber (ω := ω)
    (u := u.goto (u.regs.setZ 0 errnoAddr) (u.regs.pc + 4)) hh (by simp [State.goto, pc_add, hp4])
  refine ⟨u', ?_, hm, hw, ?_, ?_, fun k h0 hc => ?_⟩
  · rw [errorBody, List.singleton_append,
      go_cons (s₁ := u.goto (u.regs.setZ 0 errnoAddr) (u.regs.pc + 4)) hh ?_ (by simp [State.goto])
        (by simp [State.goto, Regs.setZ])]
    · exact h
    · have e : libAddr 3 + sext (BitVec.ofNat 21 (0x4000 - 512 * 3 - 4 * 0)) = errnoAddr := by decide
      simp only [exec, adrErrno, hp]
      simp [e]; decide
  · rw [hpc]; simp [State.goto, UInt64.add_assoc]
  · rw [hk 0 (by simp [Clob])]; simp [State.goto, Regs.setZ]
  · rw [hk k hc]; simp [State.goto, Regs.setZ]; exact fun e => absurd e h0

/-- `cmn x, #4095` sets the carry flag exactly for an error word. -/
theorem cmn_c (x : UInt64) :
    (addSub true false x 4095).2.c = decide (2 ^ 64 - 4095 ≤ x.toNat) := by
  have := x.toNat_lt
  simp only [addSub, addWithCarry]
  by_cases h : 2 ^ 64 - 4095 ≤ x.toNat
  · simp [h]
  · simp [h]; omega

/-- The instructions of `write` and `read` after the Linux call and before `clobber`. -/
def errIs (n : Nat) : List Instr :=
  [.addImm true false true 31 0 4095 false, .addReg true true false 9 31 0, adrErrno n 7 10,
    .ldr .w 11 (.uimm 10 0), .csel .csel true 11 9 11 .cs, .str .w 11 (.uimm 10 0), .mov .n true 9 0 0,
    .csel .csel true 0 9 0 .cs]

theorem fileIoBody_eq (n : Nat) (nr : BitVec 16) :
    fileIoBody n nr = [.mov .z true 8 nr 0, .svc 0] ++ errIs n ++ clobber := rfl

/-- After the Linux call of `write` or `read`, an error word `-e` in `x0` becomes `-1` and `e` is
stored in `errno`, and any other word is kept, with `errno` stored back unchanged. -/
theorem go_errIs {ω : Oracle} {n : Nat} (hn : n < 2) {u : State} (hh : u.world.halted = false)
    (hp : u.regs.pc = libAddr n + 20)
    (hE : ∀ i : Nat, i < 4 → u.mem.readable (errnoAddr + UInt64.ofNat i) = true ∧
      u.mem.writable (errnoAddr + UInt64.ofNat i) = true) :
    ∃ u', go ω (errIs n) u = some u' ∧ u'.world = u.world ∧ u'.regs.pc = u.regs.pc + 32 ∧
      u'.regs.x 0 = (if 2 ^ 64 - 4095 ≤ (u.regs.x 0).toNat then -1 else u.regs.x 0) ∧
      u.mem.writeWord errnoAddr 4 (if 2 ^ 64 - 4095 ≤ (u.regs.x 0).toNat then 0 - u.regs.x 0
        else decodeLE (Sel.bytesFrom u.mem errnoAddr 4)) = some u'.mem ∧
      ∀ k, k ≠ 0 → ¬ Clob k → u'.regs.x k = u.regs.x k := by
  have hp4 : u.regs.pc % 4 = 0 := by rw [hp]; rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
  have ha : u.regs.pc + (8 + sext (BitVec.ofNat 21 (16384 - 512 * n - 28))) = errnoAddr := by
    rw [hp]; rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
  have hr := Sel.read_eq u.mem 4 errnoAddr fun i hi => (hE i hi).1
  by_cases herr : 2 ^ 64 - 4095 ≤ (u.regs.x 0).toNat
  · obtain ⟨m', hm⟩ := Sel.write_some (natBytes 4 (-u.regs.x 0#5).toNat) u.mem errnoAddr
      fun i hi => (hE i (by simpa [natBytes_length] using hi)).2
    have herr' : (18446744073709547521 : Nat) ≤ (u.regs.x 0#5).toNat := herr
    simp only [UInt64.toNat_neg] at hm
    simp [herr', errIs, go, exec, hh, hp4, pc_add, State.goto, Regs.setZ, UInt64.add_assoc, adrErrno,
      Addr.aligned, Addr.ea, Addr.base, ha, Memory.readWord, hr, cmn_c, Size.bytes, bin,
      Cond.holds, addSub_sub, Memory.writeWord, hm]
    exact ⟨by simp [movVal, wid], fun k h0 hk => by simp [clob_eq hk, h0]⟩
  · obtain ⟨m', hm⟩ := Sel.write_some (natBytes 4 (decodeLE (Sel.bytesFrom u.mem errnoAddr 4)).toNat)
      u.mem errnoAddr fun i hi => (hE i (by simpa [natBytes_length] using hi)).2
    have herr' : ¬ (18446744073709547521 : Nat) ≤ (u.regs.x 0#5).toNat := herr
    simp [herr', errIs, go, exec, hh, hp4, pc_add, State.goto, Regs.setZ, UInt64.add_assoc, adrErrno,
      Addr.aligned, Addr.ea, Addr.base, ha, Memory.readWord, hr, cmn_c, Size.bytes, bin,
      Cond.holds, addSub_sub, Memory.writeWord, hm, CselOp.eval]
    exact fun k h0 hk => by simp [clob_eq hk, h0]

@[simp] theorem movVal_z (old : UInt64) (imm : BitVec 16) :
    movVal .z true old imm 0#2 = UInt64.ofNat imm.toNat := by
  simp [movVal, wid]

/-- Composes two stretches that `go` completes. -/
theorem go_bind {ω : Oracle} {xs ys : List Instr} {u : State} {Q P : State → Prop}
    (h : ∃ u₁, go ω xs u = some u₁ ∧ Q u₁) (k : ∀ u₁, Q u₁ → ∃ u', go ω ys u₁ = some u' ∧ P u') :
    ∃ u', (go ω xs u).bind (go ω ys) = some u' ∧ P u' := by
  obtain ⟨u₁, h₁, hq⟩ := h
  rw [h₁]; exact k u₁ hq

/-- `write` or `read` from its first instruction, with `sp` a multiple of 16: the Linux call with
number `nr` and the caller's `x0` to `x2`, then the error convention of `go_errIs` and `clobber`. -/
theorem go_fileIo {ω : Oracle} {n : Nat} (hn : n < 2) (nr : BitVec 16) {u : State}
    (hh : u.world.halted = false) (hp : u.regs.pc = libAddr n) (hsp : u.regs.x 31#5 % 16 = 0)
    {v : UInt64} {mem' : Memory} {w' : World}
    (htr : ∀ u₁ : State, u₁.mem = u.mem → u₁.world = u.world →
      u₁.regs.x 0 = u.regs.x 0 → u₁.regs.x 1 = u.regs.x 1 → u₁.regs.x 2 = u.regs.x 2 →
      u₁.regs.x 8 = UInt64.ofNat nr.toNat → macos.trap ω u₁ = some ⟨u₁.regs.set 0 v, mem', w'⟩)
    (hw' : w'.halted = false)
    (hE : ∀ i : Nat, i < 4 → mem'.readable (errnoAddr + UInt64.ofNat i) = true ∧
      mem'.writable (errnoAddr + UInt64.ofNat i) = true) (off : Nat) :
    ∃ u', go ω (alignPre off ++ fileIoBody n nr) u = some u' ∧ u'.world = w' ∧
      u'.regs.pc = u.regs.pc + 124 ∧
      u'.regs.x 0 = (if 2 ^ 64 - 4095 ≤ v.toNat then -1 else v) ∧
      mem'.writeWord errnoAddr 4 (if 2 ^ 64 - 4095 ≤ v.toNat then 0 - v
        else decodeLE (Sel.bytesFrom mem' errnoAddr 4)) = some u'.mem ∧
      ∀ k, k ≠ 0 → ¬ Clob k → u'.regs.x k = u.regs.x k := by
  have hp4 : u.regs.pc % 4 = 0 := by rw [hp]; rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
  rw [go_aligned hh hp4 hsp, fileIoBody_eq, go_append, go_append]
  simp [go, exec, hh, hp4, pc_add, State.goto, Regs.setZ, UInt64.add_assoc]
  rw [htr]
  rotate_left
  all_goals try rfl
  simp
  refine go_bind (go_errIs hn hw' (by simp [hp]) hE) fun u₂ hq => ?_
  obtain ⟨hw₂, hp₂, h0₂, hm₂, hk₂⟩ := hq
  simp only [Regs.set_x] at hw₂ hp₂ h0₂ hm₂ hk₂
  obtain ⟨u', h, hm, hw, hpc, hk⟩ := go_clobber (ω := ω) (u := u₂) (by rw [hw₂]; exact hw')
    (by rw [hp₂]; exact pc_add _ _ (pc_add _ _ hp4 (by decide)) (by decide))
  refine ⟨u', h, by rw [hw, hw₂], by rw [hpc, hp₂]; simp [UInt64.add_assoc], ?_, by rw [hm]; simpa using hm₂,
    fun k h0 hc => ?_⟩
  · refine (hk 0 (by simp [Clob])).trans ?_; rw [h0₂]; simp
  · rw [hk k hc, hk₂ k h0 hc]; simp [h0, clob_eq hc]

/-- `_exit` from its first instruction, with `sp` a multiple of 16, makes the Linux call `exit`
with the caller's `x0`. -/
theorem go_exit {ω : Oracle} {u : State} (hh : u.world.halted = false) (hp : u.regs.pc = libAddr 2)
    (hsp : u.regs.x 31#5 % 16 = 0) {v : UInt64} {mem' : Memory} {w' : World}
    (htr : ∀ u₁ : State, u₁.mem = u.mem → u₁.world = u.world → u₁.regs.x 0 = u.regs.x 0 →
      u₁.regs.x 8 = 93 → macos.trap ω u₁ = some ⟨u₁.regs.set 0 v, mem', w'⟩) :
    ∃ u', go ω (alignedIs [.mov .z true 8 93 0, .svc 0]) u = some u' ∧ u'.world = w' := by
  have hp4 : u.regs.pc % 4 = 0 := by rw [hp]; decide
  rw [alignedIs, go_aligned hh hp4 hsp]
  simp [go, exec, hh, hp4, pc_add, State.goto, Regs.setZ, UInt64.add_assoc]
  rw [htr]
  rotate_left
  all_goals try rfl
  simp

end Millipede.A64.MacLib
