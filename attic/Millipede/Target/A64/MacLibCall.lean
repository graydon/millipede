module

public import Millipede.Target.A64.MacLibSys

@[expose] public section

/-!
# The run of a system call on arm64 macOS

A system call `bl mp_mac_sys` runs the routine and the model functions for a fixed number of
machine steps, 112 for `write` or `read` and 30 for `exit`. The run is composed of stretches that
`go` executes and of the branches `b.eq` and `ret` between them, and every state of it has the
caller's `sp`. For `write` or `read` the routine returns with the Linux result word in `x0`, the
registers it saved restored and memory equal to the call's outside `mp_mac_save` and `errno`, so
the platform `plat` satisfies `PlatOk`.
-/

namespace Millipede.A64.MacLib

open Sel (wa word Region Agree)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa W

/-! ## Runs -/

/-- A run of `n` machine steps from `s` at clock `c` to `s'` in which every state has `sp` equal to
`sp` and memory changes only by stores. -/
def Run (oracle : Oracle) (sp : UInt64) (s : State) (c n : Nat) (s' : State) : Prop :=
  Sel.Leg (A := arch) macos oracle (fun x => x.regs.x 31 = sp) s c n s' ∧ Memory.Frame s.mem s'.mem

/-- A run is a leg of the Linux machine, whose system calls are those of `macos`, in which `sp`
stays where it was. -/
theorem Run.leg {oracle : Oracle} {s s' : State} {c n : Nat} (h : Run oracle (s.regs.x 31) s c n s')
    {w : Nat} : Sel.Leg (A := arch) linux oracle (Sel.SpWin w s) s c n s' :=
  ⟨h.1.run, fun k hk t' ht => Sel.spWin_of_eq (h.1.all k hk t' ht)⟩

theorem Run.trans {oracle : Oracle} {sp : UInt64} {s s₁ s₂ : State} {c n₁ n₂ : Nat}
    (h₁ : Run oracle sp s c n₁ s₁) (h₂ : Run oracle sp s₁ (c + n₁) n₂ s₂) : Run oracle sp s c (n₁ + n₂) s₂ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- The bytes of `xs ++ ys` at `q` are those of `xs` at `q` and of `ys` after them. -/
theorem code_split {m : Memory} {q : UInt64} {xs ys : List Instr}
    (h : m.CodeAt q ((xs ++ ys).flatMap bytes)) :
    m.CodeAt q (xs.flatMap bytes) ∧ m.CodeAt (q + UInt64.ofNat (4 * xs.length)) (ys.flatMap bytes) := by
  rw [List.flatMap_append] at h
  have := Sel.codeAt_append _ _ _ _ h
  rw [flatMap_bytes_length] at this
  exact this

/-- A stretch that `go` completes from a state whose memory arose by stores from the W^X memory
`m` that holds its code. -/
theorem run_go {oracle : Oracle} {sp : UInt64} {m : Memory} {is : List Instr} {s s' : State} (c : Nat)
    (hwx : m.WxorX) (hF : Memory.Frame m s.mem) (hv : ∀ i ∈ is, i.valid = true)
    (hc : m.CodeAt s.regs.pc (is.flatMap bytes)) (hsp : s.regs.x 31 = sp) (hg : go oracle is s = some s') :
    Run oracle sp s c is.length s' ∧ s'.regs.pc = s.regs.pc + UInt64.ofNat (4 * is.length) := by
  obtain ⟨hL, hF', hpc⟩ := go_leg c hv (hF.wxorx hwx) (Sel.codeAt_frame hwx hF _ _ hc) hg
  exact ⟨⟨hL.mono fun x hx => hx.trans hsp, hF'⟩, hpc⟩

/-- One instruction at `pc`, in the same setting as `run_go`, that keeps `sp`. -/
theorem run_one {oracle : Oracle} {sp : UInt64} {m : Memory} {i : Instr} {s s' : State} (c : Nat)
    (hwx : m.WxorX) (hF : Memory.Frame m s.mem) (hh : s.world.halted = false) (hv : i.valid = true)
    (hc : m.CodeAt s.regs.pc (bytes i)) (hsp : s.regs.x 31 = sp)
    (hx : exec (macos.trap oracle) i 4 s = some s') (hsp' : s'.regs.x 31 = s.regs.x 31) :
    Run oracle sp s c 1 s' := by
  obtain ⟨hL, hF'⟩ := leg_one hh hv (Sel.codeAt_frame hwx hF _ _ hc) hx hsp'
  exact ⟨hL.mono fun x hx => hx.trans hsp, hF'⟩

/-- `ret n` jumps to the address in `n`. -/
theorem run_ret {oracle : Oracle} {sp : UInt64} {m : Memory} {s : State} {n : Reg} (c : Nat)
    (hwx : m.WxorX) (hF : Memory.Frame m s.mem) (hh : s.world.halted = false)
    (hp : s.regs.pc % 4 = 0) (hc : m.CodeAt s.regs.pc (bytes (.ret n))) (hsp : s.regs.x 31 = sp)
    (hn : n ≠ 31) :
    Run oracle sp s c 1 (s.goto s.regs (s.regs.x n)) := by
  have hn' : ¬ n = 31#5 := hn
  exact run_one c hwx hF hh rfl hc hsp (by simp [exec, hp, Regs.getZ, hn']) (by simp [State.goto])

/-! ## The routine's code -/

/-- What a run of the routine at `a₀` relies on: the W^X memory `m` that the run starts from holds
the routine's code, resolved with the symbol map `symTab`, and satisfies `Sys`. -/
structure Ctx (symTab : String → Option UInt64) (m : Memory) (a₀ : UInt64) : Prop where
  wx : m.WxorX
  sys : Sys symTab m
  entry : Sel.SeqAt (A := arch) m ((sysFn {}).refAddr symTab a₀) a₀ (sysFn {}).entry
  blocks : ∀ l b, (sysFn {}).blocks[l]? = some b →
    Sel.SeqAt (A := arch) m ((sysFn {}).refAddr symTab a₀) (a₀ + UInt64.ofNat ((sysFn {}).labelOff l)) b

theorem labelOff_sys : (sysFn {}).labelOff 0 = 112 ∧ (sysFn {}).labelOff 1 = 160 ∧
    (sysFn {}).labelOff 2 = 236 := ⟨rfl, rfl, rfl⟩

theorem label_sys {symTab : String → Option UInt64} {a₀ : UInt64} {l : Nat} (hl : l ≤ 4) {T : UInt64}
    (h : (sysFn {}).refAddr symTab a₀ (.label l) = some T) : T = a₀ + UInt64.ofNat ((sysFn {}).labelOff l) := by
  rw [Sel.label_addr hl] at h; exact (Option.some.inj h).symm

/-- The routine's entry: the address `b` of `mp_mac_save` and `e` of `mp_mac_end`, and the
resolved instructions at `a₀`. -/
theorem Ctx.entryCode {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀) :
    ∃ b e imm₁ lo₁ imm₂ lo₂ c₃ c₄, symTab saveSym = some b ∧ SymReach a₀ imm₁ lo₁ b ∧
      symTab endSym = some e ∧ SymReach (a₀ + UInt64.ofNat 52) imm₂ lo₂ e ∧
      a₀ + UInt64.ofNat 80 + (sext c₃ <<< 2) = a₀ + 236 ∧ a₀ + UInt64.ofNat 104 + sext c₄ = a₀ + 112 ∧
      let is := [.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
        gotTail ++ [.addImm true true true 31 8 93 false, .bcond .eq c₃] ++ pickIs {} ++
        [.adr false 30 c₄, .ret 16]
      (∀ i ∈ is, i.valid = true) ∧ m.CodeAt a₀ (is.flatMap bytes) := by
  obtain ⟨is, hr, hv, hcd⟩ := code_of_seq hc.entry
  obtain ⟨b, e, imm₁, lo₁, imm₂, lo₂, c₃, c₄, T₂, T₀, hb, h1, he, h2, hT₂, h3, hT₀, h4, rfl⟩ :=
    res_entry hr
  rw [label_sys (by decide) hT₂] at h3; rw [label_sys (by decide) hT₀] at h4
  exact ⟨b, e, imm₁, lo₁, imm₂, lo₂, c₃, c₄, hb, h1, he, h2, h3, h4, hv, hcd⟩

theorem Ctx.blockCode {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀)
    (l : Nat) (hl : l < 4) :
    ∃ is, Asm.resolveAt arch ((sysFn {}).refAddr symTab a₀) (a₀ + UInt64.ofNat ((sysFn {}).labelOff l))
      ((sysFn {}).blocks[l]'(by simp [sysFn]; omega)) = some is ∧ (∀ i ∈ is, i.valid = true) ∧
      m.CodeAt (a₀ + UInt64.ofNat ((sysFn {}).labelOff l)) (is.flatMap bytes) :=
  code_of_seq (hc.blocks l _ (List.getElem?_eq_getElem _))

/-! ## Stretches of the run -/

theorem ofNat_add (a : UInt64) (x y : Nat) : a + UInt64.ofNat x + UInt64.ofNat y = a + UInt64.ofNat (x + y) :=
  add_add a x y

/-- The entry of the routine at `a₀` for `write` or `read`, up to the call of the model function
`n` through `ret x16`, after which `x30` holds the address of block 0. The saved registers are in
`mp_mac_save` at `b`, and no other byte and no register outside the scratch registers changes. -/
theorem run_entry {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp : UInt64}
    {s : State} {n : Nat} (hc : Ctx symTab m a₀) (hF : Memory.Frame m s.mem) (hh : s.world.halted = false)
    (hp : s.regs.pc = a₀) (ha : a₀ % 4 = 0) (hsp : s.regs.x 31 = sp)
    (hn : (n = 0 ∧ s.regs.x 8 = 64) ∨ (n = 1 ∧ s.regs.x 8 = 63)) (c : Nat) :
    ∃ b u, symTab saveSym = some b ∧ Run oracle sp s c 28 u ∧ u.regs.pc = libAddr n ∧
      u.regs.x 30 = a₀ + 112 ∧
      (∀ k, k ≠ 9 → k ≠ 15 → k ≠ 16 → k ≠ 17 → k ≠ 30 → u.regs.x k = s.regs.x k) ∧
      u.world = s.world ∧ (∀ y, (∀ i < saveSize, y ≠ b + UInt64.ofNat i) → u.mem.bytes y = s.mem.bytes y) ∧
      ∀ p ∈ savePs, sv u.mem b p.2 = s.regs.x p.1 := by
  obtain ⟨b, e, imm₁, lo₁, imm₂, lo₂, c₃, c₄, hb, h1, he, h2, -, h4, hv, hcd⟩ := hc.entryCode
  subst hp
  obtain ⟨s₁, hg₁, hp₁, hfl₁, hx₁, hw₁, hF₁, hb₁, hsv₁⟩ :=
    go_entry (oracle := oracle) hh ha h1 h2 ((hc.sys.frame hF).2.2.2 b hb)
  have h8 : s.regs.x 8#5 ≠ 93 := by
    rcases hn with ⟨-, h⟩ | ⟨-, h⟩ <;> exact fun e => absurd (h.symm.trans e) (by decide)
  have hh₁ : s₁.world.halted = false := by rw [hw₁]; exact hh
  have hp₁' : s₁.regs.pc % 4 = 0 := by rw [hp₁]; exact pc_add _ _ ha (by decide)
  let s₂ := s₁.goto s₁.regs (s₁.regs.pc + 4)
  have hx₂ : exec (macos.trap oracle) (.bcond .eq c₃) 4 s₁ = some s₂ := by
    simp [exec, hp₁', Cond.holds, hfl₁, subs_z, h8, s₂]
  obtain ⟨u₁, hg₃, hm₃, hw₃, hp₃, h16₃, h30₃, hk₃⟩ := go_pick (oracle := oracle) (u := s₂) hh₁
    (by simp [s₂, State.goto]; exact pc_add _ _ hp₁' (by decide)) (by simp [s₂, State.goto, hx₁])
    ((hc.sys.2.1 e he).frame (hF.trans hF₁)) (by simpa [s₂, State.goto, hx₁] using hn)
    (c := c₄) (T₀ := s.regs.pc + 112)
    (by simp only [s₂, State.goto, hp₁]; rw [← h4]; simp only [UInt64.add_assoc];
        rw [← UInt64.add_assoc 4, ← UInt64.add_assoc 80]; rfl)
  have e : [.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
      gotTail ++ [.addImm true true true 31 8 93 false, .bcond .eq c₃] ++ pickIs {} ++
      [.adr false 30 c₄, .ret 16] =
      ([.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
        gotTail ++ [.addImm true true true 31 8 93 false] ++ (.bcond .eq c₃ :: (pickIs {} ++
        [.adr false 30 c₄]))) ++ [.ret 16] := by simp
  rw [e] at hv hcd
  have hg : go oracle ([.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
      gotTail ++ [.addImm true true true 31 8 93 false] ++ (.bcond .eq c₃ :: (pickIs {} ++
        [.adr false 30 c₄]))) s = some u₁ := by
    rw [go_append, hg₁, Option.bind_some, go_cons hh₁ hx₂ rfl rfl, hg₃]
  obtain ⟨hc₁, hc₂⟩ := code_split hcd
  obtain ⟨hR₁, hpu⟩ := run_go c hc.wx hF (fun i hi => hv i (List.mem_append_left _ hi)) hc₁ hsp hg
  have hl : List.length (α := Instr) ([.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
      gotTail ++ [.addImm true true true 31 8 93 false] ++ (.bcond .eq c₃ :: (pickIs {} ++
        [.adr false 30 c₄]))) = 27 := rfl
  rw [hl] at hR₁ hpu hc₂
  have hR₂ := run_ret (oracle := oracle) (n := 16) (c + 27) hc.wx (hF.trans hR₁.2) (by rw [hw₃]; exact hh₁)
    (by rw [hpu]; exact pc_add _ _ ha (by decide)) (by rw [hpu]; simpa using hc₂)
    (hR₁.1.all _ (Nat.le_refl _) _ hR₁.1.run) (by decide)
  refine ⟨b, _, hb, hR₁.trans hR₂, by simp only [State.goto]; exact h16₃,
    by simp only [State.goto]; exact h30₃,
    fun k k9 k15 k16 k17 k30 => ?_, by simp [State.goto, hw₃, s₂, hw₁], fun y hy => ?_, fun p hp => ?_⟩
  · simp only [State.goto]
    have k9' : ¬ k = 9#5 := k9
    have k16' : ¬ k = 16#5 := k16
    rw [hk₃ k k15 k16 k17 k30]; simp [s₂, State.goto, hx₁, k9', k16']
  · simp only [State.goto]; rw [hm₃]; exact hb₁ y hy
  · simp only [State.goto]; rw [hm₃]; exact hsv₁ p hp

set_option maxRecDepth 4000 in
theorem fileIo_valid {n : Nat} {nr : BitVec 16} (hn : (n = 0 ∧ nr = 64) ∨ (n = 1 ∧ nr = 63)) :
    ∀ i ∈ alignPre ((fileIoBody n nr).length + 2) ++ fileIoBody n nr ++ [Instr.ret 30], i.valid = true := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- `write` or `read` from its first instruction up to its return to the address in `x30`, as
`go_fileIo` describes it. -/
theorem run_fileIo {oracle : Oracle} {m : Memory} {sp : UInt64} {u : State} {n : Nat} {nr : BitVec 16}
    (hwx : m.WxorX) (hL : m.CodeAt libBase libPage.bytes) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.pc = libAddr n) (hsp : u.regs.x 31 = sp)
    (hsp16 : sp % 16 = 0) (hn : (n = 0 ∧ nr = 64) ∨ (n = 1 ∧ nr = 63))
    {v : UInt64} {mem' : Memory} {w' : World}
    (htr : ∀ u₁ : State, u₁.mem = u.mem → u₁.world = u.world →
      u₁.regs.x 0 = u.regs.x 0 → u₁.regs.x 1 = u.regs.x 1 → u₁.regs.x 2 = u.regs.x 2 →
      u₁.regs.x 8 = UInt64.ofNat nr.toNat → macos.trap oracle u₁ = some ⟨u₁.regs.set 0 v, mem', w'⟩)
    (hw' : w'.halted = false)
    (hE : ∀ i : Nat, i < 4 → mem'.readable (errnoAddr + UInt64.ofNat i) = true ∧
      mem'.writable (errnoAddr + UInt64.ofNat i) = true) (c : Nat) :
    ∃ u', Run oracle sp u c 32 u' ∧ u'.world = w' ∧ u'.regs.pc = u.regs.x 30 ∧
      u'.regs.x 0 = (if 2 ^ 64 - 4095 ≤ v.toNat then -1 else v) ∧
      mem'.writeWord errnoAddr 4 (if 2 ^ 64 - 4095 ≤ v.toNat then 0 - v
        else decodeLE (Sel.bytesFrom mem' errnoAddr 4)) = some u'.mem ∧
      ∀ k, k ≠ 0 → ¬ Clob k → u'.regs.x k = u.regs.x k := by
  have hn2 : n < 2 := by omega
  obtain ⟨u₁, hg, hw₁, hp₁, h0₁, hm₁, hk₁⟩ := go_fileIo (oracle := oracle) hn2 nr hh hp
    (show u.regs.x 31 % 16 = 0 by rw [hsp]; exact hsp16)
    htr hw' hE ((fileIoBody n nr).length + 2)
  have hv := fileIo_valid hn
  obtain ⟨hc₁, hc₂⟩ := code_split (hp ▸ fileIo_code hL hn)
  obtain ⟨hR₁, hpu⟩ := run_go c hwx hF (fun i hi => hv i (List.mem_append_left _ hi)) hc₁ hsp hg
  have hl : (alignPre ((fileIoBody n nr).length + 2) ++ fileIoBody n nr).length = 31 := by
    rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [hl] at hR₁ hpu hc₂
  have h30 : u₁.regs.x 30 = u.regs.x 30 := hk₁ 30 (by decide) (by simp [Clob])
  have hR₂ := run_ret (oracle := oracle) (n := 30) (c + 31) hwx (hF.trans hR₁.2) (by rw [hw₁]; exact hw')
    (by rw [hpu, hp]; rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide) (by rw [hpu]; simpa using hc₂)
    (hR₁.1.all _ (Nat.le_refl _) _ hR₁.1.run) (by decide)
  refine ⟨_, hR₁.trans hR₂, hw₁, by simp only [State.goto]; exact h30, h0₁, hm₁, fun k h0 hk => hk₁ k h0 hk⟩

/-- The load of GOT slot `k` of `_exit` or `__error` and `adr x30`. -/
theorem go_slot {oracle : Oracle} {u : State} {G : UInt64} {c : BitVec 21} {k : Nat} (hk : k = 2 ∨ k = 3)
    (hh : u.world.halted = false) (hp : u.regs.pc % 4 = 0) (h16 : u.regs.x 16 = G)
    (hG : Fixed u.mem G gotBytes) :
    go oracle [slot {} k, .adr false 30 c] u =
      some (u.goto ((u.regs.set 16 (libAddr k)).set 30 (u.regs.pc + 4 + sext c)) (u.regs.pc + 8)) := by
  have h16' : u.regs.x 16#5 = G := h16
  rcases hk with rfl | rfl
  · have hrd : u.mem.readWord (G + 2 * UInt64.ofNat Size.x.bytes) Size.x.bytes = some (libAddr 2) :=
      readWord_got hG (n := 2) (by omega)
    simp [slot, go, exec, hh, hp, pc_add, State.goto, Regs.setZ, UInt64.add_assoc, Addr.ea, Addr.aligned,
      Addr.base, h16', hrd] <;> rfl
  · have hrd : u.mem.readWord (G + 3 * UInt64.ofNat Size.x.bytes) Size.x.bytes = some (libAddr 3) :=
      readWord_got hG (n := 3) (by omega)
    simp [slot, go, exec, hh, hp, pc_add, State.goto, Regs.setZ, UInt64.add_assoc, Addr.ea, Addr.aligned,
      Addr.base, h16', hrd] <;> rfl

theorem sym_sys {symTab : String → Option UInt64} {a₀ b b' : UInt64} {x : String} (hb : symTab x = some b)
    (h : (sysFn {}).refAddr symTab a₀ (.sym x) = some b') : b' = b :=
  Option.some.inj (h.symm.trans hb)

/-- Block 0 of the routine, where `write` or `read` returns, up to the call of `__error`: the
result goes to word 11 of `mp_mac_save`, and `x30` gets the address of block 1. -/
theorem run_block0 {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp b : UInt64}
    {u : State} (hc : Ctx symTab m a₀) (hb : symTab saveSym = some b) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.pc = a₀ + 112) (ha : a₀ % 4 = 0)
    (hsp : u.regs.x 31 = sp) (c : Nat) :
    ∃ u', Run oracle sp u c 12 u' ∧ u'.regs.pc = libAddr 3 ∧ u'.regs.x 30 = a₀ + 160 ∧
      (∀ k, k ≠ 9 → k ≠ 16 → k ≠ 30 → u'.regs.x k = u.regs.x k) ∧ u'.world = u.world ∧
      (∀ y, (∀ i < saveSize, y ≠ b + UInt64.ofNat i) → u'.mem.bytes y = u.mem.bytes y) ∧
      (∀ k < 11, sv u'.mem b k = sv u.mem b k) ∧ sv u'.mem b 11 = u.regs.x 0 := by
  obtain ⟨is, hr, hv, hcd⟩ := hc.blockCode 0 (by decide)
  obtain ⟨b', e, imm₁, lo₁, imm₂, lo₂, c₀, T, hb', h1, he, h2, hT, hcT, rfl⟩ := res_block0 hr
  cases sym_sys hb hb'
  have he' : symTab endSym = some e := he
  rw [label_sys (by decide) hT] at hcT
  simp only [labelOff_sys, show UInt64.ofNat 112 = 112 from rfl, show UInt64.ofNat 160 = 160 from rfl,
    ← hp] at h1 h2 hcT hcd
  have hp4 : u.regs.pc % 4 = 0 := by rw [hp]; exact pc_add _ _ ha (by decide)
  have hS := (hc.sys.frame hF).2.2.2 b hb
  let u₁ := u.goto (u.regs.set 9 b) (u.regs.pc + 8)
  obtain ⟨u₂, hg₂, hr₂, hw₂, hF₂, hb₂, hsv₂, hps₂⟩ := go_saves (oracle := oracle) [(0, 11)] u₁ hh
    (by simp [u₁, State.goto]; exact pc_add _ _ hp4 (by decide)) (by simp [u₁, State.goto]) hS
    (by simp) (by simp)
  have hp₂ : u₂.regs.pc = u.regs.pc + UInt64.ofNat 12 := by
    rw [hr₂]; simp [u₁, State.goto, UInt64.add_assoc]
  have hh₂ : u₂.world.halted = false := by rw [hw₂]; exact hh
  have hp₂' : u₂.regs.pc % 4 = 0 := by rw [hp₂]; exact pc_add _ _ hp4 (by decide)
  let u₃ := u₂.goto (u₂.regs.set 16 e) (u₂.regs.pc + 8)
  have hp₃ : u₃.regs.pc % 4 = 0 := by simp [u₃, State.goto]; exact pc_add _ _ hp₂' (by decide)
  let u₄ := u₃.goto (u₃.regs.set 16 (gotAt (u₃.regs.x 16))) (u₃.regs.pc + 16)
  have hg : go oracle (.adr true 9 imm₁ :: lo12I 9 lo₁ :: ([.str .x 0 (saveAt 11)] ++ (.adr true 16 imm₂ ::
      lo12I 16 lo₂ :: (gotTail ++ [slot {} 3, .adr false 30 c₀])))) u =
      some (u₄.goto ((u₄.regs.set 16 (libAddr 3)).set 30 (u₄.regs.pc + 4 + sext c₀)) (u₄.regs.pc + 8)) := by
    rw [go_symAddr (by decide) hh hp4 h1, go_append]
    rw [show [Instr.str .x 0 (saveAt 11)] = [((0 : Reg), 11)].map fun p => .str .x p.1 (saveAt p.2) from rfl,
      hg₂, Option.bind_some, go_symAddr (by decide) hh₂ hp₂' (by rw [hp₂]; exact h2), go_append,
      go_gotTail (s := u₃) hh₂ hp₃, Option.bind_some]
    exact go_slot (Or.inr rfl) hh₂ (by simp [State.goto]; exact pc_add _ _ hp₃ (by decide))
      (by simp [u₃, State.goto]) ((hc.sys.2.1 e he').frame (hF.trans hF₂))
  have e : [.adr true 9 imm₁, lo12I 9 lo₁, .str .x 0 (saveAt 11), .adr true 16 imm₂, lo12I 16 lo₂] ++
      gotTail ++ [slot {} 3, .adr false 30 c₀, .ret 16] = (.adr true 9 imm₁ :: lo12I 9 lo₁ ::
      ([.str .x 0 (saveAt 11)] ++ (.adr true 16 imm₂ :: lo12I 16 lo₂ :: (gotTail ++
        [slot {} 3, .adr false 30 c₀])))) ++ [.ret 16] := by simp
  rw [e] at hv hcd
  obtain ⟨hc₁, hc₂⟩ := code_split hcd
  obtain ⟨hR₁, hpu⟩ := run_go c hc.wx hF (fun i hi => hv i (List.mem_append_left _ hi)) hc₁ hsp hg
  have hl : List.length (α := Instr) (.adr true 9 imm₁ :: lo12I 9 lo₁ :: ([.str .x 0 (saveAt 11)] ++
      (.adr true 16 imm₂ :: lo12I 16 lo₂ :: (gotTail ++ [slot {} 3, .adr false 30 c₀])))) = 11 := rfl
  rw [hl] at hR₁ hpu hc₂
  have hR₂ := run_ret (oracle := oracle) (n := 16) (c + 11) hc.wx (hF.trans hR₁.2) (by simpa [State.goto, u₄, u₃] using hh₂)
    (by rw [hpu]; exact pc_add _ _ hp4 (by decide)) (by rw [hpu]; simpa using hc₂)
    (hR₁.1.all _ (Nat.le_refl _) _ hR₁.1.run) (by decide)
  have hx₂ : ∀ k, u₂.regs.x k = if k = 9 then b else u.regs.x k := fun k => by
    rw [hr₂]; simp [u₁, State.goto]
  refine ⟨_, hR₁.trans hR₂, by simp [State.goto], ?_, fun k k9 k16 k30 => ?_,
    by simp [State.goto, u₄, u₃, hw₂, u₁], fun y hy => by simpa [State.goto, u₄, u₃, u₁] using hb₂ y hy,
    fun k hk => by simpa [State.goto, u₄, u₃, u₁] using hsv₂ k (by omega) (by simp; omega), ?_⟩
  · simp only [State.goto, u₄, u₃, Regs.set_x, ite_true]
    rw [← hcT, hp₂]; simp only [UInt64.add_assoc]
    rw [← UInt64.add_assoc 16, ← UInt64.add_assoc 8, ← UInt64.add_assoc (UInt64.ofNat 12)]; rfl
  · have k9' : ¬ k = 9#5 := k9
    have k16' : ¬ k = 16#5 := k16
    have k30' : ¬ k = 30#5 := k30
    simp [State.goto, u₄, u₃, k16', k30', hx₂, k9']
  · simpa [State.goto, u₄, u₃, u₁, Regs.getZ] using hps₂ (0, 11) (by simp)

set_option maxRecDepth 4000 in
theorem error_valid : ∀ i ∈ errorBody ++ [Instr.ret 30], i.valid = true := by decide

/-- `__error` from its first instruction up to its return to the address in `x30`. -/
theorem run_error {oracle : Oracle} {m : Memory} {sp : UInt64} {u : State}
    (hwx : m.WxorX) (hL : m.CodeAt libBase libPage.bytes) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.pc = libAddr 3) (hsp : u.regs.x 31 = sp) (c : Nat) :
    ∃ u', Run oracle sp u c 20 u' ∧ u'.mem = u.mem ∧ u'.world = u.world ∧ u'.regs.pc = u.regs.x 30 ∧
      u'.regs.x 0 = errnoAddr ∧ ∀ k, k ≠ 0 → ¬ Clob k → u'.regs.x k = u.regs.x k := by
  obtain ⟨u₁, hg, hm₁, hw₁, hp₁, h0₁, hk₁⟩ := go_error (oracle := oracle) hh hp
  obtain ⟨hc₁, hc₂⟩ := code_split (hp ▸ error_code hL)
  obtain ⟨hR₁, hpu⟩ := run_go c hwx hF (fun i hi => error_valid i (List.mem_append_left _ hi)) hc₁ hsp hg
  have hl : errorBody.length = 19 := rfl
  rw [hl] at hR₁ hpu hc₂
  have h30 : u₁.regs.x 30 = u.regs.x 30 := hk₁ 30 (by decide) (by simp [Clob])
  have hR₂ := run_ret (oracle := oracle) (n := 30) (c + 19) hwx (hF.trans hR₁.2) (by rw [hw₁]; exact hh)
    (by rw [hpu, hp]; decide) (by rw [hpu]; simpa using hc₂) (hR₁.1.all _ (Nat.le_refl _) _ hR₁.1.run)
    (by decide)
  exact ⟨_, hR₁.trans hR₂, hm₁, hw₁, by simp only [State.goto]; exact h30, h0₁, hk₁⟩

/-- `cmn x, #1` sets the zero flag exactly for `-1`. -/
theorem cmn1_z (a : UInt64) : (addSub true false a 1).2.z = (a == -1) := by
  simp [addSub, addWithCarry]
  have := a.toNat_lt
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, ← UInt64.toNat_inj]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; simp; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp at h ⊢; omega

/-- The load of `errno` from the address in `x0` into `x1`, negated. -/
theorem go_errno {oracle : Oracle} {u : State} (hh : u.world.halted = false) (hp : u.regs.pc % 4 = 0)
    (h0 : u.regs.x 0 = errnoAddr)
    (hE : ∀ i : Nat, i < 4 → u.mem.readable (errnoAddr + UInt64.ofNat i) = true) :
    ∃ u', go oracle (errnoIs {}) u = some u' ∧ u'.mem = u.mem ∧ u'.world = u.world ∧
      u'.regs.pc = u.regs.pc + 8 ∧ u'.regs.x 1 = 0 - decodeLE (Sel.bytesFrom u.mem errnoAddr 4) ∧
      ∀ k, k ≠ 1 → u'.regs.x k = u.regs.x k := by
  have h0' : u.regs.x 0#5 = errnoAddr := h0
  have hr := Sel.read_eq u.mem 4 errnoAddr hE
  simp [errnoIs, go, exec, hh, hp, pc_add, State.goto, Regs.setZ, UInt64.add_assoc, Addr.ea, Addr.aligned,
    Addr.base, h0', Memory.readWord, hr, Size.bytes, addSub_sub]
  exact fun k hk => by simp [hk]

/-- The choice of the result: the word 11 of `mp_mac_save` at the address in `x9`, unless it is
`-1`, in which case `x1`. -/
theorem go_res {oracle : Oracle} {u : State} {b : UInt64} (hh : u.world.halted = false)
    (hp : u.regs.pc % 4 = 0) (h9 : u.regs.x 9 = b) (hS : SaveAt u.mem b) :
    ∃ u', go oracle [.ldr .x 0 (saveAt 11), .addImm true false true 31 0 1 false, .csel .csel true 0 1 0 .eq] u =
      some u' ∧ u'.mem = u.mem ∧ u'.world = u.world ∧ u'.regs.pc = u.regs.pc + 12 ∧
      u'.regs.x 0 = (if sv u.mem b 11 = -1 then u.regs.x 1 else sv u.mem b 11) ∧
      ∀ k, k ≠ 0 → u'.regs.x k = u.regs.x k := by
  have hrd : u.mem.readWord (b + 88) 8 = some (sv u.mem b 11) := readWord_save hS (k := 11) (by omega)
  have h9' : u.regs.x 9#5 = b := h9
  simp [go, exec, hh, hp, pc_add, State.goto, Regs.setZ, UInt64.add_assoc, Addr.aligned, saveAt, Addr.base,
    Addr.ea, h9', hrd, Cond.holds, cmn1_z, bin, Size.bytes, CselOp.eval]
  exact ⟨by split <;> rfl, fun k hk => by simp [hk]⟩

set_option maxRecDepth 4000 in
theorem savePs_mem (k : Reg) : k ∈ savePs.map Prod.fst ↔
    k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 30 := by
  simp [savePs]

/-- Block 1 of the routine, where `__error` returns with the address of `errno` in `x0`, up to
its return: `x0` gets the Linux result word, the saved registers come back from `mp_mac_save`,
and `ret x30` jumps to the address saved in word 10. -/
theorem run_block1 {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp b : UInt64}
    {u : State} (hc : Ctx symTab m a₀) (hb : symTab saveSym = some b) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.pc = a₀ + 160) (ha : a₀ % 4 = 0)
    (hsp : u.regs.x 31 = sp) (h0 : u.regs.x 0 = errnoAddr) (c : Nat) :
    ∃ u', Run oracle sp u c 19 u' ∧ u'.mem = u.mem ∧ u'.world = u.world ∧ u'.regs.pc = sv u.mem b 10 ∧
      u'.regs.x 0 = (if sv u.mem b 11 = -1 then 0 - decodeLE (Sel.bytesFrom u.mem errnoAddr 4)
        else sv u.mem b 11) ∧
      (∀ p ∈ savePs, u'.regs.x p.1 = sv u.mem b p.2) ∧
      ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 9 → k ∉ savePs.map Prod.fst → u'.regs.x k = u.regs.x k := by
  obtain ⟨is, hr, hv, hcd⟩ := hc.blockCode 1 (by decide)
  obtain ⟨b', imm, lo, hb', hR, rfl⟩ := res_block1 hr
  cases sym_sys hb hb'
  simp only [labelOff_sys, show UInt64.ofNat 160 = 160 from rfl, ← hp] at hR hcd
  have hp4 : u.regs.pc % 4 = 0 := by rw [hp]; exact pc_add _ _ ha (by decide)
  have hSys := hc.sys.frame hF
  have hS := hSys.2.2.2 b hb
  obtain ⟨u₁, hg₁, hm₁, hw₁, hp₁, h1₁, hk₁⟩ := go_errno (oracle := oracle) hh hp4 h0 fun i hi => (hSys.2.2.1 i hi).1
  have hh₁ : u₁.world.halted = false := by rw [hw₁]; exact hh
  have hp₁' : u₁.regs.pc % 4 = 0 := by rw [hp₁]; exact pc_add _ _ hp4 (by decide)
  let u₂ := u₁.goto (u₁.regs.set 9 b) (u₁.regs.pc + 8)
  obtain ⟨u₃, hg₃, hm₃, hw₃, hp₃, h0₃, hk₃⟩ := go_res (oracle := oracle) (u := u₂) (b := b) hh₁
    (by simp [u₂, State.goto]; exact pc_add _ _ hp₁' (by decide)) (by simp [u₂, State.goto])
    (by simpa [u₂, State.goto, hm₁] using hS)
  obtain ⟨u₄, hg₄, hm₄, hw₄, hp₄, hps₄, hk₄⟩ := go_loads (oracle := oracle) savePs u₃ (by rw [hw₃]; exact hh₁)
    (by rw [hp₃]; simp [u₂, State.goto]; exact pc_add _ _ (pc_add _ _ hp₁' (by decide)) (by decide))
    (by rw [hk₃ 9 (by decide)]) (by rw [hm₃]; simpa [u₂, State.goto, hm₁] using hS)
    savePs_ok savePs_nodup.2
  have hg : go oracle (errnoIs {} ++ (.adr true 9 imm :: lo12I 9 lo :: ([.ldr .x 0 (saveAt 11),
      .addImm true false true 31 0 1 false, .csel .csel true 0 1 0 .eq] ++
      savePs.map fun p => .ldr .x p.1 (saveAt p.2)))) u = some u₄ := by
    rw [go_append, hg₁, Option.bind_some, go_symAddr (by decide) hh₁ hp₁' (by rw [hp₁]; exact hR),
      go_append, hg₃, Option.bind_some, hg₄]
  have e : errnoIs {} ++ [.adr true 9 imm, lo12I 9 lo] ++ restoreIs {} =
      (errnoIs {} ++ (.adr true 9 imm :: lo12I 9 lo :: ([.ldr .x 0 (saveAt 11),
        .addImm true false true 31 0 1 false, .csel .csel true 0 1 0 .eq] ++
        savePs.map fun p => .ldr .x p.1 (saveAt p.2)))) ++ [.ret 30] := by
    rw [restoreIs_eq]; simp
  rw [e] at hv hcd
  obtain ⟨hc₁, hc₂⟩ := code_split hcd
  obtain ⟨hR₁, hpu⟩ := run_go c hc.wx hF (fun i hi => hv i (List.mem_append_left _ hi)) hc₁ hsp hg
  have hl : List.length (α := Instr) (errnoIs {} ++ (.adr true 9 imm :: lo12I 9 lo ::
      ([.ldr .x 0 (saveAt 11), .addImm true false true 31 0 1 false, .csel .csel true 0 1 0 .eq] ++
      savePs.map fun p => .ldr .x p.1 (saveAt p.2)))) = 18 := rfl
  rw [hl] at hR₁ hpu hc₂
  have hR₂ := run_ret (oracle := oracle) (n := 30) (c + 18) hc.wx (hF.trans hR₁.2)
    (by rw [hw₄, hw₃]; exact hh₁) (by rw [hpu]; exact pc_add _ _ hp4 (by decide))
    (by rw [hpu]; simpa using hc₂) (hR₁.1.all _ (Nat.le_refl _) _ hR₁.1.run) (by decide)
  have hmem : u₄.mem = u.mem := by rw [hm₄, hm₃]; exact hm₁
  refine ⟨_, hR₁.trans hR₂, hmem, by simp [State.goto, hw₄, hw₃, u₂, hw₁], ?_, ?_, fun p hp => ?_,
    fun k k0 k1 k9 ks => ?_⟩
  · simp only [State.goto]; rw [hps₄ (30, 10) (by decide), hm₃]; simp [u₂, State.goto, hm₁]
  · simp only [State.goto]
    rw [hk₄ 0 (by decide), h0₃]; simp [u₂, State.goto, hm₁]; rw [show u₁.regs.x 1#5 = _ from h1₁]; simp
  · simp only [State.goto]; rw [hps₄ p hp, hm₃]; simp [u₂, State.goto, hm₁]
  · have k9' : ¬ k = 9#5 := k9
    simp only [State.goto]
    rw [hk₄ k ks, hk₃ k k0]; simp [u₂, State.goto, k9', hk₁ k k1]

/-- The registers `x18` to `x29`, which neither the routine nor the model code writes. -/
def Far (k : Reg) : Prop := 18 ≤ k.toNat ∧ k.toNat ≤ 29

theorem Far.ne {k : Reg} (h : Far k) : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 9 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 30 ∧
    ¬ Clob k ∧ k ∉ savePs.map Prod.fst := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hc => by simp [Clob] at hc; omega, fun hm => ?_⟩
  all_goals try (rintro rfl; simp at h1 h2)
  rcases (savePs_mem k).mp hm with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp at h1 h2

theorem savePs_lt : ∀ p ∈ savePs, p.2 < 11 := by decide

/-- The bytes of `errno` survive a change of bytes of the save region only. -/
theorem errno_bytes {m m' : Memory} {b : UInt64} (hS : SaveAt m b)
    (h : ∀ y, (∀ i < saveSize, y ≠ b + UInt64.ofNat i) → m'.bytes y = m.bytes y) :
    Sel.bytesFrom m' errnoAddr 4 = Sel.bytesFrom m errnoAddr 4 :=
  Sel.bytesFrom_congr m m' 4 _ fun _ hi => h _ fun _ hj => errno_ne hS.1 hS.2.1 hi hj

/-- The routine from block 0, where `write` or `read` returns, to its return: blocks 0 and 1 and
`__error`. -/
theorem run_tail {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp b : UInt64}
    {u : State} (hc : Ctx symTab m a₀) (hb : symTab saveSym = some b) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.pc = a₀ + 112) (ha : a₀ % 4 = 0)
    (hsp : u.regs.x 31 = sp) (c : Nat) :
    ∃ u', Run oracle sp u c 51 u' ∧ u'.world = u.world ∧ u'.regs.pc = sv u.mem b 10 ∧
      u'.regs.x 0 = (if u.regs.x 0 = -1 then 0 - decodeLE (Sel.bytesFrom u.mem errnoAddr 4)
        else u.regs.x 0) ∧
      (∀ p ∈ savePs, u'.regs.x p.1 = sv u.mem b p.2) ∧ (∀ k, Far k → u'.regs.x k = u.regs.x k) ∧
      ∀ y, (∀ i < saveSize, y ≠ b + UInt64.ofNat i) → u'.mem.bytes y = u.mem.bytes y := by
  have hS := ((hc.sys.frame hF).2.2.2 b hb)
  obtain ⟨u₁, hR₁, hp₁, h30₁, hk₁, hw₁, hb₁, hsv₁, h11₁⟩ := run_block0 (oracle := oracle) (c := c) hc hb hF hh hp ha hsp
  have hsp₁ := hR₁.1.all _ (Nat.le_refl _) _ hR₁.1.run
  obtain ⟨u₂, hR₂, hm₂, hw₂, hp₂, h0₂, hk₂⟩ := run_error (oracle := oracle) (c := c + 12) hc.wx hc.sys.1.1
    (hF.trans hR₁.2) (by rw [hw₁]; exact hh) hp₁ hsp₁
  obtain ⟨u₃, hR₃, hm₃, hw₃, hp₃, h0₃, hps₃, hk₃⟩ := run_block1 (oracle := oracle) (c := c + 12 + 20) hc hb
    (hF.trans (hR₁.2.trans hR₂.2)) (by rw [hw₂, hw₁]; exact hh) (by rw [hp₂, h30₁]) ha
    (hR₂.1.all _ (Nat.le_refl _) _ hR₂.1.run) h0₂
  have hsv : ∀ p ∈ savePs, sv u₂.mem b p.2 = sv u.mem b p.2 := fun p hp => by
    rw [hm₂]; exact hsv₁ _ (savePs_lt p hp)
  refine ⟨u₃, hR₁.trans (hR₂.trans hR₃), by rw [hw₃, hw₂, hw₁], ?_, ?_, fun p hp => ?_, fun k hk => ?_,
    fun y hy => by rw [hm₃, hm₂]; exact hb₁ y hy⟩
  · rw [hp₃]; exact hsv (30, 10) (by decide)
  · rw [h0₃, hm₂, h11₁, errno_bytes hS hb₁]
  · rw [hps₃ p hp]; exact hsv p hp
  · obtain ⟨k0, k1, k9, -, k16, -, k30, kc, ks⟩ := hk.ne
    rw [hk₃ k k0 k1 k9 ks, hk₂ k k0 kc, hk₁ k k9 k16 k30]

/-! ## The system call and its result -/

/-- A system call of the model depends on memory, the world, `x0` to `x2` and `x8` only. -/
theorem trap_congr {oracle : Oracle} {u u' : State} {v : UInt64} {M : Memory} {w : World}
    (h : macos.trap oracle u = some ⟨u.regs.set 0 v, M, w⟩) (hm : u'.mem = u.mem) (hw : u'.world = u.world)
    (hx : ∀ k : Reg, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 8 → u'.regs.x k = u.regs.x k) :
    macos.trap oracle u' = some ⟨u'.regs.set 0 v, M, w⟩ := by
  obtain ⟨M', h', hA⟩ := trap_agree (S := fun _ => False) h hw hx (by rw [hm]; exact Agree.refl _)
    fun _ _ h => h
  rw [h', hA.eq]

/-- The four bytes a store of a word's low half writes read back as that half. -/
theorem write4_read {m m' : Memory} {a w : UInt64} (h : m.writeWord a 4 w = some m') :
    decodeLE (Sel.bytesFrom m' a 4) = UInt64.ofNat (w.toNat % 2 ^ 32) := by
  have hb := Sel.write_bytes_in _ _ _ _ (by simp [natBytes_length]) h
  rw [natBytes_length] at hb
  apply UInt64.toNat_inj.mp
  rw [hb, decodeLE_toNat _ (by simp [natBytes_length]), natOfBytes_natBytes]
  simp; omega

/-- The routine's result: with `-1` in place of an error word `v` and `-v` stored in `errno`, the
choice of block 1 gives `v` back. -/
theorem res_word {v E : UInt64} (hE : 2 ^ 64 - 4095 ≤ v.toNat → E = UInt64.ofNat ((0 - v).toNat % 2 ^ 32)) :
    (if (if 2 ^ 64 - 4095 ≤ v.toNat then -1 else v) = -1 then 0 - E
      else (if 2 ^ 64 - 4095 ≤ v.toNat then -1 else v)) = v := by
  by_cases h : 2 ^ 64 - 4095 ≤ v.toNat
  · simp only [h, ite_true, hE h]
    apply UInt64.toNat_inj.mp
    have := v.toNat_lt
    have hs : UInt64.size = 18446744073709551616 := rfl
    simp; simp only [hs] at *; omega
  · have hv : v ≠ -1 := by rintro rfl; exact h (by decide)
    simp [h, hv]

/-- A store of `errno`'s word keeps every byte outside it. -/
theorem errno_out {m m' : Memory} {w y : UInt64} (h : m.writeWord errnoAddr 4 w = some m')
    (hy : ∀ i < 4, y ≠ errnoAddr + UInt64.ofNat i) : m'.bytes y = m.bytes y :=
  Sel.write_bytes_out _ _ _ _ _ h fun i hi e => hy i (by simpa [natBytes_length] using hi) e.symm

/-- The routine for `write` or `read`, from its first instruction to its return, made after `bl`
from a state `t` whose system call is live. The model code makes the call from a memory that agrees
with `t`'s outside the bytes `S`, which hold `mp_mac_save` and `errno` and not the call's buffer. -/
theorem run_live {oracle : Oracle} {symTab : String → Option UInt64} {a₀ : UInt64} {t : State}
    {S : UInt64 → Prop} {v : UInt64} {mem' : Memory} {w' : World}
    (hc : Ctx symTab t.mem a₀) (hh : t.world.halted = false) (ha : a₀ % 4 = 0)
    (hsp16 : t.regs.x 31 % 16 = 0) (htr : macos.trap oracle t = some ⟨t.regs.set 0 v, mem', w'⟩)
    (hw' : w'.halted = false) (hSS : ∀ b, symTab saveSym = some b → ∀ i < saveSize, S (b + UInt64.ofNat i))
    (hSE : ∀ i < 4, S (errnoAddr + UInt64.ofNat i))
    (hbuf : ∀ i < (t.regs.x 2).toNat, ¬ S (t.regs.x 1 + UInt64.ofNat i)) (c : Nat) :
    ∃ u mem'', Run oracle (t.regs.x 31) (t.goto (t.regs.set 30 (t.regs.pc + 4)) a₀) c 111 u ∧
      u.regs.pc = t.regs.pc + 4 ∧ u.world = w' ∧ u.regs.x 0 = v ∧
      (∀ p ∈ savePs, p.1 ≠ 30 → u.regs.x p.1 = t.regs.x p.1) ∧ (∀ k, Far k → u.regs.x k = t.regs.x k) ∧
      Agree S mem' mem'' ∧ Memory.Frame mem'' u.mem ∧ ∀ y, ¬ S y → u.mem.bytes y = mem''.bytes y := by
  let s₀ := t.goto (t.regs.set 30 (t.regs.pc + 4)) a₀
  have hx₀ : ∀ k, k ≠ 30 → s₀.regs.x k = t.regs.x k := fun k hk => by
    have : ¬ k = 30#5 := hk
    simp [s₀, State.goto, this]
  obtain ⟨n, nr, hn, h8⟩ : ∃ (n : Nat) (nr : BitVec 16), ((n = 0 ∧ nr = 64) ∨ (n = 1 ∧ nr = 63)) ∧
      t.regs.x 8 = UInt64.ofNat nr.toNat := by
    rcases trap_live hh htr hw' with h | h
    · exact ⟨0, 64, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨1, 63, Or.inr ⟨rfl, rfl⟩, h⟩
  have h8₀ : s₀.regs.x 8 = t.regs.x 8 := hx₀ 8 (by decide)
  obtain ⟨b, u₁, hb, hR₁, hp₁, h30₁, hk₁, hw₁, hb₁, hsv₁⟩ := run_entry (oracle := oracle) (s := s₀) (n := n) (sp := t.regs.x 31) (c := c)
    hc (Memory.Frame.refl _) hh rfl ha (by simp [s₀, State.goto])
    (by rw [h8₀, h8]; rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  have hS := (hc.sys.2.2.2 b hb)
  have hx₁ : ∀ k : Reg, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 8 → u₁.regs.x k = t.regs.x k := by
    rintro k (rfl | rfl | rfl | rfl) <;> rw [hk₁ _ (by decide) (by decide) (by decide) (by decide) (by decide),
      hx₀ _ (by decide)]
  have hA : Agree S t.mem u₁.mem :=
    ⟨hR₁.2.1, hR₁.2.2.1, fun y hy => hb₁ y fun i hi e => hy (e ▸ hSS b hb i hi)⟩
  obtain ⟨mem'', htr₁, hA'⟩ := trap_agree htr hw₁ hx₁ hA hbuf
  have hFt := (macos.trap_respects oracle _ _ htr₁).1
  have hsp₁ := hR₁.1.all _ (Nat.le_refl _) _ hR₁.1.run
  obtain ⟨u₂, hR₂, hw₂, hp₂, h0₂, hm₂, hk₂⟩ := run_fileIo (oracle := oracle) (c := c + 28) hc.wx hc.sys.1.1 hR₁.2
    (by rw [hw₁]; exact hh) hp₁ hsp₁ hsp16 hn
    (fun u' hm hw h0 h1 h2 h8' => trap_congr htr₁ hm hw (by
      rintro k (rfl | rfl | rfl | rfl)
      · exact h0
      · exact h1
      · exact h2
      · exact h8'.trans ((hx₁ 8 (by simp)).trans h8).symm))
    hw' (hc.sys.frame (hR₁.2.trans hFt)).2.2.1
  obtain ⟨u₃, hR₃, hw₃, hp₃, h0₃, hps₃, hk₃, hb₃⟩ := run_tail (oracle := oracle) (c := c + 28 + 32) hc hb
    (hR₁.2.trans hR₂.2) (by rw [hw₂]; exact hw') (by rw [hp₂, h30₁]) ha
    (hR₂.1.all _ (Nat.le_refl _) _ hR₂.1.run)
  have hsave : ∀ k < 12, sv u₂.mem b k = sv u₁.mem b k := fun k hk => sv_congr fun i hi => by
    rw [errno_out hm₂ fun j hj e => errno_ne hS.1 hS.2.1 hj (by simp only [saveSize]; omega) e.symm]
    refine trap_bytes htr₁ fun j hj e => hbuf j (by rwa [hx₁ 2 (by simp)] at hj) ?_
    rw [← hx₁ 1 (by simp), e]; exact hSS b hb _ (by simp only [saveSize]; omega)
  refine ⟨u₃, mem'', hR₁.trans (hR₂.trans hR₃), ?_, by rw [hw₃, hw₂], ?_, fun p hp h30 => ?_,
    fun k hk => ?_, hA', (Memory.writeWord_frame hm₂).trans hR₃.2, fun y hy => ?_⟩
  · rw [hp₃, hsave 10 (by omega), hsv₁ (30, 10) (by decide)]; simp [s₀, State.goto]
  · rw [h0₃, h0₂, write4_read hm₂]; exact res_word fun h => by simp [h]
  · rw [hps₃ p hp, hsave _ (by have := savePs_lt p hp; omega), hsv₁ p hp, hx₀ _ h30]
  · obtain ⟨k0, -, k9, k15, k16, k17, k30, kc, -⟩ := hk.ne
    rw [hk₃ k hk, hk₂ k k0 kc, hk₁ k k9 k15 k16 k17 k30, hx₀ k k30]
  · rw [hb₃ y fun i hi e => hy (e ▸ hSS b hb i hi), errno_out hm₂ fun i hi e => hy (by rw [e]; exact hSE i hi)]

set_option maxRecDepth 4000 in
theorem exit_valid : ∀ i ∈ alignedIs [.mov .z true 8 93 0, .svc 0], i.valid = true := by decide

/-- The routine for `exit`, from its first instruction to the system call of `_exit`, made after
`bl` from a state `t` with `x8 = 93`. -/
theorem run_exit {oracle : Oracle} {symTab : String → Option UInt64} {a₀ : UInt64} {t : State}
    (hc : Ctx symTab t.mem a₀) (hh : t.world.halted = false) (ha : a₀ % 4 = 0)
    (hsp16 : t.regs.x 31 % 16 = 0) (h8 : t.regs.x 8 = 93) (c : Nat) :
    ∃ u, Run oracle (t.regs.x 31) (t.goto (t.regs.set 30 (t.regs.pc + 4)) a₀) c 29 u ∧
      u.world = (t.world.ask oracle ⟨"exit", [t.regs.x 0], [], []⟩ true).2 := by
  let s₀ := t.goto (t.regs.set 30 (t.regs.pc + 4)) a₀
  obtain ⟨b, e, imm₁, lo₁, imm₂, lo₂, c₃, c₄, hb, h1, he, h2, h3, -, hv, hcd⟩ := hc.entryCode
  obtain ⟨s₁, hg₁, hp₁, hfl₁, hx₁, hw₁, hF₁, -, -⟩ :=
    go_entry (oracle := oracle) (s := s₀) hh ha h1 h2 (hc.sys.2.2.2 b hb)
  have e₁ : [.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
      gotTail ++ [.addImm true true true 31 8 93 false, .bcond .eq c₃] ++ pickIs {} ++
      [.adr false 30 c₄, .ret 16] =
      ([.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
        gotTail ++ [.addImm true true true 31 8 93 false]) ++ (.bcond .eq c₃ :: (pickIs {} ++
        [.adr false 30 c₄, .ret 16])) := by simp
  rw [e₁] at hv hcd
  obtain ⟨hc₁, hc₂⟩ := code_split hcd
  obtain ⟨hR₁, hpu⟩ := run_go (sp := t.regs.x 31) (s := s₀) c hc.wx (Memory.Frame.refl _)
    (fun i hi => hv i (List.mem_append_left _ hi)) hc₁ (by simp [s₀, State.goto]) hg₁
  have hl : List.length (α := Instr) ([.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++
      [.adr true 16 imm₂, lo12I 16 lo₂] ++ gotTail ++ [.addImm true true true 31 8 93 false]) = 20 := rfl
  rw [hl] at hR₁ hpu hc₂
  have h93 : s₀.regs.x 8#5 = 93 := by simpa [s₀, State.goto] using h8
  have hh₁ : s₁.world.halted = false := by rw [hw₁]; exact hh
  have hp₁' : s₁.regs.pc = a₀ + 80 := hp₁
  have hp4₁ : (a₀ + 80) % 4 = 0 := pc_add _ _ ha (by decide)
  let s₂ := s₁.goto s₁.regs (a₀ + 236)
  have hx₂ : exec (macos.trap oracle) (.bcond .eq c₃) 4 s₁ = some s₂ := by
    simp [exec, hp4₁, Cond.holds, hfl₁, subs_z, h93, s₂, hp₁', ← h3]
  obtain ⟨hc₃, -⟩ := code_split (xs := [.bcond .eq c₃]) hc₂
  have hR₂ := run_one (c + 20) hc.wx hR₁.2 hh₁ (hv _ (by simp)) (by rw [hpu]; simpa [s₀, State.goto] using hc₃)
    (hR₁.1.all _ (Nat.le_refl _) _ hR₁.1.run) hx₂ (by simp [s₂, State.goto])
  obtain ⟨is, hr, hv₂, hcd₂⟩ := hc.blockCode 2 (by decide)
  obtain ⟨c₅, T, -, -, rfl⟩ := res_block2 hr
  simp only [labelOff_sys, show UInt64.ofNat 236 = 236 from rfl] at hcd₂
  have hp4₂ : s₂.regs.pc % 4 = 0 := by simp [s₂, State.goto]; exact pc_add _ _ ha (by decide)
  obtain ⟨hc₄, hc₅⟩ := code_split (xs := [slot {} 2, .adr false 30 c₅]) hcd₂
  obtain ⟨hR₃, hpu₃⟩ := run_go (c + 20 + 1) hc.wx (hR₁.2.trans hR₂.2)
    (fun i hi => hv₂ i (List.mem_append_left _ hi)) hc₄ (hR₂.1.all _ (Nat.le_refl _) _ hR₂.1.run)
    (go_slot (oracle := oracle) (u := s₂) (G := gotAt e) (Or.inl rfl) hh₁ hp4₂ (by simp [s₂, State.goto, hx₁])
      ((hc.sys.2.1 e he).frame hF₁))
  rw [show List.length (α := Instr) [slot {} 2, .adr false 30 c₅] = 2 from rfl] at hR₃ hpu₃ hc₅
  have hR₄ := run_ret (oracle := oracle) (n := 16) (c + 20 + 1 + 2) hc.wx (hR₁.2.trans (hR₂.2.trans hR₃.2))
    hh₁ (by rw [hpu₃]; exact pc_add _ _ hp4₂ (by decide)) (by rw [hpu₃]; simpa [s₂, State.goto] using hc₅)
    (hR₃.1.all _ (Nat.le_refl _) _ hR₃.1.run) (by decide)
  let s₃ := s₂.goto ((s₂.regs.set 16 (libAddr 2)).set 30 (s₂.regs.pc + 4 + sext c₅)) (s₂.regs.pc + 8)
  let u₄ := s₃.goto s₃.regs (s₃.regs.x 16)
  have hp₄ : u₄.regs.pc = libAddr 2 := by simp [u₄, s₃, State.goto]
  have hw₄ : u₄.world = t.world := by simp [u₄, s₃, State.goto, s₂, hw₁, s₀]
  have h0₄ : u₄.regs.x 0 = t.regs.x 0 := by simp [u₄, s₃, State.goto, s₂, hx₁, s₀]
  have hsp₄ := hR₄.1.all _ (Nat.le_refl _) _ hR₄.1.run
  obtain ⟨u, hg, hw⟩ := go_exit (oracle := oracle) (u := u₄) (by rw [hw₄]; exact hh) hp₄
    (show u₄.regs.x 31 % 16 = 0 by rw [hsp₄]; exact hsp16)
    (v := 0) (mem' := u₄.mem) (w' := (u₄.world.ask oracle ⟨"exit", [u₄.regs.x 0], [], []⟩ true).2)
    fun u₁ hm hw h0 h8' => by rw [trap_exit (show u₁.regs.x 8#5 = 93 from h8'), hm, hw, h0]
  obtain ⟨hR₅, -⟩ := run_go (c + 20 + 1 + 2 + 1) hc.wx (hR₁.2.trans (hR₂.2.trans (hR₃.2.trans hR₄.2)))
    exit_valid (by rw [hp₄]; exact exit_code hc.sys.1.1) hsp₄ hg
  exact ⟨u, hR₁.trans (hR₂.trans (hR₃.trans (hR₄.trans hR₅))), by rw [hw, hw₄, h0₄]⟩

/-! ## The platform is lawful -/

/-- A system call of the model that halts the world is `exit`. -/
theorem trap_halt {oracle : Oracle} {t : State} {r : Regs} {mem' : Memory} {w' : World}
    (hh : t.world.halted = false) (h : macos.trap oracle t = some ⟨r, mem', w'⟩) (hw : w'.halted = true) :
    t.regs.x 8 = 93 := by
  refine Classical.byContradiction fun h93 => ?_
  unfold Abi.trap at h
  split at h
  · rename_i c nr hc
    have hnr : nr = false := by
      have : (if t.regs.x 8 = 93 then _ else _) = some (c, nr) := hc
      simp only [h93, ite_false] at this
      split at this
      · obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.mp this; cases he; rfl
      · split at this
        · cases this; rfl
        · cases this
    obtain ⟨m, -, he⟩ := Option.map_eq_some_iff.mp h
    have := congrArg MState.world he
    simp [hnr, World.ask, hh] at this
    rw [← this] at hw; cases hw
  · cases h

theorem wa16 {lo j : Nat} (h1 : lo % 16 = 0) (h2 : j % 2 = 0) : wa lo j % 16 = 0 := by
  unfold Sel.wa; apply UInt64.toNat_inj.mp; simp; omega

/-- The register `r` is a system-call register, one the routine saves other than `x30`, or one
of `x18` to `x29`. -/
def locOk (r : Reg) : Bool :=
  decide (r ∈ ([8, 0, 1, 2] : List Reg)) || (decide (r ∈ savePs.map Prod.fst) && r != 30) ||
    (decide (18 ≤ r.toNat) && decide (r.toNat ≤ 29))

set_option maxRecDepth 20000 in
theorem locOk_loc : ∀ k < 11, ∀ x < 24, x < k + 14 → locOk (RegAlloc.A64Reg.loc k x) = true := by
  decide

/-- The register of a location outside the system-call registers is one that the routine saves,
or one of `x19` to `x28`. -/
theorem loc_cases {k c x : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (hx : x < k + c)
    (hs : RegAlloc.A64Reg.loc k x ∉ ([8, 0, 1, 2, 0] : List Reg)) :
    (RegAlloc.A64Reg.loc k x ∈ savePs.map Prod.fst ∧ RegAlloc.A64Reg.loc k x ≠ 30) ∨
      Far (RegAlloc.A64Reg.loc k x) := by
  have h := locOk_loc k (by omega) x (by omega) (by omega)
  simp only [locOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with (h | h) | h
  · exfalso; apply hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h <;> simp [h]
  · exact Or.inl h
  · exact Or.inr h

open RegAlloc.A64Reg in
/-- `bl mp_mac_sys` runs as `Sel.Ops.SysCall` requires of the register selector on `plat`. -/
theorem sysCall_mac {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {ms : String} {Ps : Lin.Prog}
    (hk : k ≤ 10 ∧ c ≤ 14) :
    (selOps k c mb (plat {})).SysCall linux (conv k c mb (plat {})) (selector k c mb lvo (plat {}) ms Ps)
      linuxRegs := by
  intro oracle P AP symTab lo N s m fn f a j ρ t mem' w' v cy _ _ hsel hT htrap
  have hh := hT.halted
  have hwx : t.mem.WxorX := hT.frame.wxorx hT.rel.wx
  have hmem : sysFn {} ∈ AP.funs := (Sel.select_spec hsel).2.2.2.2 _ (by simp [selector, plat])
  -- the branch resolves the system function's symbol, so it has an address
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, symTab (sysFn {}).name = some a₁ := by
    obtain ⟨is, hr, -, -⟩ := code_of_seq hT.code
    obtain ⟨i', is', h₁, -, -⟩ := Asm.resolveAt_cons_inv hr
    obtain ⟨a', imm, ha', -, -⟩ := resolve_b h₁
    rw [hT.sym] at ha'
    exact ⟨a', ha'⟩
  obtain ⟨a₀, ha₀, hent, hblk⟩ :=
    Sel.fn_code A64.asm_laws (Sel.loaded_frame hT.rel.loaded hT.rel.wx hT.frame) hmem ha₁
  have ha4 : a₀ % 4 = 0 := hT.rel.syms _ hmem _ ha₀
  have hc : Ctx symTab t.mem a₀ := ⟨hwx, Sys.frame hT.rel.sys hT.frame, hent, hblk⟩
  have hsp16 : t.regs.x 31 % 16 = 0 := by
    rw [show t.regs.x 31 = wa lo j from hT.sp.trans hT.rel.sp]; exact wa16 hT.rel.ok.2.1 hT.rel.ok.2.2
  obtain ⟨is, hr, hv, hcd⟩ := code_of_seq hT.code
  obtain ⟨i', is', h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv hr
  cases h₂
  obtain ⟨a', imm, ha', rfl, hreach⟩ := resolve_b h₁
  rw [hT.sym] at ha'
  cases Option.some.inj (ha'.symm.trans ha₀)
  have hpc4 : t.regs.pc % 4 = 0 := hT.ok
  have hcd' : t.mem.CodeAt t.regs.pc ([Instr.b true imm].flatMap bytes) := hcd
  have hR₀ : Run oracle (t.regs.x 31) t cy 1 (State.goto t (t.regs.set 30 (t.regs.pc + 4)) a₀) :=
    run_one cy hwx (Memory.Frame.refl _) hh (hv _ List.mem_cons_self) (by simpa using hcd') rfl
      (by simp [exec, hpc4]; rw [← hreach]; rfl) (by simp [State.goto, Regs.set])
  have htr : macos.trap oracle t = some ⟨t.regs.set 0 v, mem', w'⟩ := htrap
  refine ⟨fun hw => ?_, fun hw _ hbuf => ?_⟩
  · have h8 := trap_halt hh htr hw
    obtain ⟨u, hR, hwu⟩ := run_exit (oracle := oracle) (c := cy + 1) hc hh ha4 hsp16 h8
    rw [trap_exit (show t.regs.x 8#5 = 93 from h8)] at htr
    obtain ⟨-, -, rfl⟩ := MState.mk.inj (Option.some.inj htr)
    exact ⟨u, (hR₀.trans hR).leg, hwu⟩
  · have hbuf' : ∀ i < (t.regs.x 2).toNat, ¬ Scr symTab lo (t.regs.x 31) (t.regs.x 1 + UInt64.ofNat i) :=
      fun i hi h => hbuf i hi (Or.inl h)
    obtain ⟨u, mem'', hR, hpc, hwu, h0, hps, hfar, hA, hFu, hbu⟩ :=
      run_live (S := Scr symTab lo (t.regs.x 31)) (c := cy + 1) hc hh ha4 hsp16 htr hw
        (fun b hb i hi => Or.inl ⟨b, hb, i, hi, rfl⟩) (fun i hi => Or.inr ⟨i, hi, rfl⟩) hbuf'
    have hR' := hR₀.trans hR
    have hSw : ∀ y, Scr symTab lo (t.regs.x 31) y → mem'.writable y = true := fun y hy => by
      rw [Sel.writable_frame (macos.trap_respects oracle _ _ htr).1, Sel.writable_frame hT.frame]
      exact (hT.rel.scr j y hy).2.2
    refine ⟨_, u, show 0 < sysSteps by decide, Nat.le_refl _, ⟨hR'.leg, hR'.1.all _ (Nat.le_refl _) _ hR'.1.run, hR'.2,
      fun _ => trivial, rfl⟩,
      ⟨?_, ⟨(hA.frame hSw).trans hFu, fun y hy => (hbu y fun h => hy (Or.inl h)).trans
        (hA.2.2 y fun h => hy (Or.inl h))⟩, hwu, ?_, ?_,
        fun x hx hs => ?_⟩⟩
    · show u.regs.pc = t.regs.pc + 4
      exact hpc
    · show u.regs.getZ 0 = v
      unfold Regs.getZ; simpa using h0
    · show u.regs.pc % 4 = 0
      rw [hpc]; exact aligned_add4 hpc4
    · show u.regs.getZ (loc k x) = t.regs.getZ (loc k x)
      unfold Regs.getZ
      rcases loc_cases hk hx hs with ⟨hm, h30⟩ | hf
      · obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
        rw [← e, hps p hp (e ▸ h30)]
      · rw [hfar _ hf]

/-- The macOS platform's system-call code is lawful. -/
theorem platOk : RegAlloc.A64Reg.PlatOk (plat {}) :=
  ⟨⟨by decide, by decide⟩, fun hk => sysCall_mac hk⟩

end Millipede.A64.MacLib
