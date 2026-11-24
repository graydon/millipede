module

public import Millipede.Target.A64.MacOSProof

@[expose] public section

/-!
# Two runs that differ only at the system calls

The macOS program differs from the arm64 Linux program only at the system calls, where the Linux
code has `svc #0` and the macOS code `bl mp_mac_sys`. This module compares a machine whose memory
holds the Linux code with one whose memory holds the macOS code. In the first memory the code
pages are executable but not readable, so a run of it that never gets stuck reads no code. Then
an instruction other than `svc` that runs in the first memory runs in the second with the same
effect, because the two memories agree wherever the first can read and wherever either can
execute outside the system calls. A system call always extends the trace, so a run that leaves
the trace unchanged runs no system call and the second machine follows it step for step.
-/

namespace Millipede.A64.Mac

/-- The permissions of a page of code in the Linux comparison memory: executable, not readable. -/
def xOnly : Perm := ⟨false, false, true⟩

/-- The memory `m` of the Linux comparison run and `m'` of the macOS run. They have the same page
size, each page has the same permissions in both or is code that `m` cannot read, and the bytes
agree outside the set `S`, which `m` cannot read. -/
structure MemRel (S : UInt64 → Prop) (m m' : Memory) : Prop where
  pb : m'.pageBits = m.pageBits
  perm : ∀ p, m'.perm p = m.perm p ∨ (m.perm p = xOnly ∧ m'.perm p = Perm.rx)
  bytes : ∀ a, ¬ S a → m'.bytes a = m.bytes a
  site : ∀ a, S a → m.readable a = false

namespace MemRel

variable {S : UInt64 → Prop} {m m' : Memory}

theorem permAt (h : MemRel S m m') (a : UInt64) :
    m'.permAt a = m.permAt a ∨ (m.permAt a = xOnly ∧ m'.permAt a = Perm.rx) := by
  unfold Memory.permAt Memory.page; rw [h.pb]; exact h.perm _

theorem readable (h : MemRel S m m') {a : UInt64} (hr : m.readable a = true) :
    m'.readable a = true ∧ m'.bytes a = m.bytes a := by
  have hS : ¬ S a := fun hs => by rw [h.site a hs] at hr; cases hr
  refine ⟨?_, h.bytes a hS⟩
  unfold Memory.readable at hr ⊢
  rcases h.permAt a with e | ⟨e1, e2⟩
  · rw [e]; exact hr
  · rw [e1] at hr; cases hr

theorem writable (h : MemRel S m m') (a : UInt64) : m'.writable a = m.writable a := by
  unfold Memory.writable
  rcases h.permAt a with e | ⟨e1, e2⟩
  · rw [e]
  · rw [e1, e2]; rfl

theorem executable (h : MemRel S m m') (a : UInt64) : m'.executable a = m.executable a := by
  unfold Memory.executable
  rcases h.permAt a with e | ⟨e1, e2⟩
  · rw [e]
  · rw [e1, e2]; rfl

theorem read (h : MemRel S m m') : ∀ (n : Nat) (a : UInt64) (bs : List UInt8),
    m.read a n = some bs → m'.read a n = some bs
  | 0, _, _, hr => hr
  | n + 1, a, bs, hr => by
    simp only [Memory.read] at hr ⊢
    split at hr
    · rename_i hra
      obtain ⟨h1, h2⟩ := h.readable hra
      obtain ⟨bs', hb, rfl⟩ := Option.map_eq_some_iff.mp hr
      simp only [h1, ↓reduceIte, read h n (a + 1) bs' hb, h2]; rfl
    · cases hr

theorem set (h : MemRel S m m') (a : UInt64) (b : UInt8) : MemRel S (m.set a b) (m'.set a b) :=
  ⟨h.pb, h.perm, fun x hx => by
    simp only [Memory.set]
    split
    · rfl
    · exact h.bytes x hx, fun x hx => h.site x hx⟩

theorem write : ∀ {m m' : Memory}, MemRel S m m' → ∀ (bs : List UInt8) (a : UInt64) (m₁ : Memory),
    m.write a bs = some m₁ → ∃ m₁', m'.write a bs = some m₁' ∧ MemRel S m₁ m₁'
  | m, m', h, [], _, _, hw => ⟨m', rfl, by cases hw; exact h⟩
  | m, m', h, b :: bs, a, m₁, hw => by
    simp only [Memory.write] at hw ⊢
    split at hw
    · rename_i hwa
      rw [h.writable]; simp only [hwa, ↓reduceIte]
      exact write (h.set a b) bs (a + 1) m₁ hw
    · cases hw

theorem readWord (h : MemRel S m m') {a : UInt64} {n : Nat} {v : UInt64}
    (hr : m.readWord a n = some v) : m'.readWord a n = some v := by
  unfold Memory.readWord at hr ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [h.read n a bs hb]; rfl

theorem writeWord (h : MemRel S m m') {a : UInt64} {n : Nat} {v : UInt64} {m₁ : Memory}
    (hw : m.writeWord a n v = some m₁) : ∃ m₁', m'.writeWord a n v = some m₁' ∧ MemRel S m₁ m₁' :=
  write h _ a m₁ hw

theorem writeAll : ∀ {m m' : Memory}, MemRel S m m' → ∀ (as : List UInt64)
    (bss : List (List UInt8)) (m₁ : Memory),
    m.writeAll as bss = some m₁ → ∃ m₁', m'.writeAll as bss = some m₁' ∧ MemRel S m₁ m₁'
  | m, m', h, [], _, m₁, hw => by cases hw; exact ⟨m', rfl, h⟩
  | m, m', h, _ :: _, [], m₁, hw => by cases hw; exact ⟨m', rfl, h⟩
  | m, m', h, a :: as, bs :: bss, m₁, hw => by
    simp only [Memory.writeAll] at hw ⊢
    cases hm : m.write a bs with
    | none => rw [hm] at hw; cases hw
    | some m₂ =>
      rw [hm, Option.bind_some] at hw
      obtain ⟨m₂', h1, h2⟩ := write h bs a m₂ hm
      rw [h1, Option.bind_some]
      exact writeAll h2 as bss m₁ hw

/-- Fetches agree on bytes outside `S`. -/
theorem fetch (h : MemRel S m m') : ∀ (n : Nat) (a : UInt64),
    (∀ i, i < n → ¬ S (a + UInt64.ofNat i)) → m'.fetch a n = m.fetch a n
  | 0, _, _ => rfl
  | n + 1, a, hs => by
    simp only [Memory.fetch, h.executable]
    have h0 : ¬ S a := by simpa using hs 0 (by omega)
    rw [h.bytes a h0, fetch h n (a + 1) fun i hi => by
      have e : a + 1 + UInt64.ofNat i = a + UInt64.ofNat (i + 1) := by
        rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1 (UInt64.ofNat i)]; rfl
      rw [e]; exact hs (i + 1) (by omega)]

end MemRel

/-- The states of the two runs agree up to the memories, which `MemRel S` relates. -/
structure StRel (S : UInt64 → Prop) (s s' : State) : Prop where
  mem : MemRel S s.mem s'.mem
  regs : s'.regs = s.regs
  world : s'.world = s.world

/-- An instruction other than `svc` that runs from a state runs from a related state, with any
handler, to a related state. -/
theorem exec_rel {S : UInt64 → Prop} {tr tr' : State → Option State} {i : Instr} {n n' : Nat}
    {s s' t : State} (hi : ∀ k, i ≠ .svc k) (hR : StRel S s s')
    (he : exec tr i n s = some t) : ∃ t', exec tr' i n' s' = some t' ∧ StRel S t t' := by
  obtain ⟨hm, hr, hw⟩ := hR
  have hgo : ∀ (r : Regs) (a : UInt64), StRel S (s.goto r a) (s'.goto r a) :=
    fun r a => ⟨hm, rfl, hw⟩
  cases i
  case svc k => exact absurd rfl (hi k)
  case ldr sz d a =>
    simp only [exec, hr] at he ⊢
    by_cases hp : s.regs.pc % 4 = 0
    · by_cases ha : a.aligned s.regs = true
      · simp only [hp, ha, ne_eq, not_true_eq_false, ite_false, ite_true] at he ⊢
        obtain ⟨v, hv, he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        rw [hm.readWord hv, Option.bind_some]; exact ⟨_, rfl, hgo _ _⟩
      · simp [hp, ha] at he
    · simp [hp] at he
  case str sz d a =>
    simp only [exec, hr] at he ⊢
    by_cases hp : s.regs.pc % 4 = 0
    · by_cases ha : a.aligned s.regs = true
      · simp only [hp, ha, ne_eq, not_true_eq_false, ite_false, ite_true] at he ⊢
        obtain ⟨m₁, hv, he⟩ := Option.map_eq_some_iff.mp he
        cases he
        obtain ⟨m₁', h1, h2⟩ := hm.writeWord hv
        rw [h1]
        exact ⟨_, rfl, ⟨h2, rfl, hw⟩⟩
      · simp [hp, ha] at he
    · simp [hp] at he
  all_goals
    simp only [exec, hr] at he ⊢
    by_cases hp : s.regs.pc % 4 = 0
    · simp only [hp, ne_eq, not_true_eq_false, ite_false] at he ⊢
      cases he; exact ⟨_, rfl, hgo _ _⟩
    · simp [hp] at he

/-- A system call from a state that has not halted extends the trace by one event. -/
theorem trap_grows {abi : Abi isa} {ω : Oracle} {s t : State} (hh : s.world.halted = false)
    (h : abi.trap ω s = some t) : t.world.events.length = s.world.events.length + 1 := by
  unfold Abi.trap at h
  split at h
  · obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [World.ask, hh, Bool.false_eq_true, ite_false]
    split <;> simp
  · cases h

end Millipede.A64.Mac

namespace Millipede.A64.Mac

/-! ## Steps away from the system calls -/

/-- The bytes of the 4-byte words at the addresses `site`. -/
def siteBytes (site : UInt64 → Prop) (a : UInt64) : Prop := ∃ b, site b ∧ (a - b).toNat < 4

/-- What the Linux comparison run keeps: W^X memory with `svc #0` at every site. -/
def Inv (site : UInt64 → Prop) (s : State) : Prop :=
  s.mem.WxorX ∧ ∀ b, site b → s.mem.CodeAt b (bytes (.svc 0))

/-- An aligned word that is not a site has no byte of a site, when the sites are aligned. -/
theorem not_siteBytes {site : UInt64 → Prop} (hal : ∀ b, site b → b % 4 = 0) {a : UInt64}
    (ha : a % 4 = 0) (hn : ¬ site a) (i : Nat) (hi : i < 4) :
    ¬ siteBytes site (a + UInt64.ofNat i) := by
  rintro ⟨b, hb, hlt⟩
  apply hn
  have hb4 : b.toNat % 4 = 0 := by simpa using congrArg UInt64.toNat (hal b hb)
  have ha4 : a.toNat % 4 = 0 := by simpa using congrArg UInt64.toNat ha
  have hi' : (UInt64.ofNat i).toNat = i := by simp; omega
  have : a = b := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_sub, UInt64.toNat_add, hi'] at hlt
    have := a.toNat_lt_size; have := b.toNat_lt_size
    simp only [UInt64.size] at *
    omega
  exact this ▸ hb

/-- An instruction that runs runs from a word-aligned `pc`. -/
theorem exec_pc {tr : State → Option State} {i : Instr} {n : Nat} {s t : State}
    (h : exec tr i n s = some t) : s.regs.pc % 4 = 0 := by
  by_cases hc : s.regs.pc % 4 = 0
  · exact hc
  · simp [exec, hc] at h

/-- A step of the Linux comparison run that does not extend the trace is a step of the macOS
run between related states. -/
theorem step_rel {site : UInt64 → Prop} (hal : ∀ b, site b → b % 4 = 0) {ω : Oracle}
    {s s' t : State} (hR : StRel (siteBytes site) s s') (hI : Inv site s)
    (hst : isa.step (linux.trap ω) s = some t)
    (hlen : t.world.events.length = s.world.events.length) (hh : s.world.halted = false) :
    ∃ t', isa.step (macos.trap ω) s' = some t' ∧ StRel (siteBytes site) t t' ∧ Inv site t := by
  have hF := (Abi.step_respects linux laws ω hst).1
  have hI' : Inv site t :=
    ⟨hF.wxorx hI.1, fun b hb => Sel.codeAt_frame hI.1 hF _ _ (hI.2 b hb)⟩
  unfold Isa.step Isa.fetchDecode at hst ⊢
  cases hd : isa.decode (s.mem.fetch (isa.pc s.regs) isa.maxLen) with
  | none => rw [hd] at hst; cases hst
  | some p =>
    obtain ⟨i, n⟩ := p
    rw [hd] at hst
    change exec (linux.trap ω) i n s = some t at hst
    have hp := exec_pc hst
    by_cases hsv : ∃ k, i = .svc k
    · obtain ⟨k, rfl⟩ := hsv
      simp only [exec, hp, ne_eq, not_true_eq_false, ite_false] at hst
      obtain ⟨t0, h0, rfl⟩ := Option.map_eq_some_iff.mp hst
      have := trap_grows hh h0
      simp only [State.goto] at hlen
      omega
    · have hi : ∀ k, i ≠ .svc k := fun k e => hsv ⟨k, e⟩
      have hns : ¬ site s.regs.pc := fun hsite => by
        have hf := Memory.fetch_codeAt _ _ _ 4 (hI.2 _ hsite) (by simp [bytes_length])
        have hdec := laws.decode_encode (.svc 0) (bytes (.svc 0)) (s.mem.fetch (s.regs.pc +
          UInt64.ofNat (bytes (.svc 0)).length) (4 - (bytes (.svc 0)).length)) (by simp [isa]; rfl)
        change isa.decode (s.mem.fetch s.regs.pc 4) = _ at hd
        rw [hf, hdec] at hd
        cases hd
        exact hi 0 rfl
      have hfe : s'.mem.fetch (isa.pc s'.regs) isa.maxLen =
          s.mem.fetch (isa.pc s.regs) isa.maxLen := by
        rw [hR.regs]; exact hR.mem.fetch 4 _ (not_siteBytes hal hp hns)
      rw [hfe, hd]
      obtain ⟨t', h1, h2⟩ := exec_rel (tr' := macos.trap ω) (n' := n) hi hR hst
      exact ⟨t', h1, h2, hI'⟩

end Millipede.A64.Mac

namespace Millipede.A64.Mac

/-! ## Runs away from the system calls -/

/-- The machine of arm64 Linux. -/
abbrev Ml : Sem := Sel.M (A := arch) linux

/-- A run of the Linux machine only extends the trace. -/
theorem run_len {ω : Oracle} : ∀ (n : Nat) {x y : Ml.State}, Ml.run ω x n = some y →
    x.1.world.events.length ≤ y.1.world.events.length
  | 0, x, y, h => by cases h; exact Nat.le_refl _
  | n + 1, x, y, h => by
    rw [Sem.run_succ] at h
    cases hx : Ml.step ω x with
    | none => rw [hx] at h; cases h
    | some x₁ =>
      rw [hx, Option.bind_some] at h
      refine Nat.le_trans ?_ (run_len n h)
      change (if x.1.world.halted then some x
        else (isa.step (linux.trap ω) x.1).map (fun s' => (s', x.2 + 1))) = some x₁ at hx
      split at hx
      · cases hx; exact Nat.le_refl _
      · obtain ⟨s', h1, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact (Abi.step_respects linux laws ω h1).2.length_le

/-- A run of the Linux comparison machine that leaves the trace unchanged is a run of the macOS
machine of the same length between related states. -/
theorem run_rel {site : UInt64 → Prop} (hal : ∀ b, site b → b % 4 = 0) {ω : Oracle} :
    ∀ (n : Nat) {s s' t : State} {c d : Nat}, StRel (siteBytes site) s s' → Inv site s →
    Ml.run ω (s, c) n = some (t, d) → t.world.events.length = s.world.events.length →
    ∃ t', Mm.run ω (s', c) n = some (t', d) ∧ StRel (siteBytes site) t t' ∧ Inv site t
  | 0, s, s', t, c, d, hR, hI, h, _ => by cases h; exact ⟨s', rfl, hR, hI⟩
  | n + 1, s, s', t, c, d, hR, hI, h, hlen => by
    change (Ml.step ω (s, c)).bind (fun x => Ml.run ω x n) = _ at h
    show ∃ t', (Mm.step ω (s', c)).bind (fun x => Mm.run ω x n) = _ ∧ _
    cases hx : Ml.step ω (s, c) with
    | none => rw [hx] at h; cases h
    | some x₁ =>
      rw [hx, Option.bind_some] at h
      have hle := run_len n h
      change (if s.world.halted then some (s, c)
        else (isa.step (linux.trap ω) s).map (fun s₁ => (s₁, c + 1))) = some x₁ at hx
      have hm : Mm.step ω (s', c) = if s'.world.halted then some (s', c)
        else (isa.step (macos.trap ω) s').map (fun s₁ => (s₁, c + 1)) := rfl
      rw [hm, hR.world]
      split at hx
      · cases hx
        simp only [‹s.world.halted = true›, ↓reduceIte]
        obtain ⟨t', ht, h2, h3⟩ := run_rel hal n hR hI h hlen
        exact ⟨t', ht, h2, h3⟩
      · rename_i hh
        simp only [hh]
        obtain ⟨s₁, h1, rfl⟩ := Option.map_eq_some_iff.mp hx
        have hl1 := (Abi.step_respects linux laws ω h1).2.length_le
        obtain ⟨s₁', h2, hR₁, hI₁⟩ := step_rel hal hR hI h1 (by simp at hle; omega)
          (by simpa using hh)
        rw [h2]
        obtain ⟨t', ht, h3, h4⟩ := run_rel hal n hR₁ hI₁ h (by simp at hle; omega)
        exact ⟨t', ht, h3, h4⟩

end Millipede.A64.Mac
