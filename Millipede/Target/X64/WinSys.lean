module

public import Millipede.Target.X64.WinRun

@[expose] public section

/-!
# The system calls of x64 Windows

On the Windows platform a system call is `call mp_win_sys`. The routine saves the registers it
uses, aligns `rsp`, reserves its frame and calls `ExitProcess`, or `GetStdHandle` and then
`WriteFile` or `ReadFile`, through the import address table. The model code of each function
makes the Linux system call under the Linux trap and translates its result. The run of a `write`
or `read` takes at most `sysSteps` machine steps, moves `rsp` down by at most `sysStack` bytes and
writes only those bytes besides the call's own, so the shared system-call law `Sel.Ops.SysCall`
holds with the window `sysStack`, for the oracles of `Oracle.WinResults` and for lengths below
`2^31`.
-/

namespace Millipede.X64.Win

set_option allowUnsafeReducibility true in
attribute [local reducible] isa

/-! ## The system call of the model -/

/-- A system call of the model that halts the world is `exit`, and one that does not is `write` or
`read`, whose result is the oracle's answer. -/
theorem trap_cases {oracle : Oracle} {t : State} {r : Regs} {mem' : Memory} {w' : World}
    (hh : t.world.halted = false) (h : linux.trap oracle t = some ⟨r, mem', w'⟩) :
    (w'.halted = true → t.regs.gpr .rax = 60) ∧
      (w'.halted = false → (t.regs.gpr .rax = 0 ∨ t.regs.gpr .rax = 1) ∧
        ∃ c, r = t.regs.set .rax (oracle.answer t.world.events c).result) := by
  unfold Abi.trap at h
  split at h
  · rename_i c nr hc
    obtain ⟨m, -, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hc' : (if t.regs.gpr .rax = 60 then some (⟨"exit", [t.regs.gpr .rdi], [], []⟩, true)
        else if t.regs.gpr .rax = 1 then
          (t.mem.read (t.regs.gpr .rsi) (t.regs.gpr .rdx).toNat).map fun bs =>
            (⟨"write", [t.regs.gpr .rdi], [bs], []⟩, false)
        else if t.regs.gpr .rax = 0 then
          some (⟨"read", [t.regs.gpr .rdi], [], [(t.regs.gpr .rdx).toNat]⟩, false)
        else none) = some (c, nr) := hc
    by_cases h60 : t.regs.gpr .rax = 60
    · simp only [h60, ite_true, Option.some.injEq, Prod.mk.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      refine ⟨fun _ => h60, fun hw => ?_⟩
      simp [World.ask, hh] at hw
    · have hnr : nr = false ∧ (t.regs.gpr .rax = 0 ∨ t.regs.gpr .rax = 1) := by
        simp only [h60, ite_false] at hc'
        split at hc'
        · obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.mp hc'; cases he; exact ⟨rfl, Or.inr ‹_›⟩
        · split at hc'
          · cases hc'; exact ⟨rfl, Or.inl ‹_›⟩
          · cases hc'
      obtain ⟨rfl, h01⟩ := hnr
      refine ⟨fun hw => by simp [World.ask, hh] at hw, fun _ => ⟨h01, c, ?_⟩⟩
      simp [World.ask, hh, linux]
  · cases h

/-- A system call of the model writes only into its buffer, the bytes from `rsi` on that `rdx`
counts. -/
theorem trap_bytes {oracle : Oracle} {u u' : State} (h : linux.trap oracle u = some u') {y : UInt64}
    (hy : ∀ i < (u.regs.gpr .rdx).toNat, u.regs.gpr .rsi + UInt64.ofNat i ≠ y) :
    u'.mem.bytes y = u.mem.bytes y := by
  unfold Abi.trap at h
  split at h
  · rename_i c nr hc
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    show m.bytes y = _
    by_cases h0 : u.regs.gpr .rax = 0
    · have e : linux.sysCall u =
          some (⟨"read", [u.regs.gpr .rdi], [], [(u.regs.gpr .rdx).toNat]⟩, false) := by
        simp [linux, h0]
      rw [e] at hc; cases hc
      have e' : linux.sysOut u = [u.regs.gpr .rsi] := by simp [linux, h0]
      rw [e'] at hm
      have hle := fitOut_one_le (u.regs.gpr .rdx).toNat
        (u.world.ask oracle ⟨"read", [u.regs.gpr .rdi], [], [(u.regs.gpr .rdx).toNat]⟩ false).1.bytesOut
      revert hm hle
      cases fitOut [(u.regs.gpr .rdx).toNat] _ with
      | nil => intro hm _; cases hm; rfl
      | cons bs rest =>
        intro hm hle
        simp only [Memory.writeAll] at hm
        obtain ⟨m₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hm
        cases h₂
        exact Sel.write_bytes_out _ _ _ _ _ h₁ fun i hi => hy i (by simp at hle; omega)
    · have e' : linux.sysOut u = [] := by simp [linux, h0]
      rw [e'] at hm; cases hm; rfl
  · cases h

/-- Two store-only changes of one memory are store-only changes of each other. -/
theorem frame_of_common {m m₁ m₂ : Memory} (h₁ : Memory.Frame m m₁) (h₂ : Memory.Frame m m₂) :
    Memory.Frame m₁ m₂ := by
  refine ⟨h₂.1.trans h₁.1.symm, h₂.2.1.trans h₁.2.1.symm, fun a ha => ?_⟩
  rw [Sel.writable_frame h₁] at ha
  rw [h₂.2.2 a ha, h₁.2.2 a ha]

theorem shl_shr32 {n : UInt64} (h : n.toNat < 2 ^ 31) : (n <<< 32) >>> 32 = n := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
  omega

/-! ## The write and read path -/

/-- The call of the routine from `t`, whose `rsp` is `sp0`: it pushes the return address
`t.rip + 5` into the 8 bytes below `sp0` and jumps to the routine at `a₀`. -/
theorem run_call {oracle : Oracle} {a₀ : UInt64} {x : UInt32} {lo N : Nat} {t : State}
    (hwx : t.mem.WxorX) (hh : t.world.halted = false)
    (hcd : t.mem.CodeAt t.regs.rip (encode (.call x))) (hx : t.regs.rip + 5 + sext32 x = a₀)
    (hR : Sel.Region t.mem lo N) (hlo : lo + sysStack ≤ (t.regs.gpr .rsp).toNat)
    (htop : (t.regs.gpr .rsp).toNat ≤ lo + 8 * N) (c : Nat) :
    ∃ s₀, Run oracle (fun y => inWin (t.regs.gpr .rsp) y = true) t c 1 s₀ ∧ s₀.regs.rip = a₀ ∧
      s₀.regs.gpr .rsp = t.regs.gpr .rsp - 8 ∧ (∀ r, r ≠ .rsp → s₀.regs.gpr r = t.regs.gpr r) ∧
      s₀.world = t.world ∧ Sel.Region s₀.mem lo N ∧
      Sel.bytesFrom s₀.mem (t.regs.gpr .rsp - 8) 8 = natBytes 8 (t.regs.rip + 5).toNat ∧
      Keeps t.mem s₀.mem ((t.regs.gpr .rsp).toNat - 8) (t.regs.gpr .rsp).toNat := by
  have hlo' : lo + 159 ≤ (t.regs.gpr .rsp).toNat := hlo
  have e8 : (t.regs.gpr .rsp - 8).toNat = (t.regs.gpr .rsp).toNat - 8 :=
    toNat_sub' (by simp; omega)
  obtain ⟨m', hst, hR', hF', hb', hk'⟩ := store_at hR (a := t.regs.gpr .rsp - 8) (by omega)
    (by omega) (t.regs.rip + 5)
  rw [e8, show (t.regs.gpr .rsp).toNat - 8 + 8 = (t.regs.gpr .rsp).toNat by omega] at hk'
  refine ⟨{ t with mem := m', regs := { t.regs.set .rsp (t.regs.gpr .rsp - 8) with rip := a₀ } },
    run_one' c hwx (Memory.Frame.refl _) hh (by simpa using hcd) ?_ ?_ ?_, rfl, by simp,
    fun r hr => by simp [hr], rfl, hR', hb', hk'⟩
  · simp only [exec, show (encode (.call x)).length = 5 from rfl,
      show UInt64.ofNat 5 = 5 from rfl, hst, Option.map_some, ← hx]
  · simp [inWin, sysStack]
  · simp only [inWin, decide_eq_true_eq]; simp [sub_sub_self, sysStack]

/-- The frame from `frameSp sp0` lies in the window below `sp0` and below the saved registers. -/
theorem fs_bounds {sp0 : UInt64} (h : 159 ≤ sp0.toNat) :
    sp0.toNat - 159 ≤ (frameSp sp0).toNat - 16 ∧ (frameSp sp0).toNat + 80 ≤ sp0.toNat - 48 ∧
      16 ≤ (frameSp sp0).toNat := by
  have := frameSp_toNat (sp0 := sp0) (by omega); omega

theorem fs_add {sp0 : UInt64} (h : 159 ≤ sp0.toNat) {d : Nat} (hd : d ≤ 80) :
    (frameSp sp0 + UInt64.ofNat d).toNat = (frameSp sp0).toNat + d := by
  have := fs_bounds h
  have := sp0.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

/-- Memory that keeps the 48 bytes below `sp0` keeps the saved registers and the return address. -/
theorem top_congr {m m' : Memory} {sp0 R : UInt64} {r : Regs} (h48 : 48 ≤ sp0.toNat)
    (h : ∀ y : UInt64, sp0.toNat - 48 ≤ y.toNat → y.toNat < sp0.toNat → m'.bytes y = m.bytes y)
    (hS : Saved m sp0 r) (hR : Sel.bytesFrom m (sp0 - 8) 8 = natBytes 8 R.toNat) :
    Saved m' sp0 r ∧ Sel.bytesFrom m' (sp0 - 8) 8 = natBytes 8 R.toNat := by
  have hb : ∀ d, 8 ≤ d → d ≤ 48 → Sel.bytesFrom m' (sp0 - UInt64.ofNat d) 8 =
      Sel.bytesFrom m (sp0 - UInt64.ofNat d) 8 := fun d hd1 hd2 => by
    have := sp0.toNat_lt
    have e : (sp0 - UInt64.ofNat d).toNat = sp0.toNat - d := by
      rw [toNat_sub' (by simp; omega)]; simp; omega
    refine Sel.bytesFrom_congr _ _ _ _ fun i hi => ?_
    have e' : (sp0 - UInt64.ofNat d + UInt64.ofNat i).toNat = sp0.toNat - d + i := by
      rw [UInt64.toNat_add, e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    exact h _ (by omega) (by omega)
  exact ⟨fun k hk => (hb _ (by omega) (by omega)).trans (hS k hk),
    (hb 8 (Nat.le_refl _) (by omega)).trans hR⟩

/-- The registers the write and read path may change before block 4 restores the saved ones. -/
def pathRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .rsp, .rbx, .rbp]

theorem not_mem_sub {r : Reg} {L L' : List Reg} (hs : ∀ x ∈ L', x ∈ L) (h : r ∉ L) : r ∉ L' :=
  fun h' => h (hs r h')

/-- The call and the routine's entry up to the return from the model code of `GetStdHandle`, for
a call number other than 60: the handle in `rax`, the call's number, buffer and length in the
frame, and the saved registers and the return address below `sp0`. -/
theorem run_head {oracle : Oracle} {symTab : String → Option UInt64} {a₀ : UInt64} {x : UInt32} {lo N : Nat}
    {t : State} (hc : Ctx symTab t.mem a₀) (hh : t.world.halted = false)
    (hcd : t.mem.CodeAt t.regs.rip (encode (.call x))) (hx : t.regs.rip + 5 + sext32 x = a₀)
    (hR : Sel.Region t.mem lo N) (hlo : lo + sysStack ≤ (t.regs.gpr .rsp).toNat)
    (htop : (t.regs.gpr .rsp).toNat ≤ lo + 8 * N) (h60 : t.regs.gpr .rax ≠ 60) (c : Nat) :
    ∃ u D, Run oracle (fun y => inWin (t.regs.gpr .rsp) y = true) t c 40 u ∧ symTab endSym = some D ∧
      u.regs.rip = a₀ + UInt64.ofNat 114 ∧ u.regs.gpr .rsp = frameSp (t.regs.gpr .rsp) ∧
      u.regs.gpr .rax = (0 - 10) - t.regs.gpr .rdi ∧ u.regs.gpr .rbx = idataAt D ∧
      u.regs.gpr .rbp = t.regs.gpr .rsp - 16 ∧ (∀ r, r ∉ pathRegs → u.regs.gpr r = t.regs.gpr r) ∧
      u.world = t.world ∧ Sel.Region u.mem lo N ∧
      Sel.bytesFrom u.mem (frameSp (t.regs.gpr .rsp) + UInt64.ofNat 48) 8 =
        natBytes 8 (t.regs.gpr .rax).toNat ∧
      Sel.bytesFrom u.mem (frameSp (t.regs.gpr .rsp) + UInt64.ofNat 56) 8 =
        natBytes 8 (t.regs.gpr .rsi).toNat ∧
      Sel.bytesFrom u.mem (frameSp (t.regs.gpr .rsp) + UInt64.ofNat 64) 8 =
        natBytes 8 (t.regs.gpr .rdx).toNat ∧
      Saved u.mem (t.regs.gpr .rsp) t.regs ∧
      Sel.bytesFrom u.mem (t.regs.gpr .rsp - 8) 8 = natBytes 8 (t.regs.rip + 5).toNat ∧
      Keeps t.mem u.mem ((t.regs.gpr .rsp).toNat - 159) (t.regs.gpr .rsp).toNat := by
  have hlo' : lo + 159 ≤ (t.regs.gpr .rsp).toNat := hlo
  obtain ⟨hb1, hb2, hb3⟩ := fs_bounds (sp0 := t.regs.gpr .rsp) (by omega)
  obtain ⟨D, xD, x₅, x₀, hD, hxD, hx₅, hx₀, hcd'⟩ := hc.entryCode
  obtain ⟨-, hcB, hcJ, hcC, hcr⟩ := entry_parts hcd'
  obtain ⟨s₀, hR₀, hp₀, hsp₀, hr₀, hw₀, hRg₀, hret₀, hk₀⟩ := run_call (oracle := oracle) hc.wx hh hcd hx hR hlo htop c
  have hh₀ : s₀.world.halted = false := by rw [hw₀]; exact hh
  obtain ⟨u₁, hR₁, hp₁, hbp₁, hsp₁, hr₁, hw₁, hRg₁, hS₁, hk₁⟩ :=
    run_entryA (oracle := oracle) hc hR₀.2 hh₀ hp₀ hsp₀ hRg₀ hlo htop (c + 1)
  have hh₁ : u₁.world.halted = false := by rw [hw₁]; exact hh₀
  obtain ⟨u₂, hR₂, hp₂, hbx₂, hr₂, hfl₂, hm₂, hw₂⟩ := run_entryB (oracle := oracle) hc
    (hR₀.2.trans hR₁.2) hh₁ hp₁ hR₁.last hcB hxD (c + 1 + 8)
  have hrax₁ : u₁.regs.gpr .rax = t.regs.gpr .rax := by
    rw [hr₁ _ (by decide) (by decide), hr₀ _ (by decide)]
  have hh₂ : u₂.world.halted = false := by rw [hw₂]; exact hh₁
  have hJ := run_jccE (oracle := oracle) (v := t.regs.gpr .rax) hc (hR₀.2.trans (hR₁.2.trans hR₂.2)) hh₂ hp₂
    hR₂.last (by rw [hfl₂, hrax₁]) hcJ hx₅ (c + 1 + 8 + 4)
  simp only [h60, ↓reduceIte] at hJ
  obtain ⟨u₄, hR₄, hp₄, hsp₄, hcx₄, hr₄, hw₄, hRg₄, hret₄, h48₄, h56₄, h64₄, hk₄⟩ :=
    run_entryC (oracle := oracle) (sp0 := t.regs.gpr .rsp) (lo := lo) (N := N) hc
    (hR₀.2.trans (hR₁.2.trans (hR₂.2.trans hJ.2))) (by simpa [State.jump] using hh₂)
    (by simp [State.jump]) hcC hcr hx₀ hD (by simpa [State.jump] using hbx₂)
    (by simp [State.jump, hr₂ .rsp (by decide), hsp₁]) (by simpa [State.jump, hm₂] using hRg₁)
    hlo htop (c + 1 + 8 + 4 + 1)
  have hh₄ : u₄.world.halted = false := by rw [hw₄]; simpa [State.jump] using hh₂
  obtain ⟨u₅, hR₅, hp₅, hsp₅, hax₅, hr₅, hw₅, hRg₅, hk₅⟩ := run_gshModel (oracle := oracle) hc
    (hR₀.2.trans (hR₁.2.trans (hR₂.2.trans (hJ.2.trans hR₄.2)))) hh₄ hp₄ hsp₄ hRg₄ hlo htop
    (R := a₀ + 114) hret₄ (c + 1 + 8 + 4 + 1 + 10)
  have hT := hR.top
  have hsp := (t.regs.gpr .rsp).toNat_lt
  have ha : ∀ d, d ≤ 80 → (frameSp (t.regs.gpr .rsp) + UInt64.ofNat d).toNat =
      (frameSp (t.regs.gpr .rsp)).toNat + d := fun d hd => fs_add (by omega) hd
  have hkb : ∀ d, 32 ≤ d → d ≤ 64 → Sel.bytesFrom u₅.mem (frameSp (t.regs.gpr .rsp) + UInt64.ofNat d) 8 =
      Sel.bytesFrom u₄.mem (frameSp (t.regs.gpr .rsp) + UInt64.ofNat d) 8 := fun d h1 h2 =>
    hk₅.bytesFrom (Or.inr (by rw [ha d (by omega)]; omega)) (by rw [ha d (by omega)]; omega)
  have hm₁ : Keeps u₁.mem u₅.mem ((t.regs.gpr .rsp).toNat - 159) ((t.regs.gpr .rsp).toNat - 48) :=
    fun y hy => by
      rw [hk₅ y (by omega), hk₄ y (by omega)]; simp [State.jump, hm₂]
  have h8 : 8 ≤ (t.regs.gpr .rsp).toNat := by omega
  have hret₁ : Sel.bytesFrom u₁.mem (t.regs.gpr .rsp - 8) 8 = natBytes 8 (t.regs.rip + 5).toNat := by
    rw [← hret₀]
    have e8 : (t.regs.gpr .rsp - 8).toNat = (t.regs.gpr .rsp).toNat - 8 := toNat_sub' (by simp; omega)
    exact hk₁.bytesFrom (Or.inr (by rw [e8]; omega)) (by rw [e8]; omega)
  have hne : ∀ k < 5, savedRegs.getD k .rax ≠ .rsp := by decide
  have hS : Saved u₁.mem (t.regs.gpr .rsp) t.regs := fun k hk => by
    rw [hS₁ k hk, hr₀ _ (hne k hk)]
  obtain ⟨hS₅, hret₅⟩ := top_congr (by omega) (fun y h1 _ => hm₁ y (Or.inr h1)) hS hret₁
  refine ⟨u₅, D, hR₀.trans (hR₁.trans (hR₂.trans (hJ.trans (hR₄.trans hR₅)))), hD,
    by rw [hp₅]; rfl, hsp₅, ?_, ?_, ?_, fun r hr => ?_, ?_, hRg₅, ?_, ?_, ?_, hS₅, hret₅, ?_⟩
  · rw [hax₅, hcx₄]; simp [State.jump, hr₂ .rdi (by decide), hr₁ .rdi (by decide) (by decide),
      hr₀ .rdi (by decide)]
  · rw [hr₅ _ (by decide), hr₄ _ (by decide)]; simpa [State.jump] using hbx₂
  · rw [hr₅ _ (by decide), hr₄ _ (by decide)]; simpa [State.jump, hr₂ .rbp (by decide)] using hbp₁
  · have hn : ∀ r', r' ∈ pathRegs → r ≠ r' := fun r' h e => hr (e ▸ h)
    rw [hr₅ _ (not_mem_sub (by decide) hr), hr₄ _ (not_mem_sub (by decide) hr)]
    simp [State.jump, hr₂ r (hn _ (by decide)), hr₁ r (hn _ (by decide)) (hn _ (by decide)),
      hr₀ r (hn _ (by decide))]
  · rw [hw₅, hw₄]; simp [State.jump, hw₂, hw₁, hw₀]
  · rw [hkb 48 (by omega) (by omega)]; simpa [State.jump, hr₂ .rax (by decide), hrax₁] using h48₄
  · rw [hkb 56 (by omega) (by omega)]
    simpa [State.jump, hr₂ .rsi (by decide), hr₁ .rsi (by decide) (by decide), hr₀ .rsi (by decide)]
      using h56₄
  · rw [hkb 64 (by omega) (by omega)]
    simpa [State.jump, hr₂ .rdx (by decide), hr₁ .rdx (by decide) (by decide), hr₀ .rdx (by decide)]
      using h64₄
  · intro y hy
    rw [hk₅ y (by omega), hk₄ y (by omega)]
    simp only [State.jump, hm₂]
    rw [hk₁ y (by omega), hk₀ y (by omega)]

/-- The registers blocks 0 to 2 and the model code before the system call may change. -/
def midRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .rsp]

/-- Blocks 0 to 2 and the model code of `WriteFile` or `ReadFile` up to its system call, for a
call number `v` of 0 or 1 in the frame: the Linux call's number, handle, buffer and length in
`rax`, `rdi`, `rsi` and `rdx`, the count word's address in `r9` and the return address to block 3
below the frame. -/
theorem run_mid {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 D v buf n : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 114)
    (hsp : u.regs.gpr .rsp = frameSp sp0) (hD : symTab endSym = some D) (hbx : u.regs.gpr .rbx = idataAt D)
    (hR : Sel.Region u.mem lo N) (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (hv : Sel.bytesFrom u.mem (frameSp sp0 + UInt64.ofNat 48) 8 = natBytes 8 v.toNat)
    (hbuf : Sel.bytesFrom u.mem (frameSp sp0 + UInt64.ofNat 56) 8 = natBytes 8 buf.toNat)
    (hn : Sel.bytesFrom u.mem (frameSp sp0 + UInt64.ofNat 64) 8 = natBytes 8 n.toNat)
    (hn31 : n.toNat < 2 ^ 31) (hv01 : v = 0 ∨ v = 1) (c : Nat) :
    ∃ u' k, Run oracle (fun x => inWin sp0 x = true) u c k u' ∧ 0 < k ∧ k ≤ 37 ∧
      m.CodeAt u'.regs.rip (fileRest.flatMap encode) ∧ u'.regs.gpr .rsp = frameSp sp0 - 8 ∧
      u'.regs.gpr .r9 = frameSp sp0 + UInt64.ofNat 40 ∧ u'.regs.gpr .rax = v ∧
      u'.regs.gpr .rdi = (0 - 10) - u.regs.gpr .rax ∧ u'.regs.gpr .rsi = buf ∧
      u'.regs.gpr .rdx = n ∧ (∀ r, r ∉ midRegs → u'.regs.gpr r = u.regs.gpr r) ∧
      u'.world = u.world ∧ Sel.Region u'.mem lo N ∧
      Sel.bytesFrom u'.mem (frameSp sp0 - 8) 8 = natBytes 8 (a₀ + 233).toNat ∧
      Keeps u.mem u'.mem ((frameSp sp0).toNat - 16) ((frameSp sp0).toNat + 48) := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  obtain ⟨hb1, hb2, hb3⟩ := fs_bounds (sp0 := sp0) (by omega)
  obtain ⟨u₆, hR₆, hp₆, hcx₆, hdx₆, hr8₆, hr₆, hw₆, hm₆⟩ :=
    run_block0 (oracle := oracle) hc hF hh hp hsp hR hlo htop hbuf hn hn31 c
  have hh₆ : u₆.world.halted = false := by rw [hw₆]; exact hh
  obtain ⟨u₇, n₁, hR₇, hn₁, hn₁', hp₇, hax₇, hr9₇, hr₇, hw₇, hRg₇, h32₇, -, hk₇⟩ :=
    run_block1 (oracle := oracle) (sp0 := sp0) hc (hF.trans hR₆.2) hh₆ hp₆ hD
    (by rw [hr₆ _ (by decide)]; exact hbx) (by rw [hr₆ _ (by decide)]; exact hsp)
    (by rw [hm₆]; exact hR) hlo htop (by rw [hm₆]; exact hv) (c + 6)
  have hh₇ : u₇.world.halted = false := by rw [hw₇]; exact hh₆
  obtain ⟨u₈, hR₈, hp₈, hsp₈, hr₈, hw₈, hRg₈, hret₈, hk₈⟩ :=
    run_block2 (oracle := oracle) (sp0 := sp0) hc (hF.trans (hR₆.2.trans hR₇.2)) hh₇ hp₇
    (by rw [hr₇ _ (by decide) (by decide), hr₆ _ (by decide)]; exact hsp) hRg₇ hlo htop (c + 6 + n₁)
  have hh₈ : u₈.world.halted = false := by rw [hw₈]; exact hh₇
  have hk : k32Fns[if v = 1 then 2 else 3]? = some (fileIo v) := by
    rcases hv01 with rfl | rfl <;> rfl
  have ha : ∀ d, d ≤ 80 → (frameSp sp0 + UInt64.ofNat d).toNat = (frameSp sp0).toNat + d :=
    fun d hd => fs_add (by omega) hd
  have hT := hRg₇.top
  obtain ⟨u₉, hR₉, hp₉, hax₉, hdi₉, hsi₉, hdx₉, hr₉, hw₉, hRg₉, hk₉⟩ :=
    run_filePre (oracle := oracle) (sp0 := sp0) hc hk (hF.trans (hR₆.2.trans (hR₇.2.trans hR₈.2))) hh₈
    (by rw [hp₈, hax₇]) hsp₈ hRg₈ hlo htop
    (by rw [hk₈.bytesFrom (Or.inr (by rw [ha 32 (by omega)]; omega)) (by rw [ha 32 (by omega)]; omega)]
        exact h32₇)
    (c + 6 + n₁ + 4)
  refine ⟨u₉, 6 + (n₁ + (4 + 19)), hR₆.trans (hR₇.trans (hR₈.trans hR₉)), by omega, by omega,
    by rw [hp₉]; exact (code_split (file_code hc.sys.1.1 hk)).2, ?_, ?_, hax₉, ?_, ?_, ?_,
    fun r hr => ?_, by rw [hw₉, hw₈, hw₇, hw₆], hRg₉, ?_, ?_⟩
  · rw [hr₉ _ (by decide)]; exact hsp₈
  · rw [hr₉ _ (by decide), hr₈ _ (by decide) (by decide)]; exact hr9₇
  · rw [hdi₉, hr₈ _ (by decide) (by decide), hr₇ _ (by decide) (by decide), hcx₆]
  · rw [hsi₉, hr₈ _ (by decide) (by decide), hr₇ _ (by decide) (by decide), hdx₆]
  · rw [hdx₉, hr₈ _ (by decide) (by decide), hr₇ _ (by decide) (by decide), hr8₆]; exact shl_shr32 hn31
  · have hn : ∀ r', r' ∈ midRegs → r ≠ r' := fun r' h e => hr (e ▸ h)
    rw [hr₉ _ (not_mem_sub (by decide) hr), hr₈ _ (hn _ (by decide)) (hn _ (by decide)),
      hr₇ _ (hn _ (by decide)) (hn _ (by decide)), hr₆ _ (not_mem_sub (by decide) hr)]
  · have e8 : (frameSp sp0 - 8).toNat = (frameSp sp0).toNat - 8 := frameSp_sub (d := 8) (by omega) (by omega)
    rw [hk₉.bytesFrom (Or.inl (by rw [e8]; omega)) (by rw [e8]; omega)]
    exact hret₈
  · intro y hy
    rw [hk₉ y (by omega), hk₈ y (by omega), hk₇ y (by omega), hm₆]

/-- Memory that keeps the bytes in `[lo, hi)` keeps the `n` bytes at `b` inside them. -/
theorem bytes_win {m m' : Memory} {lo hi n : Nat} {b : UInt64}
    (h : ∀ y : UInt64, lo ≤ y.toNat → y.toNat < hi → m'.bytes y = m.bytes y)
    (hb : lo ≤ b.toNat) (hn : b.toNat + n ≤ hi) (hhi : hi ≤ 2 ^ 64) :
    Sel.bytesFrom m' b n = Sel.bytesFrom m b n :=
  Sel.bytesFrom_congr _ _ _ _ fun i hi' => by
    have e : (b + UInt64.ofNat i).toNat = b.toNat + i := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    exact h _ (by omega) (by omega)

theorem res_msb (V : UInt64) :
    (if (if msb V then (0 : UInt64) else 1) <<< 32 = 0 then 0 - 1 else if msb V then 0 else V) =
      if msb V then 0 - 1 else V := by
  have h1 : (1 : UInt64) <<< 32 ≠ 0 := by decide
  by_cases h : msb V <;> simp [h, h1]

/-- The model code after its system call, block 3 and block 4: the result of the call, made from
`u` with result `V`, memory `M` and world `W`, is `V` when it is a count and `2^64 - 1` when it
is negative, and the routine returns to `R` with the saved registers `r0` restored. -/
theorem run_post {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 R V : UInt64}
    {lo N : Nat} {u : State} {M : Memory} {W : World} {r0 : Regs} (hc : Ctx symTab m a₀)
    (hF : Memory.Frame m u.mem) (hh : u.world.halted = false)
    (hcd : m.CodeAt u.regs.rip (fileRest.flatMap encode)) (hsp : u.regs.gpr .rsp = frameSp sp0 - 8)
    (hr9 : u.regs.gpr .r9 = frameSp sp0 + UInt64.ofNat 40) (hbp : u.regs.gpr .rbp = sp0 - 16)
    (hR : Sel.Region u.mem lo N) (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (ht : linux.trap oracle u = some ⟨u.regs.set .rax V, M, W⟩) (hW : W.halted = false)
    (hM : ∀ y : UInt64, sp0.toNat - 159 ≤ y.toNat → y.toNat < sp0.toNat → M.bytes y = u.mem.bytes y)
    (hret : Sel.bytesFrom u.mem (frameSp sp0 - 8) 8 = natBytes 8 (a₀ + 233).toNat)
    (hS : Saved u.mem sp0 r0) (hretT : Sel.bytesFrom u.mem (sp0 - 8) 8 = natBytes 8 R.toNat) (c : Nat) :
    ∃ u' k, Run oracle (fun x => inWin sp0 x = true) u c k u' ∧ 0 < k ∧ k ≤ 26 ∧ u'.regs.rip = R ∧
      u'.regs.gpr .rsp = sp0 ∧ u'.regs.gpr .rax = (if msb V then 0 - 1 else V) ∧
      (∀ r ∈ savedRegs, u'.regs.gpr r = r0.gpr r) ∧
      (∀ r, r ∉ pathRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = W ∧
      Keeps M u'.mem ((frameSp sp0).toNat + 40) ((frameSp sp0).toNat + 48) := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hT := hR.top
  obtain ⟨hb1, hb2, hb3⟩ := fs_bounds (sp0 := sp0) (by omega)
  have e8 : (frameSp sp0 - 8).toNat = (frameSp sp0).toNat - 8 := frameSp_sub (d := 8) (by omega) (by omega)
  obtain ⟨u₁, n₁, hR₁, hn₁, hn₁', hp₁, hsp₁, hax₁, hr₁, hw₁, hRg₁, hv₁, hk₁⟩ :=
    run_fileRest (oracle := oracle) (R := a₀ + 233) hc hF hh hcd hsp hr9 hR hlo htop ht hW
    (by rw [bytes_win hM (by omega) (by omega) (by omega)]; exact hret) c
  have hh₁ : u₁.world.halted = false := by rw [hw₁]; exact hW
  obtain ⟨u₂, n₂, hR₂, hn₂, hn₂', hp₂, hax₂, hr₂, hm₂, hw₂⟩ :=
    run_block3 (oracle := oracle) hc (hF.trans hR₁.2) hh₁ (by rw [hp₁]; rfl) hsp₁ hRg₁ hlo htop hv₁ (c + n₁)
  have hh₂ : u₂.world.halted = false := by rw [hw₂]; exact hh₁
  have hM₂ : ∀ y : UInt64, sp0.toNat - 48 ≤ y.toNat → y.toNat < sp0.toNat →
      u₂.mem.bytes y = u.mem.bytes y := fun y h1 h2 => by
    rw [hm₂, hk₁ y (Or.inr (by omega)), hM y (by omega) h2]
  obtain ⟨hS₂, hret₂⟩ := top_congr (by omega) hM₂ hS hretT
  obtain ⟨u₃, hR₃, hp₃, hsp₃, hsv₃, hr₃, hm₃, hw₃⟩ :=
    run_block4 (oracle := oracle) hc (hF.trans (hR₁.2.trans hR₂.2)) hh₂ hp₂
    (by rw [hr₂ _ (by decide) (by decide), hr₁ _ (by decide)]; exact hbp) hR₂.last hS₂ hret₂
    (by rw [hm₂]; exact hRg₁) hlo htop (c + n₁ + n₂)
  refine ⟨u₃, n₁ + (n₂ + 7), hR₁.trans (hR₂.trans hR₃), by omega, by omega, hp₃, hsp₃, ?_, hsv₃,
    fun r hr => ?_, by rw [hw₃, hw₂, hw₁], fun y hy => by rw [hm₃, hm₂, hk₁ y hy]⟩
  · rw [hr₃ _ (by decide) (by decide), hax₂, hax₁, res_msb]
  · have hn : ∀ r', r' ∈ pathRegs → r ≠ r' := fun r' h e => hr (e ▸ h)
    rw [hr₃ _ (not_mem_sub (by decide) hr) (hn _ (by decide)), hr₂ _ (hn _ (by decide))
      (hn _ (by decide)), hr₁ _ (not_mem_sub (by decide) hr)]

/-- A byte outside the `w` bytes below `sp` lies below them or at `sp` or above. -/
theorem not_spBelow {w : Nat} {sp y : UInt64} (hw : w ≤ sp.toNat) (h : ¬ Sel.SpBelow w sp y) :
    y.toNat < sp.toNat - w ∨ sp.toNat ≤ y.toNat := by
  refine Classical.byContradiction fun hy => h ?_
  rw [Sel.SpBelow, toNat_sub' (by omega)]; omega

theorem spBelow_of {w : Nat} {sp y : UInt64} (h1 : sp.toNat - w ≤ y.toNat) (h2 : y.toNat < sp.toNat) :
    Sel.SpBelow w sp y := by
  rw [Sel.SpBelow, toNat_sub' (by omega)]; omega

/-- The call of the routine for `write` or `read` from `t`, up to its return. The model code makes
the system call from a state whose memory agrees with `t`'s outside the `sysStack` bytes below
`rsp`, which do not hold the call's buffer. The routine returns `v` when it is a count and
`2^64 - 1` when it is negative, and keeps every register but the system-call registers, `rcx` and
`r11`. -/
theorem run_live {oracle : Oracle} {symTab : String → Option UInt64} {a₀ : UInt64} {x : UInt32} {lo N : Nat}
    {t : State} {v : UInt64} {mem' : Memory} {w' : World} (hc : Ctx symTab t.mem a₀)
    (hh : t.world.halted = false) (hcd : t.mem.CodeAt t.regs.rip (encode (.call x)))
    (hx : t.regs.rip + 5 + sext32 x = a₀) (hR : Sel.Region t.mem lo N)
    (hlo : lo + sysStack ≤ (t.regs.gpr .rsp).toNat) (htop : (t.regs.gpr .rsp).toNat ≤ lo + 8 * N)
    (htr : linux.trap oracle t = some ⟨t.regs.set .rax v, mem', w'⟩) (hw' : w'.halted = false)
    (hn31 : (t.regs.gpr .rdx).toNat < 2 ^ 31)
    (hbuf : ∀ i < (t.regs.gpr .rdx).toNat,
      ¬ Sel.SpBelow sysStack (t.regs.gpr .rsp) (t.regs.gpr .rsi + UInt64.ofNat i)) (c : Nat) :
    ∃ n u M, Run oracle (fun y => inWin (t.regs.gpr .rsp) y = true) t c n u ∧ 0 < n ∧ n ≤ sysSteps ∧
      u.regs.rip = t.regs.rip + 5 ∧ u.regs.gpr .rsp = t.regs.gpr .rsp ∧ u.world = w' ∧
      u.regs.gpr .rax = (if msb v then 0 - 1 else v) ∧
      (∀ r, r ∉ [Reg.rax, .rcx, .rdx, .rsi, .rdi, .r11, .rsp] → u.regs.gpr r = t.regs.gpr r) ∧
      Sel.Agree (Sel.SpBelow sysStack (t.regs.gpr .rsp)) mem' M ∧
      ∀ y, ¬ Sel.SpBelow sysStack (t.regs.gpr .rsp) y → u.mem.bytes y = M.bytes y := by
  have hlo' : lo + 159 ≤ (t.regs.gpr .rsp).toNat := hlo
  obtain ⟨hb1, hb2, hb3⟩ := fs_bounds (sp0 := t.regs.gpr .rsp) (by omega)
  obtain ⟨h01, -⟩ := (trap_cases hh htr).2 hw'
  obtain ⟨u₅, D, hR₅, hD, hp₅, hsp₅, hax₅, hbx₅, hbp₅, hr₅, hw₅, hRg₅, h48, h56, h64, hS₅, hret₅, hk₅⟩ :=
    run_head (oracle := oracle) hc hh hcd hx hR hlo htop (by rcases h01 with h | h <;> rw [h] <;> decide) c
  have hh₅ : u₅.world.halted = false := by rw [hw₅]; exact hh
  obtain ⟨u₉, k₁, hR₉, hk₁, hk₁', hcd₉, hsp₉, hr9₉, hax₉, hdi₉, hsi₉, hdx₉, hr₉, hw₉, hRg₉, hret₉, hk₉⟩ :=
    run_mid (oracle := oracle) hc hR₅.2 hh₅ hp₅ hsp₅ hD hbx₅ hRg₅ hlo htop h48 h56 h64 hn31 h01 (c + 40)
  have hF₉ := hR₅.2.trans hR₉.2
  have hA : Sel.Agree (Sel.SpBelow sysStack (t.regs.gpr .rsp)) t.mem u₉.mem :=
    ⟨hF₉.1, hF₉.2.1, fun y hy => by
      have := not_spBelow (by omega) hy
      simp only [sysStack] at this
      rw [hk₉ y (by omega), hk₅ y (by omega)]⟩
  have hrs : ∀ r : Reg, r = .rax ∨ r = .rdi ∨ r = .rsi ∨ r = .rdx → u₉.regs.gpr r = t.regs.gpr r := by
    rintro r (rfl | rfl | rfl | rfl)
    · exact hax₉
    · rw [hdi₉, hax₅, sub_sub_self]
    · exact hsi₉
    · exact hdx₉
  obtain ⟨M, ht, hA'⟩ := trap_agree htr (by rw [hw₉, hw₅]) hrs hA hbuf
  have hM : ∀ y : UInt64, (t.regs.gpr .rsp).toNat - 159 ≤ y.toNat → y.toNat < (t.regs.gpr .rsp).toNat →
      M.bytes y = u₉.mem.bytes y := fun y h1 h2 =>
    trap_bytes ht fun i hi e => hbuf i (by rwa [hrs .rdx (by simp)] at hi)
      (by rw [← hrs .rsi (by simp), e]; exact spBelow_of h1 h2)
  obtain ⟨hS₉, hretT₉⟩ := top_congr (by omega)
    (fun y h1 _ => hk₉ y (Or.inr (by omega))) hS₅ hret₅
  have hh₉ : u₉.world.halted = false := by rw [hw₉]; exact hh₅
  obtain ⟨u, k₂, hR, hk₂, hk₂', hp, hsp, hax, hsv, hr, hw, hkM⟩ :=
    run_post (oracle := oracle) hc hF₉ hh₉ hcd₉ hsp₉ hr9₉
    (by rw [hr₉ _ (by decide)]; exact hbp₅) hRg₉ hlo htop ht hw' hM hret₉ hS₉ hretT₉ (c + 40 + k₁)
  refine ⟨40 + (k₁ + k₂), u, M, hR₅.trans (hR₉.trans hR), by omega,
    by simp only [sysSteps]; omega, hp, hsp, hw, hax, fun r hr' => ?_, hA', fun y hy => ?_⟩
  · by_cases hs : r ∈ savedRegs
    · exact hsv r hs
    · have hp' : r ∉ pathRegs := by revert hs hr'; cases r <;> decide
      rw [hr r hp', hr₉ r (not_mem_sub (by decide) hp'), hr₅ r hp']
  · have := not_spBelow (by omega) hy
    simp only [sysStack] at this
    exact hkM y (by omega)

/-- The call of the routine for `exit` from `t`, up to the system call of `ExitProcess`'s model
code, which halts the world. -/
theorem run_exitCall {oracle : Oracle} {symTab : String → Option UInt64} {a₀ : UInt64} {x : UInt32}
    {lo N : Nat} {t : State} (hc : Ctx symTab t.mem a₀) (hh : t.world.halted = false)
    (hcd : t.mem.CodeAt t.regs.rip (encode (.call x))) (hx : t.regs.rip + 5 + sext32 x = a₀)
    (hR : Sel.Region t.mem lo N) (hlo : lo + sysStack ≤ (t.regs.gpr .rsp).toNat)
    (htop : (t.regs.gpr .rsp).toNat ≤ lo + 8 * N) (h60 : t.regs.gpr .rax = 60) (c : Nat) :
    ∃ u, Run oracle (fun y => inWin (t.regs.gpr .rsp) y = true) t c exitSteps u ∧
      u.world = (t.world.ask oracle ⟨"exit", [t.regs.gpr .rdi], [], []⟩ true).2 := by
  obtain ⟨s₀, hR₀, hp₀, hsp₀, hr₀, hw₀, hRg₀, -, -⟩ := run_call (oracle := oracle) hc.wx hh hcd hx hR hlo htop c
  obtain ⟨u, hR₁, hw⟩ := run_exit (oracle := oracle) hc hR₀.2 (by rw [hw₀]; exact hh) hp₀ hsp₀
    (by rw [hr₀ _ (by decide)]; exact h60) hRg₀ hlo htop (c + 1)
  exact ⟨u, hR₀.trans hR₁, by rw [hw, hr₀ _ (by decide), hw₀]⟩

/-- A result word of `Oracle.WinResults` is one the routine reports unchanged. -/
theorem res_win {v : UInt64} (h : v.toNat < 2 ^ 63 ∨ v = 0 - 1) : (if msb v then 0 - 1 else v) = v := by
  rcases h with h | rfl
  · have : msb v = false := by
      have e : v >>> 63 = 0 := UInt64.toNat_inj.mp (by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega)
      simp [msb, e]
    simp [this]
  · rfl

/-- The registers of the locations are none of `rax`, `r11` and `rsp`, so a location outside
the system-call registers, which include `rcx`, is none of the registers the routine changes. -/
theorem loc_keep (r : Reg) (h : r ∉ [Reg.rax, .rdi, .rsi, .rdx, .rax, .rcx])
    (h2 : r ≠ .r11) (h3 : r ≠ .rsp) : r ∉ [Reg.rax, .rcx, .rdx, .rsi, .rdi, .r11, .rsp] := by
  revert h h2 h3; cases r <;> decide

/-- The code of a system call on the Windows platform, `call mp_win_sys`, runs as the shared law
`Sel.Ops.SysCall` requires of the x64 selector on `plat`. -/
theorem sysCall_win {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {ms : String}
    {Ps : Lin.Prog} {bt : Sel.Bottom} :
    (selOps k c mb (plat {})).SysCall linux (conv k c mb (plat {}) bt)
      (selector k c mb lvo (plat {}) ms Ps) linuxRegs := by
  intro oracle P AP symTab lo N s m fn f a j ρ t mem' w' v cy horacle hwin hsel hT htrap
  have hh := hT.halted
  have hwx : t.mem.WxorX := hT.frame.wxorx hT.rel.wx
  have hmem : sysFn {} ∈ AP.funs := (Sel.select_spec hsel).2.2.2.2 _ (by simp [selector, plat])
  -- the call instruction resolves the system function's symbol, so it has an address
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, symTab (sysFn {}).name = some a₁ := by
    obtain ⟨is, hr, -⟩ := code_of_seq hT.code
    obtain ⟨i', is', h₁, -, -⟩ := Asm.resolveAt_cons_inv hr
    simp only [selOps, plat, arch, SI.resolve] at h₁
    obtain ⟨T, hT', -⟩ := Option.bind_eq_some_iff.mp h₁
    rw [hT.sym] at hT'
    exact ⟨T, hT'⟩
  obtain ⟨a₀, ha₀, hent, hblk⟩ :=
    Sel.fn_code asmLaws (Sel.loaded_frame hT.rel.loaded hT.rel.wx hT.frame) hmem ha₁
  have hc : Ctx symTab t.mem a₀ := ⟨hwx, Sys.frame hT.rel.sys hT.frame, hent, hblk⟩
  obtain ⟨is, hr, hcd⟩ := code_of_seq hT.code
  obtain ⟨i', is', h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv hr
  cases h₂
  simp only [selOps, plat, arch, SI.resolve] at h₁
  obtain ⟨T, hT', h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h₁
  rw [hT.sym] at hT'
  cases Option.some.inj (hT'.symm.trans ha₀)
  have hx' := rel32_spec hx
  have hcd' : t.mem.CodeAt t.regs.rip (encode (.call x)) := by simpa using hcd
  have hR : Sel.Region t.mem lo N := Sel.region_frame hT.rel.region hT.frame
  have hjN := (Sel.matchAt_room hT.rel).1
  have hT47 := hR.top
  have hsp : (t.regs.gpr .rsp).toNat = lo + 8 * j := by
    rw [show t.regs.gpr .rsp = Sel.wa lo j from hT.sp.trans hT.rel.sp, Sel.wa, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
  have hwin' : sysStack ≤ 8 * j := hwin
  have hlo : lo + sysStack ≤ (t.regs.gpr .rsp).toNat := by omega
  have htop : (t.regs.gpr .rsp).toNat ≤ lo + 8 * N := by omega
  have htr : linux.trap oracle t = some ⟨t.regs.set .rax v, mem', w'⟩ := htrap
  have hQ : ∀ y, inWin (t.regs.gpr .rsp) y = true → Sel.SpWin sysStack t y := fun _ hy =>
    of_decide_eq_true (p := (t.regs.gpr .rsp - _).toNat ≤ sysStack) hy
  refine ⟨fun hw => ?_, fun hw hlen hbuf => ?_⟩
  · have h60 := (trap_cases hh htr).1 hw
    obtain ⟨u, hRu, hwu⟩ := run_exitCall (oracle := oracle) (c := cy) hc hh hcd' hx' hR hlo htop h60
    rw [trap_exit h60] at htr
    obtain ⟨-, -, rfl⟩ := MState.mk.inj (Option.some.inj htr)
    exact ⟨u, hRu.1.mono hQ, hwu⟩
  · obtain ⟨n, u, M, hRu, hn, hn', hp, hspu, hwu, hax, hregs, hA, hbu⟩ :=
      run_live (oracle := oracle) (c := cy) hc hh hcd' hx' hR hlo htop htr hw hlen
        fun i hi h => hbuf i hi (Or.inr h)
    obtain ⟨-, c', hv⟩ := (trap_cases hh htr).2 hw
    have hv' : v = (oracle.answer t.world.events c').result := by
      simpa using congrArg (fun r : Regs => r.gpr .rax) hv
    have hkeep : ∀ y, u.regs.gpr (preg y) = t.regs.gpr (preg y) := fun y => hregs _ fun hin => by
      have hm := preg_mem y
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hin
      rcases hm with h | h | h | h | h | h <;> rw [h] at hin <;> simp at hin
    refine ⟨n, u, hn, hn', ⟨hRu.1.mono hQ, hspu, hRu.2,
      KeepsCaller.of_eq fun y _ _ => hkeep y, rfl⟩,
      ⟨show u.regs.rip = t.regs.rip + 5 from hp, ⟨frame_of_common (linux.trap_respects oracle _ _ htr).1 hRu.2,
        fun y hy => (hbu y fun h => hy (Or.inr h)).trans (hA.2.2 y fun h => hy (Or.inr h))⟩,
        hwu, ?_, trivial, fun x _ hx => hregs _ (loc_keep _ hx (loc_ne rfl) (loc_ne rfl))⟩⟩
    show u.regs.gpr .rax = v
    rw [hax, res_win (by rw [hv']; exact horacle _ _)]


/-- On the Windows platform the selector refuses a constant `write` buffer of `2^31` bytes or
more, so every length it passes to `WriteFile` fits its 32-bit length argument. -/
theorem len_write_win {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {ms : String}
    {rt : Rt} {Ps : Lin.Prog} : ∀ P i pc fn x o bs b d,
    (selector k c mb lvo (plat rt) ms Ps).instr P i pc fn (.ext "write" false x [.word o, .bytes bs]) =
      .ok (b, d) → (selOps k c mb (plat rt)).lenOk bs.length := by
  intro P i pc fn x o bs b d h
  change selInstr k c mb lvo P i pc fn (.ext "write" false x [.word o, .bytes bs]) (plat rt) = _ at h
  simp only [selInstr] at h
  split at h
  · exact (plat rt).lenChk_ok _ (by assumption : _ ∧ _).2
  · cases h

/-- On the Windows platform the selector refuses a `write` or `read` of a data-region buffer
when the data region has `2^31` bytes or more, so every length within the region fits the
32-bit length argument of `WriteFile` and `ReadFile`. -/
theorem len_mem_win {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {ms : String}
    {rt : Rt} {Ps : Lin.Prog} : ∀ P i pc fn x o p l b d,
    ((selector k c mb lvo (plat rt) ms Ps).instr P i pc fn (.ext "write" false x [.word o, .mem p l]) =
        .ok (b, d) ∨
      (selector k c mb lvo (plat rt) ms Ps).instr P i pc fn (.ext "read" false x [.word o, .outMem p l]) =
        .ok (b, d)) →
    ∀ n, n ≤ P.mem → (selOps k c mb (plat rt)).lenOk n := by
  intro P i pc fn x o p l b d h n hn
  have hP : P.mem < 2 ^ 31 := (plat rt).lenChk_ok _ (by
    rcases h with h | h
    · exact ((sel_memTail (lvo := lvo) (P := P) (i := i) (pc := pc) (fn := fn) (Or.inl ⟨rfl, rfl, rfl⟩)).1 h).1
    · exact ((sel_memTail (lvo := lvo) (P := P) (i := i) (pc := pc) (fn := fn) (Or.inr ⟨rfl, rfl, rfl⟩)).1 h).1)
  show n < 2 ^ 31
  omega

/-- The system-call code of the Windows platform satisfies `PlatOk`. -/
theorem platOk_win : PlatOk (plat {}) where
  pos := ⟨by decide, by decide⟩
  sys := sysCall_win
  len_write := len_write_win
  len_mem := len_mem_win
  len_one := show 1 < 2 ^ 31 by decide

end Millipede.X64.Win
