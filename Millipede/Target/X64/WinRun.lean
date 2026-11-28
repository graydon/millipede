module

public import Millipede.Target.X64.WinInit

@[expose] public section

/-!
# Runs of the Windows system-call routine

A call of `mp_win_sys` runs the routine and the model functions of `k32Page` from memory. Most of
their instructions fall through to the next one, so the run is composed of stretches of such
instructions joined by the jumps, the returns and the system call. `go` executes a stretch and
fails unless every instruction falls through and every state after one satisfies a test `q`,
which the run of a system call takes to be the stack window below the caller's `rsp`. `go_leg`
turns a stretch that `go` completes into machine steps, given its bytes at `rip`, and `Run`
records such steps together with the fact that memory changed only by stores.
-/

namespace Millipede.X64.Win

set_option allowUnsafeReducibility true in
attribute [local reducible] isa

/-! ## Runs -/

/-- A run of `n` machine steps of the Linux machine from `s` at clock `c` to `s'`, every state of
which satisfies `Q`, that changes memory only by stores. -/
def Run (ω : Oracle) (Q : State → Prop) (s : State) (c n : Nat) (s' : State) : Prop :=
  Sel.Leg (A := arch) linux ω Q s c n s' ∧ Memory.Frame s.mem s'.mem

theorem Run.trans {ω : Oracle} {Q : State → Prop} {s s₁ s₂ : State} {c n₁ n₂ : Nat}
    (h₁ : Run ω Q s c n₁ s₁) (h₂ : Run ω Q s₁ (c + n₁) n₂ s₂) : Run ω Q s c (n₁ + n₂) s₂ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem Run.mono {ω : Oracle} {Q Q' : State → Prop} {s s' : State} {c n : Nat}
    (hQ : ∀ x, Q x → Q' x) (h : Run ω Q s c n s') : Run ω Q' s c n s' :=
  ⟨h.1.mono hQ, h.2⟩

/-- One machine step that executes the instruction encoded at `rip`, from and to states that
satisfy `Q`, is a run. -/
theorem run_one {ω : Oracle} {Q : State → Prop} {s s' : State} {i : Instr} (c : Nat)
    (hh : s.world.halted = false) (hc : s.mem.CodeAt s.regs.rip (encode i))
    (hx : exec (linux.trap ω) i (encode i).length s = some s') (hQ : Q s) (hQ' : Q s') :
    Run ω Q s c 1 s' :=
  ⟨Sel.Leg.one (step_exec hh hc hx) hQ hQ',
    (laws.exec_respects (linux.trap ω) i _ s s' (linux.trap_respects ω) hx).1⟩

/-- Executes `is` from `s`, provided that the world has not halted before an instruction, that
every instruction falls through to the next and that every state after one satisfies `q`. -/
def go (ω : Oracle) (q : State → Bool) : List Instr → State → Option State
  | [], s => some s
  | i :: is, s =>
    if s.world.halted then none else
    match exec (linux.trap ω) i (encode i).length s with
    | some s₁ =>
      if s₁.regs.rip = s.regs.rip + UInt64.ofNat (encode i).length ∧ q s₁ = true then go ω q is s₁
      else none
    | none => none

@[simp] theorem go_nil (ω : Oracle) (q : State → Bool) (s : State) : go ω q [] s = some s := rfl

theorem go_cons {ω : Oracle} {q : State → Bool} {i : Instr} {is : List Instr} {s s₁ : State}
    (hh : s.world.halted = false) (hx : exec (linux.trap ω) i (encode i).length s = some s₁)
    (hpc : s₁.regs.rip = s.regs.rip + UInt64.ofNat (encode i).length) (hq : q s₁ = true) :
    go ω q (i :: is) s = go ω q is s₁ := by
  simp only [go, hh, hx, Bool.false_eq_true, ite_false]
  exact ite_eq_left_iff.mpr fun h => absurd ⟨hpc, hq⟩ h

theorem go_append (ω : Oracle) (q : State → Bool) : ∀ (xs ys : List Instr) (s : State),
    go ω q (xs ++ ys) s = (go ω q xs s).bind (go ω q ys)
  | [], _, _ => rfl
  | x :: xs, ys, s => by
    simp only [List.cons_append, go]
    split
    · rfl
    · cases exec (linux.trap ω) x (encode x).length s with
      | none => rfl
      | some s₁ =>
        simp only
        split
        · exact go_append ω q xs ys s₁
        · rfl

/-- A stretch that `go` completes from a state that satisfies `q`, whose instructions are at
`rip` in W^X memory, is a run of one step per instruction, every state of which satisfies `q`,
and it ends after the stretch. -/
theorem go_leg {ω : Oracle} {q : State → Bool} : ∀ {is : List Instr} {s s' : State} (c : Nat),
    s.mem.WxorX → s.mem.CodeAt s.regs.rip (is.flatMap encode) → q s = true →
    go ω q is s = some s' →
    Run ω (fun x => q x = true) s c is.length s' ∧
      s'.regs.rip = s.regs.rip + UInt64.ofNat (is.flatMap encode).length
  | [], s, s', c, _, _, hq, h => by
    cases h
    exact ⟨⟨⟨rfl, Sel.RunAll.zero hq⟩, Memory.Frame.refl _⟩, by simp⟩
  | i :: is, s, s', c, hwx, hc, hq, h => by
    simp only [go] at h
    split at h
    · cases h
    · rename_i hh
      cases hx : exec (linux.trap ω) i (encode i).length s with
      | none => rw [hx] at h; cases h
      | some s₁ =>
        rw [hx] at h
        simp only at h
        split at h
        · rename_i hps
          obtain ⟨hpc, hq₁⟩ := hps
          rw [List.flatMap_cons] at hc
          obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hc
          have hR₁ := run_one (Q := fun x => q x = true) c (by simpa using hh) hc₁ hx hq hq₁
          obtain ⟨hR₂, hpc'⟩ := go_leg (c := c + 1) (hR₁.2.wxorx hwx)
            (by rw [hpc]; exact Sel.codeAt_frame hwx hR₁.2 _ _ hc₂) hq₁ h
          refine ⟨?_, ?_⟩
          · rw [List.length_cons, Nat.add_comm]; exact hR₁.trans hR₂
          · rw [hpc', hpc, List.flatMap_cons, List.length_append, UInt64.add_assoc,
              ← UInt64.ofNat_add]
        · cases h

/-- A stretch that `go` completes from a state whose memory arose by stores from the W^X memory
`m` that holds its code. -/
theorem run_go {ω : Oracle} {q : State → Bool} {m : Memory} {is : List Instr} {s s' : State}
    (c : Nat) (hwx : m.WxorX) (hF : Memory.Frame m s.mem)
    (hc : m.CodeAt s.regs.rip (is.flatMap encode)) (hq : q s = true) (hg : go ω q is s = some s') :
    Run ω (fun x => q x = true) s c is.length s' ∧
      s'.regs.rip = s.regs.rip + UInt64.ofNat (is.flatMap encode).length :=
  go_leg c (hF.wxorx hwx) (Sel.codeAt_frame hwx hF _ _ hc) hq hg

/-- One instruction in the same setting as `run_go`, which need not fall through. -/
theorem run_one' {ω : Oracle} {Q : State → Prop} {m : Memory} {i : Instr} {s s' : State} (c : Nat)
    (hwx : m.WxorX) (hF : Memory.Frame m s.mem) (hh : s.world.halted = false)
    (hc : m.CodeAt s.regs.rip (encode i))
    (hx : exec (linux.trap ω) i (encode i).length s = some s') (hQ : Q s) (hQ' : Q s') :
    Run ω Q s c 1 s' :=
  run_one c hh (Sel.codeAt_frame hwx hF _ _ hc) hx hQ hQ'

/-- The bytes of `xs ++ ys` at `q` are those of `xs` at `q` and of `ys` after them. -/
theorem code_split {m : Memory} {q : UInt64} {xs ys : List Instr}
    (h : m.CodeAt q ((xs ++ ys).flatMap encode)) :
    m.CodeAt q (xs.flatMap encode) ∧
      m.CodeAt (q + UInt64.ofNat (xs.flatMap encode).length) (ys.flatMap encode) := by
  rw [List.flatMap_append] at h
  exact Sel.codeAt_append _ _ _ _ h

/-! ## Words of the stack region at any address

The routine aligns `rsp` to 16 bytes, so its frame words need not be words `wa lo k` of the stack
region. They are addressed here by any address `a` whose eight bytes lie in the region. -/

theorem ofNat_toNat_sub {lo : Nat} {a : UInt64} (h : lo ≤ a.toNat) : a = UInt64.ofNat (lo + (a.toNat - lo)) := by
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_ofNat']; have := a.toNat_lt; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem canon_reg {lo N e : Nat} (hR : lo + 8 * N ≤ 2 ^ 47) (he : e + 8 ≤ 8 * N) :
    canonical (UInt64.ofNat (lo + e)) = true ∧ canonical (UInt64.ofNat (lo + e) + 7) = true := by
  constructor
  · apply canonical_lt; simp only [UInt64.toNat_ofNat']; omega
  · apply canonical_lt
    rw [show (7 : UInt64) = UInt64.ofNat 7 from rfl, ← UInt64.ofNat_add, UInt64.toNat_ofNat']; omega

/-- A word load from the stack region succeeds. -/
theorem load_at {m : Memory} {lo N : Nat} {a : UInt64} (hR : Sel.Region m lo N) (h₁ : lo ≤ a.toNat)
    (h₂ : a.toNat + 8 ≤ lo + 8 * N) : load64 m a = some (decodeLE (Sel.bytesFrom m a 8)) := by
  rw [ofNat_toNat_sub h₁]
  obtain ⟨c1, c2⟩ := canon_reg (e := a.toNat - lo) hR.top (by omega)
  have hr : ∀ i, i < 8 → m.readable (UInt64.ofNat (lo + (a.toNat - lo)) + UInt64.ofNat i) = true := by
    intro i hi
    rw [← UInt64.ofNat_add, Nat.add_assoc]; exact (hR.rw _ (by omega)).1
  simp only [load64, c1, c2, Bool.and_self, ite_true, Memory.readWord, Sel.read_eq m 8 _ hr]
  rfl

/-- `m'` has the bytes of `m` at every address outside `[lo, hi)`. -/
def Keeps (m m' : Memory) (lo hi : Nat) : Prop :=
  ∀ y : UInt64, y.toNat < lo ∨ hi ≤ y.toNat → m'.bytes y = m.bytes y

theorem Keeps.trans {m₁ m₂ m₃ : Memory} {lo hi : Nat} (h₁ : Keeps m₁ m₂ lo hi) (h₂ : Keeps m₂ m₃ lo hi) :
    Keeps m₁ m₃ lo hi := fun y hy => (h₂ y hy).trans (h₁ y hy)

theorem Keeps.mono {m m' : Memory} {a b lo hi : Nat} (h : Keeps m m' a b) (ha : lo ≤ a) (hb : b ≤ hi) :
    Keeps m m' lo hi := fun y hy => h y (by omega)

/-- `n` bytes at `b` outside `[lo, hi)` are kept. -/
theorem Keeps.bytesFrom {m m' : Memory} {lo hi n : Nat} {b : UInt64} (h : Keeps m m' lo hi)
    (hb : b.toNat + n ≤ lo ∨ hi ≤ b.toNat) (hn : b.toNat + n ≤ 2 ^ 64) :
    Sel.bytesFrom m' b n = Sel.bytesFrom m b n :=
  Sel.bytesFrom_congr _ _ _ _ fun i hi => h _ (by
    rw [← UInt64.ofNat_toNat (x := b), ← UInt64.ofNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]; omega)

/-- A word store to the stack region succeeds, keeps the region, writes the word and changes no
byte outside it. -/
theorem store_at {m : Memory} {lo N : Nat} {a : UInt64} (hR : Sel.Region m lo N) (h₁ : lo ≤ a.toNat)
    (h₂ : a.toNat + 8 ≤ lo + 8 * N) (v : UInt64) :
    ∃ m', store64 m a v = some m' ∧ Sel.Region m' lo N ∧ Memory.Frame m m' ∧
      Sel.bytesFrom m' a 8 = natBytes 8 v.toNat ∧ Keeps m m' a.toNat (a.toNat + 8) := by
  have ha := ofNat_toNat_sub h₁
  obtain ⟨c1, c2⟩ := canon_reg (e := a.toNat - lo) hR.top (by omega)
  rw [← ha] at c1 c2
  have hw : ∀ i, i < (natBytes 8 v.toNat).length → m.writable (a + UInt64.ofNat i) = true := by
    intro i hi
    rw [natBytes_length] at hi
    rw [ha, ← UInt64.ofNat_add, Nat.add_assoc]; exact (hR.rw _ (by omega)).2
  obtain ⟨m', hm'⟩ := Sel.write_some _ m _ hw
  have hF := Memory.write_frame _ _ _ _ hm'
  refine ⟨m', by simp only [store64, c1, c2, Bool.and_self, ite_true]; exact hm',
    Sel.region_frame hR hF, hF, ?_, fun y hy => ?_⟩
  · have := Sel.write_bytes_in _ _ _ _ (by rw [natBytes_length]; omega) hm'
    rwa [natBytes_length] at this
  · refine Sel.write_bytes_out _ _ _ _ _ hm' fun i hi e => ?_
    rw [natBytes_length] at hi
    have := congrArg UInt64.toNat e
    rw [ha, ← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hR.top; omega)] at this
    omega

/-! ## Resolved code -/

/-- Code that resolves and is in memory: its instructions' bytes are at `a`. -/
theorem code_of_seq {m : Memory} {ρ : Asm.Ref → Option UInt64} {a : UInt64} {sis : List SI}
    (h : Sel.SeqAt (A := arch) m ρ a sis) :
    ∃ is, Asm.resolveAt arch ρ a sis = some is ∧ m.CodeAt a (is.flatMap encode) := by
  obtain ⟨is, code, hr, he, hc⟩ := h
  rw [encodeAll_eq] at he
  cases he
  exact ⟨is, hr, hc⟩

/-- The length of `lea d, [rip + disp32]`. -/
def leaLen (d : Reg) : Nat := (encode (.lea d (.rip 0))).length

theorem leaLen_eq (d : Reg) : leaLen d = 7 := by cases d <;> rfl

/-- A resolved `lea` of a reference `r` at `q`, followed by `ys`. -/
theorem res_lea {ρ : Asm.Ref → Option UInt64} {q : UInt64} {d : Reg} {r : Asm.Ref} {ys : List SI}
    {is : List Instr} (h : Asm.resolveAt arch ρ q (.lea d r :: ys) = some is) :
    ∃ T x is', ρ r = some T ∧ q + 7 + sext32 x = T ∧ is = .lea d (.rip x) :: is' ∧
      Asm.resolveAt arch ρ (q + 7) ys = some is' := by
  obtain ⟨i, is', h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv h
  simp only [arch, SI.resolve] at h₁
  obtain ⟨T, hT, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h₁
  have e : UInt64.ofNat (encode (.lea d (.rip 0))).length = 7 := by
    rw [← leaLen, leaLen_eq]; rfl
  rw [e] at hx
  refine ⟨T, x, is', hT, rel32_spec hx, rfl, ?_⟩
  simpa [arch, SI.size, e] using h₂

/-- A resolved `jcc` to a reference `r` at `q`, followed by `ys`. -/
theorem res_jcc {ρ : Asm.Ref → Option UInt64} {q : UInt64} {c : Cond} {r : Asm.Ref} {ys : List SI}
    {is : List Instr} (h : Asm.resolveAt arch ρ q (.jcc c r :: ys) = some is) :
    ∃ T x is', ρ r = some T ∧ q + 6 + sext32 x = T ∧ is = .jcc c x :: is' ∧
      Asm.resolveAt arch ρ (q + 6) ys = some is' := by
  obtain ⟨i, is', h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv h
  simp only [arch, SI.resolve] at h₁
  obtain ⟨T, hT, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h₁
  exact ⟨T, x, is', hT, rel32_spec hx, rfl, by simpa [arch, SI.size] using h₂⟩

/-! ## The routine's code -/

/-- Plain instructions, a `jcc` to `r` and plain instructions resolve at `q` to themselves and
the `jcc` with the displacement that reaches `r`'s address. -/
theorem res_opsJcc {ρ : Asm.Ref → Option UInt64} {q : UInt64} {xs ys : List Instr} {c : Cond}
    {r : Asm.Ref} {is : List Instr} (h : Asm.resolveAt arch ρ q (ops xs ++ [.jcc c r] ++ ops ys) = some is) :
    ∃ T x, ρ r = some T ∧ q + UInt64.ofNat (xs.flatMap encode).length + 6 + sext32 x = T ∧
      is = xs ++ [.jcc c x] ++ ys := by
  rw [List.append_assoc] at h
  obtain ⟨is₁, rfl, h₁⟩ := resolveAt_ops_append xs _ _ _ h
  obtain ⟨T, x, is₂, hT, hx, rfl, h₂⟩ := res_jcc h₁
  cases resolveAt_ops_inv h₂
  exact ⟨T, x, hT, hx, by simp⟩

/-- Plain instructions and `callRax back` resolve at `q` to themselves and the `lea` of the
return address. -/
theorem res_opsCall {ρ : Asm.Ref → Option UInt64} {q : UInt64} {xs : List Instr} {back : Nat}
    {is : List Instr} (h : Asm.resolveAt arch ρ q (ops xs ++ callRax back) = some is) :
    ∃ T x, ρ (.label back) = some T ∧ q + UInt64.ofNat (xs.flatMap encode).length + 7 + sext32 x = T ∧
      is = xs ++ [.lea .r11 (.rip x), .push .r11, .push .rax, .ret] := by
  obtain ⟨is₁, rfl, h₁⟩ := resolveAt_ops_append xs _ _ _ h
  obtain ⟨T, x, is₂, hT, hx, rfl, h₂⟩ := res_lea h₁
  cases resolveAt_ops_inv (is := [.push .r11, .push .rax, .ret]) h₂
  exact ⟨T, x, hT, hx, rfl⟩

/-- The entry of the routine up to the `lea` of `mp_win_end`: the saves, the alignment and the
frame. -/
def entryA : List Instr :=
  [.push .rbp, .movRR .rbp .rsp, .push .rbx, .push .r8, .push .r9, .push .r10,
    .aluRI .and .rsp 0xFFFFFFF0, .aluRI .sub .rsp 80]

/-- The import section's address from that of `mp_win_end`, and the test of `exit`. -/
def entryB : List Instr := [.aluRI .add .rbx 4111, .aluRI .and .rbx 0xFFFFF000, .aluRI .cmp .rax 60]

/-- The saves of the call number, buffer and length, and the argument of `GetStdHandle`. -/
def entryC : List Instr :=
  [.store (fr 48) .rax, .store (fr 56) .rsi, .store (fr 64) .rdx, .movRI .rcx (0 - 10),
    .aluRR .sub .rcx .rdi]

/-- The entry of the routine at `a` resolves to its instructions, with the address `D` of
`mp_win_end`, the target `T₅` of the jump to block 5 and the return address `T₀`, block 0. -/
theorem res_entry {ρ : Asm.Ref → Option UInt64} {a : UInt64} {is : List Instr}
    (h : Asm.resolveAt arch ρ a (sysFn {}).entry = some is) :
    ∃ D T₅ T₀ xD x₅ x₀, ρ (.sym endSym) = some D ∧ a + 32 + sext32 xD = D ∧
      ρ (.label 5) = some T₅ ∧ a + 59 + sext32 x₅ = T₅ ∧
      ρ (.label 0) = some T₀ ∧ a + 110 + sext32 x₀ = T₀ ∧
      is = entryA ++ [.lea .rbx (.rip xD)] ++ entryB ++ [.jcc .e x₅] ++ entryC ++
        [.load .rax (slotMem {} 1), .lea .r11 (.rip x₀), .push .r11, .push .rax, .ret] := by
  simp only [sysFn, callSlot, callRax, ops, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨is₁, rfl, h₁⟩ := resolveAt_ops_append entryA _ _ _ h
  obtain ⟨D, xD, is₂, hD, hxD, rfl, h₂⟩ := res_lea h₁
  obtain ⟨is₃, rfl, h₃⟩ := resolveAt_ops_append entryB _ _ _ h₂
  obtain ⟨T₅, x₅, is₄, hT₅, hx₅, rfl, h₄⟩ := res_jcc h₃
  obtain ⟨is₅, rfl, h₅⟩ := resolveAt_ops_append (entryC ++ [.load .rax (slotMem {} 1)]) _ _ _ h₄
  obtain ⟨T₀, x₀, is₆, hT₀, hx₀, rfl, h₆⟩ := res_lea h₅
  have := resolveAt_ops_inv (is := [.push .r11, .push .rax, .ret]) (by simpa using h₆)
  subst this
  refine ⟨D, T₅, T₀, xD, x₅, x₀, hD, ?_, hT₅, ?_, hT₀, ?_, by simp [entryC]⟩
  · rw [← hxD, show (entryA.flatMap encode).length = 25 from rfl]; grind
  · rw [← hx₅, show (entryA.flatMap encode).length = 25 from rfl,
      show (entryB.flatMap encode).length = 21 from rfl]; grind
  · rw [← hx₀, show (entryA.flatMap encode).length = 25 from rfl,
      show (entryB.flatMap encode).length = 21 from rfl,
      show ((entryC ++ [Instr.load Reg.rax (slotMem {} 1)]).flatMap encode).length = 44 from rfl]; grind

/-- What a run of the routine at `a₀` relies on: the W^X memory `m` that the run starts from holds
the routine's code, resolved with the symbol map `σ`, and satisfies `Sys`. -/
structure Ctx (σ : String → Option UInt64) (m : Memory) (a₀ : UInt64) : Prop where
  wx : m.WxorX
  sys : Sys σ m
  entry : Sel.SeqAt (A := arch) m ((sysFn {}).refAddr σ a₀) a₀ (sysFn {}).entry
  blocks : ∀ l b, (sysFn {}).blocks[l]? = some b →
    Sel.SeqAt (A := arch) m ((sysFn {}).refAddr σ a₀) (a₀ + UInt64.ofNat ((sysFn {}).labelOff l)) b

theorem labelOff_sys : (sysFn {}).labelOff 0 = 114 ∧ (sysFn {}).labelOff 1 = 155 ∧
    (sysFn {}).labelOff 2 = 222 ∧ (sysFn {}).labelOff 3 = 233 ∧ (sysFn {}).labelOff 4 = 277 ∧
    (sysFn {}).labelOff 5 = 293 ∧ (sysFn {}).labelOff 6 = 314 := by decide

theorem label_sys {σ : String → Option UInt64} {a₀ : UInt64} {l : Nat} (hl : l ≤ 7) {T : UInt64}
    (h : (sysFn {}).refAddr σ a₀ (.label l) = some T) : T = a₀ + UInt64.ofNat ((sysFn {}).labelOff l) := by
  rw [Sel.label_addr hl] at h; exact (Option.some.inj h).symm

/-- The resolved entry of the routine. -/
def entryIs (xD x₅ x₀ : UInt32) : List Instr :=
  entryA ++ [.lea .rbx (.rip xD)] ++ entryB ++ [.jcc .e x₅] ++ entryC ++
    [.load .rax (slotMem {} 1), .lea .r11 (.rip x₀), .push .r11, .push .rax, .ret]

/-- The routine's entry at `a₀`: the address `D` of `mp_win_end`, the displacements of the `lea`
of `D`, of the jump to block 5 and of the return address, block 0, and the instructions' bytes. -/
theorem Ctx.entryCode {σ : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx σ m a₀) :
    ∃ D xD x₅ x₀, σ endSym = some D ∧ a₀ + 32 + sext32 xD = D ∧
      a₀ + 59 + sext32 x₅ = a₀ + 293 ∧ a₀ + 110 + sext32 x₀ = a₀ + 114 ∧
      m.CodeAt a₀ ((entryIs xD x₅ x₀).flatMap encode) := by
  obtain ⟨is, hr, hcd⟩ := code_of_seq hc.entry
  obtain ⟨D, T₅, T₀, xD, x₅, x₀, hD, h1, hT₅, h2, hT₀, h3, rfl⟩ := res_entry hr
  rw [label_sys (by decide) hT₅, labelOff_sys.2.2.2.2.2.1] at h2
  rw [label_sys (by decide) hT₀, labelOff_sys.1] at h3
  exact ⟨D, xD, x₅, x₀, by simpa [Asm.Fn.refAddr] using hD, h1, h2, h3, hcd⟩

/-! ## The entry -/

/-- Whether the state's `rsp` is at most `sysStack` bytes below `sp0`. -/
def inWin (sp0 : UInt64) (x : State) : Bool := decide ((sp0 - x.regs.gpr .rsp).toNat ≤ sysStack)

/-- The stack pointer after the entry's saves, alignment and frame, from the caller's `sp0`. -/
def frameSp (sp0 : UInt64) : UInt64 := ((sp0 - 48) &&& 0xFFFFFFFFFFFFFFF0) - 80

theorem and16 (x : UInt64) : (x &&& 0xFFFFFFFFFFFFFFF0).toNat = x.toNat / 16 * 16 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFFFFFFFFF0 : UInt64).toNat = (2 ^ 60 - 1) <<< 4 from rfl]
  have hx := x.toNat_lt
  generalize x.toNat = n at hx ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show n / 16 * 16 = (n >>> 4) <<< 4 by
    simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h : 4 ≤ i <;> simp [h]
  intro hb
  refine Nat.lt_of_not_le fun hc => ?_
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))] at hb
  cases hb

theorem toNat_sub' {x d : UInt64} (h : d.toNat ≤ x.toNat) : (x - d).toNat = x.toNat - d.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem alignSp_toNat {sp0 : UInt64} (h : 128 ≤ sp0.toNat) :
    ((sp0 - 48) &&& 0xFFFFFFFFFFFFFFF0).toNat = (sp0.toNat - 48) / 16 * 16 := by
  rw [and16, toNat_sub' (by simp; omega)]; rfl

theorem frameSp_toNat {sp0 : UInt64} (h : 128 ≤ sp0.toNat) :
    (frameSp sp0).toNat = (sp0.toNat - 48) / 16 * 16 - 80 := by
  rw [frameSp, toNat_sub' (by rw [alignSp_toNat h]; simp; omega), alignSp_toNat h]
  rfl

theorem win_align {sp0 : UInt64} (h : 128 ≤ sp0.toNat) :
    (sp0 - ((sp0 - 48) &&& 0xFFFFFFFFFFFFFFF0)).toNat ≤ 159 := by
  rw [toNat_sub' (by rw [alignSp_toNat h]; omega), alignSp_toNat h]; omega

theorem win_frame {sp0 : UInt64} (h : 128 ≤ sp0.toNat) : (sp0 - frameSp sp0).toNat ≤ 159 := by
  rw [toNat_sub' (by rw [frameSp_toNat h]; omega), frameSp_toNat h]; omega

theorem sub_sub_eq (x a b : UInt64) : x - a - b = x - (a + b) := by grind

theorem sub_sub_self (x d : UInt64) : x - (x - d) = d := by grind

/-- A step of a stretch whose end satisfies `P`. -/
theorem go_ex {ω : Oracle} {q : State → Bool} {P : State → Prop} {i : Instr} {is : List Instr}
    {s s₁ : State} (hh : s.world.halted = false) (hx : exec (linux.trap ω) i (encode i).length s = some s₁)
    (hpc : s₁.regs.rip = s.regs.rip + UInt64.ofNat (encode i).length) (hq : q s₁ = true)
    (h : ∃ u, go ω q is s₁ = some u ∧ P u) : ∃ u, go ω q (i :: is) s = some u ∧ P u := by
  rw [go_cons hh hx hpc hq]; exact h

/-- A `push` in a stretch whose end satisfies `P`. -/
theorem go_push {ω : Oracle} {q : State → Bool} {P : State → Prop} {r : Reg} {is : List Instr}
    {s : State} {m' : Memory} (hh : s.world.halted = false)
    (hs : store64 s.mem (s.regs.gpr .rsp - 8) (s.regs.gpr r) = some m')
    (hq : q { s with mem := m', regs := { s.regs.set .rsp (s.regs.gpr .rsp - 8) with
      rip := s.regs.rip + UInt64.ofNat (encode (.push r)).length } } = true)
    (h : ∃ u, go ω q is { s with mem := m', regs := { s.regs.set .rsp (s.regs.gpr .rsp - 8) with
      rip := s.regs.rip + UInt64.ofNat (encode (.push r)).length } } = some u ∧ P u) :
    ∃ u, go ω q (.push r :: is) s = some u ∧ P u :=
  go_ex hh (by simp [exec, hs]) rfl hq h

/-- The registers the routine saves, in the order of their pushes. -/
def savedRegs : List Reg := [.rbp, .rbx, .r8, .r9, .r10]

/-- The registers `r` saved on the stack below the return address at `sp0 - 8`. -/
def Saved (mem : Memory) (sp0 : UInt64) (r : Regs) : Prop :=
  ∀ k < 5, Sel.bytesFrom mem (sp0 - UInt64.ofNat (16 + 8 * k)) 8 =
    natBytes 8 (r.gpr (savedRegs.getD k .rax)).toNat

/-- The entry up to the `lea` of `mp_win_end`: the five saves, the alignment of `rsp` and the
80-byte frame. Only the saves' bytes change, below the return address at `sp0 - 8`. -/
theorem run_entryA {ω : Oracle} {σ : String → Option UInt64} {m : Memory} {a₀ : UInt64}
    {lo N : Nat} {sp0 : UInt64} {u : State} (hc : Ctx σ m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀) (hsp : u.regs.gpr .rsp = sp0 - 8)
    (hR : Sel.Region u.mem lo N) (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (c : Nat) :
    ∃ u', Run ω (fun x => inWin sp0 x = true) u c 8 u' ∧ u'.regs.rip = a₀ + 25 ∧
      u'.regs.gpr .rbp = sp0 - 16 ∧ u'.regs.gpr .rsp = frameSp sp0 ∧
      (∀ r, r ≠ .rsp → r ≠ .rbp → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      Sel.Region u'.mem lo N ∧ Saved u'.mem sp0 u.regs ∧
      Keeps u.mem u'.mem (sp0.toNat - 48) (sp0.toNat - 8) := by
  obtain ⟨_, xD, x₅, x₀, -, -, -, -, hcd⟩ := hc.entryCode
  simp only [entryIs, List.append_assoc] at hcd
  have hcA := (code_split hcd).1
  have hT := hR.top
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  clear hlo
  have t : ∀ d : Nat, d ≤ 159 → (sp0 - UInt64.ofNat d).toNat = sp0.toNat - d := fun d hd => by
    rw [toNat_sub' (x := sp0) (d := UInt64.ofNat d) (by simp; omega)]; simp; omega
  obtain ⟨m1, hs1, hR1, hF1, hb1, ho1⟩ := store_at hR (a := sp0 - 16)
    (by rw [show (sp0 - 16).toNat = _ from t 16 (by omega)]; omega)
    (by rw [show (sp0 - 16).toNat = _ from t 16 (by omega)]; omega) (u.regs.gpr .rbp)
  obtain ⟨m2, hs2, hR2, hF2, hb2, ho2⟩ := store_at hR1 (a := sp0 - 24)
    (by rw [show (sp0 - 24).toNat = _ from t 24 (by omega)]; omega)
    (by rw [show (sp0 - 24).toNat = _ from t 24 (by omega)]; omega) (u.regs.gpr .rbx)
  obtain ⟨m3, hs3, hR3, hF3, hb3, ho3⟩ := store_at hR2 (a := sp0 - 32)
    (by rw [show (sp0 - 32).toNat = _ from t 32 (by omega)]; omega)
    (by rw [show (sp0 - 32).toNat = _ from t 32 (by omega)]; omega) (u.regs.gpr .r8)
  obtain ⟨m4, hs4, hR4, hF4, hb4, ho4⟩ := store_at hR3 (a := sp0 - 40)
    (by rw [show (sp0 - 40).toNat = _ from t 40 (by omega)]; omega)
    (by rw [show (sp0 - 40).toNat = _ from t 40 (by omega)]; omega) (u.regs.gpr .r9)
  obtain ⟨m5, hs5, hR5, hF5, hb5, ho5⟩ := store_at hR4 (a := sp0 - 48)
    (by rw [show (sp0 - 48).toNat = _ from t 48 (by omega)]; omega)
    (by rw [show (sp0 - 48).toNat = _ from t 48 (by omega)]; omega) (u.regs.gpr .r10)
  have e1 : sext32 0xFFFFFFF0 = 0xFFFFFFFFFFFFFFF0 := by decide
  have e2 : sext32 80 = 80 := by decide
  have st : ∀ {mm mm' : Memory} {a a' v v' : UInt64}, store64 mm a v = some mm' → a' = a → v' = v →
      store64 mm a' v' = some mm' := by intros; subst_vars; assumption
  have hg : ∃ u', go ω (inWin sp0) entryA u = some u' ∧ u'.regs.rip = u.regs.rip + 25 ∧
      u'.regs.gpr .rbp = sp0 - 16 ∧ u'.regs.gpr .rsp = frameSp sp0 ∧
      (∀ r, r ≠ .rsp → r ≠ .rbp → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      u'.mem = m5 := by
    unfold entryA
    refine go_push hh (st hs1 (by simp [hsp]; grind) (by simp)) (by simp [inWin, hsp, sysStack, sub_sub_eq, sub_sub_self]) ?_
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, hsp, sysStack, sub_sub_eq, sub_sub_self]) ?_
    refine go_push hh (st hs2 (by simp [hsp]; grind) (by simp))
      (by simp [inWin, State.withRegs, hsp, sysStack, sub_sub_eq, sub_sub_self]) ?_
    refine go_push hh (st hs3 (by simp [hsp]; grind) (by simp))
      (by simp [inWin, State.withRegs, hsp, sysStack, sub_sub_eq, sub_sub_self]) ?_
    refine go_push hh (st hs4 (by simp [hsp]; grind) (by simp))
      (by simp [inWin, State.withRegs, hsp, sysStack, sub_sub_eq, sub_sub_self]) ?_
    refine go_push hh (st hs5 (by simp [hsp]; grind) (by simp))
      (by simp [inWin, State.withRegs, hsp, sysStack, sub_sub_eq, sub_sub_self]) ?_
    refine go_ex hh rfl rfl (by
      simp [inWin, State.withRegs, hsp, sysStack, e1, Alu.writes, sub_sub_eq]
      exact win_align (by omega)) ?_
    refine go_ex hh rfl rfl (by
      simp [inWin, State.withRegs, hsp, sysStack, e1, e2, Alu.writes, sub_sub_eq]
      exact win_frame (by omega)) ?_
    refine ⟨_, rfl, ?_⟩
    simp [State.withRegs, hsp, e1, e2, Alu.writes, sub_sub_eq]
    exact ⟨by simp only [UInt64.add_assoc, ← UInt64.ofNat_add]; rfl, rfl,
      fun r h1 h2 => by simp [Regs.set, h1, h2]⟩
  obtain ⟨u', hg, hrip, hbp, hsp', hr, hw, hm⟩ := hg
  have hq : inWin sp0 u = true := by simp [inWin, hsp, sub_sub_self, sysStack]
  obtain ⟨hRun, -⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact hcA) hq hg
  have a16 : (sp0 - 16).toNat = sp0.toNat - 16 := t 16 (by omega)
  have a24 : (sp0 - 24).toNat = sp0.toNat - 24 := t 24 (by omega)
  have a32 : (sp0 - 32).toNat = sp0.toNat - 32 := t 32 (by omega)
  have a40 : (sp0 - 40).toNat = sp0.toNat - 40 := t 40 (by omega)
  have a48 : (sp0 - 48).toNat = sp0.toNat - 48 := t 48 (by omega)
  refine ⟨u', hRun, by rw [hrip, hp], hbp, hsp', hr, hw, hm ▸ hR5, ?_, ?_⟩
  · intro k hk
    rw [hm]
    obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    · show Sel.bytesFrom m5 (sp0 - 16) 8 = natBytes 8 (u.regs.gpr .rbp).toNat
      rw [ho5.bytesFrom (by omega) (by omega), ho4.bytesFrom (by omega) (by omega),
        ho3.bytesFrom (by omega) (by omega), ho2.bytesFrom (by omega) (by omega), hb1]
    · show Sel.bytesFrom m5 (sp0 - 24) 8 = natBytes 8 (u.regs.gpr .rbx).toNat
      rw [ho5.bytesFrom (by omega) (by omega), ho4.bytesFrom (by omega) (by omega),
        ho3.bytesFrom (by omega) (by omega), hb2]
    · show Sel.bytesFrom m5 (sp0 - 32) 8 = natBytes 8 (u.regs.gpr .r8).toNat
      rw [ho5.bytesFrom (by omega) (by omega), ho4.bytesFrom (by omega) (by omega), hb3]
    · show Sel.bytesFrom m5 (sp0 - 40) 8 = natBytes 8 (u.regs.gpr .r9).toNat
      rw [ho5.bytesFrom (by omega) (by omega), hb4]
    · exact hb5
  · rw [hm]
    exact (ho1.mono (by omega) (by omega)).trans <| (ho2.mono (by omega) (by omega)).trans <|
      (ho3.mono (by omega) (by omega)).trans <| (ho4.mono (by omega) (by omega)).trans <|
      ho5.mono (by omega) (by omega)

/-! ## The import slots -/

/-- Bytes that memory holds at `a` are the bytes read from `a`. -/
theorem bytesFrom_eq (m : Memory) : ∀ (l : List UInt8) (a : UInt64),
    (∀ i < l.length, m.bytes (a + UInt64.ofNat i) = l.getD i 0) → Sel.bytesFrom m a l.length = l
  | [], _, _ => rfl
  | x :: l, a, h => by
    have h0 := h 0 (by simp)
    rw [Sel.add_ofNat_zero] at h0
    simp only [List.length_cons, Sel.bytesFrom, h0, List.getD_cons_zero]
    rw [bytesFrom_eq m l (a + 1) fun i hi => by
      rw [Sel.add_one_ofNat]; simpa using h (i + 1) (by simp; omega)]

set_option maxRecDepth 20000 in
theorem iatBytes_slot : ∀ k < 4, ∀ i < 8,
    iatBytes.getD (8 * k + i) 0 = (natBytes 8 (k32Addr k).toNat).getD i 0 := by decide

/-- Import slot `k` of the routine, at `idataAt D + 80 + 8 k`, holds the address of model
function `k`. -/
theorem load_slot {σ : String → Option UInt64} {m : Memory} {D : UInt64} (hs : Sys σ m)
    (hD : σ endSym = some D) {k : Nat} (hk : k < 4) :
    load64 m (idataAt D + UInt64.ofNat (80 + 8 * k)) = some (k32Addr k) := by
  obtain ⟨hb, hG⟩ := hs.2 D hD
  have hl : iatBytes.length = 32 := rfl
  have h80 : iatOff = 80 := rfl
  rw [hl, h80] at hb
  rw [h80] at hG
  have ha : ∀ i, idataAt D + UInt64.ofNat (80 + 8 * k) + UInt64.ofNat i =
      idataAt D + UInt64.ofNat 80 + UInt64.ofNat (8 * k + i) := fun i => by
    simp only [UInt64.add_assoc, ← UInt64.ofNat_add, Nat.add_assoc]
  have hc : ∀ i, i ≤ 7 → canonical (idataAt D + UInt64.ofNat (80 + 8 * k) + UInt64.ofNat i) = true :=
    fun i hi => canonical_lt (by
      rw [← UInt64.ofNat_toNat (x := idataAt D), ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
  have hc0 := hc 0 (by omega)
  rw [Sel.add_ofNat_zero] at hc0
  unfold load64
  rw [hc0, show (7 : UInt64) = UInt64.ofNat 7 from rfl, hc 7 (by omega)]
  simp only [Bool.and_self, ite_true]
  rw [Memory.readWord, Sel.read_eq m 8 _ fun i hi => by rw [ha]; exact (hG _ (by omega)).1]
  have e := bytesFrom_eq m (natBytes 8 (k32Addr k).toNat) (idataAt D + UInt64.ofNat (80 + 8 * k))
    fun i hi => by
      rw [natBytes_length] at hi
      rw [ha, (hG _ (by omega)).2.2, iatBytes_slot k hk i hi]
  rw [natBytes_length] at e
  rw [e]; simp [decodeLE_natBytes8]

theorem ofNat_add3 (a : UInt64) (x y : Nat) : a + UInt64.ofNat x + UInt64.ofNat y = a + UInt64.ofNat (x + y) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

/-- The stretches of the routine's entry and their addresses. -/
theorem entry_parts {m : Memory} {a₀ : UInt64} {xD x₅ x₀ : UInt32}
    (h : m.CodeAt a₀ ((entryIs xD x₅ x₀).flatMap encode)) :
    m.CodeAt a₀ (entryA.flatMap encode) ∧
      m.CodeAt (a₀ + UInt64.ofNat 25) (([Instr.lea .rbx (.rip xD)] ++ entryB).flatMap encode) ∧
      m.CodeAt (a₀ + UInt64.ofNat 53) ([Instr.jcc .e x₅].flatMap encode) ∧
      m.CodeAt (a₀ + UInt64.ofNat 59) ((entryC ++ [Instr.load .rax (slotMem {} 1), .lea .r11 (.rip x₀),
        .push .r11, .push .rax]).flatMap encode) ∧
      m.CodeAt (a₀ + UInt64.ofNat 113) ([Instr.ret].flatMap encode) := by
  have e : entryIs xD x₅ x₀ = entryA ++ (([Instr.lea .rbx (.rip xD)] ++ entryB) ++ ([.jcc .e x₅] ++
      ((entryC ++ [.load .rax (slotMem {} 1), .lea .r11 (.rip x₀), .push .r11, .push .rax]) ++ [.ret]))) := by
    simp [entryIs]
  rw [e] at h
  obtain ⟨h1, r1⟩ := code_split h
  obtain ⟨h2, r2⟩ := code_split r1
  obtain ⟨h3, r3⟩ := code_split r2
  obtain ⟨h4, h5⟩ := code_split r3
  simp only [ofNat_add3] at h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The `lea` of `mp_win_end`, the rounding of its address up to the import section and the test
of `exit`, from the end of `run_entryA`. Only `rbx` and the flags change. -/
theorem run_entryB {ω : Oracle} {σ : String → Option UInt64} {m : Memory} {a₀ sp0 D : UInt64}
    {xD : UInt32} {u : State} (hc : Ctx σ m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 25) (hq : inWin sp0 u = true)
    (hcd : m.CodeAt (a₀ + UInt64.ofNat 25) (([Instr.lea .rbx (.rip xD)] ++ entryB).flatMap encode))
    (hxD : a₀ + 32 + sext32 xD = D) (c : Nat) :
    ∃ u', Run ω (fun x => inWin sp0 x = true) u c 4 u' ∧ u'.regs.rip = a₀ + UInt64.ofNat 53 ∧
      u'.regs.gpr .rbx = idataAt D ∧ (∀ r, r ≠ .rbx → u'.regs.gpr r = u.regs.gpr r) ∧
      u'.regs.flags = (Alu.eval .cmp (u.regs.gpr .rax) (sext32 60)).2 ∧ u'.mem = u.mem ∧
      u'.world = u.world := by
  have hg : ∃ u', go ω (inWin sp0) ([Instr.lea .rbx (.rip xD)] ++ entryB) u = some u' ∧
      u'.regs.gpr .rbx = idataAt D ∧ (∀ r, r ≠ .rbx → u'.regs.gpr r = u.regs.gpr r) ∧
      u'.regs.flags = (Alu.eval .cmp (u.regs.gpr .rax) (sext32 60)).2 ∧ u'.mem = u.mem ∧
      u'.world = u.world := by
    simp only [entryB, List.singleton_append]
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Alu.writes] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Alu.writes] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Alu.writes] using hq) ?_
    refine ⟨_, rfl, ?_⟩
    simp [State.withRegs, Alu.writes]
    refine ⟨?_, fun r hr => by simp [Regs.set, hr], by simp [Alu.eval]⟩
    simp only [Mem.addr, hp]
    rw [show (encode (Instr.lea Reg.rbx (Mem.rip xD))).length = 7 from rfl, ofNat_add3,
      show (a₀ + UInt64.ofNat (25 + 7) : UInt64) = a₀ + 32 from rfl, hxD, idataAt,
      show sext32 4111 = UInt64.ofNat (endSize + 4095) by decide,
      show sext32 4294963200 = 0xFFFFFFFFFFFFF000 by decide]
  obtain ⟨u', hg, hbx, hr, hfl, hm, hw⟩ := hg
  obtain ⟨hRun, hrip⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact hcd) hq hg
  refine ⟨u', hRun, by rw [hrip, hp, ofNat_add3]; rfl, hbx, hr, hfl, hm, hw⟩

/-- The test of `exit`: the entry's `je` to block 5 jumps when the call number is 60. -/
theorem run_jccE {ω : Oracle} {σ : String → Option UInt64} {m : Memory} {a₀ sp0 v : UInt64}
    {x₅ : UInt32} {u : State} (hc : Ctx σ m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 53) (hq : inWin sp0 u = true)
    (hfl : u.regs.flags = (Alu.eval .cmp v (sext32 60)).2)
    (hcd : m.CodeAt (a₀ + UInt64.ofNat 53) ([Instr.jcc .e x₅].flatMap encode))
    (hx₅ : a₀ + 59 + sext32 x₅ = a₀ + 293) (c : Nat) :
    Run ω (fun x => inWin sp0 x = true) u c 1 (u.jump (if v = 60 then a₀ + 293 else a₀ + 59)) := by
  have e : u.regs.rip + UInt64.ofNat (encode (.jcc .e x₅)).length = a₀ + 59 := by
    rw [hp, show (encode (.jcc .e x₅)).length = 6 from rfl, ofNat_add3]; rfl
  have hz : (v - sext32 60 == 0) = decide (v = 60) := by
    rw [show sext32 60 = 60 by decide]
    by_cases h : v = 60
    · simp [h]
    · simp [h]; intro h'; exact h (by grind)
  refine run_one' c hc.wx hF hh (by rw [hp]; simpa using hcd) ?_ hq hq
  simp only [exec, Cond.eval, hfl, Alu.eval, flagsOf, hz, e]
  by_cases h : v = 60 <;> simp [h, hx₅]

/-! ## The blocks -/

theorem Ctx.blockCode {σ : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx σ m a₀)
    (l : Nat) (hl : l < 7) :
    ∃ is, Asm.resolveAt arch ((sysFn {}).refAddr σ a₀) (a₀ + UInt64.ofNat ((sysFn {}).labelOff l))
      ((sysFn {}).blocks[l]'(by simp [sysFn]; omega)) = some is ∧
      m.CodeAt (a₀ + UInt64.ofNat ((sysFn {}).labelOff l)) (is.flatMap encode) :=
  code_of_seq (hc.blocks l _ (List.getElem?_eq_getElem _))

/-- Block 5, the call of `ExitProcess` through import slot 0, which returns to block 6. -/
theorem Ctx.block5 {σ : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx σ m a₀) :
    ∃ x, a₀ + UInt64.ofNat 293 +
        UInt64.ofNat ([Instr.movRR .rcx .rdi, .load .rax (slotMem {} 0)].flatMap encode).length + 7 +
        sext32 x = a₀ + UInt64.ofNat 314 ∧
      m.CodeAt (a₀ + UInt64.ofNat 293) (([Instr.movRR .rcx .rdi, .load .rax (slotMem {} 0)] ++
        [Instr.lea .r11 (.rip x), .push .r11, .push .rax, .ret]).flatMap encode) := by
  obtain ⟨is, hr, hcd⟩ := hc.blockCode 5 (by omega)
  rw [labelOff_sys.2.2.2.2.2.1] at hr hcd
  have e : (sysFn {}).blocks[5]'(by simp [sysFn]) =
      ops [Instr.movRR .rcx .rdi, .load .rax (slotMem {} 0)] ++ callRax 6 := rfl
  rw [e] at hr
  obtain ⟨T, x, hT, hx, rfl⟩ := res_opsCall hr
  rw [label_sys (by decide) hT, labelOff_sys.2.2.2.2.2.2] at hx
  exact ⟨x, hx, hcd⟩

end Millipede.X64.Win
