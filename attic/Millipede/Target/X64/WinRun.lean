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
def Run (oracle : Oracle) (Q : State → Prop) (s : State) (c n : Nat) (s' : State) : Prop :=
  Sel.Leg (A := arch) linux oracle Q s c n s' ∧ Memory.Frame s.mem s'.mem

theorem Run.trans {oracle : Oracle} {Q : State → Prop} {s s₁ s₂ : State} {c n₁ n₂ : Nat}
    (h₁ : Run oracle Q s c n₁ s₁) (h₂ : Run oracle Q s₁ (c + n₁) n₂ s₂) : Run oracle Q s c (n₁ + n₂) s₂ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem Run.mono {oracle : Oracle} {Q Q' : State → Prop} {s s' : State} {c n : Nat}
    (hQ : ∀ x, Q x → Q' x) (h : Run oracle Q s c n s') : Run oracle Q' s c n s' :=
  ⟨h.1.mono hQ, h.2⟩

/-- The last state of a run satisfies `Q`. -/
theorem Run.last {oracle : Oracle} {Q : State → Prop} {s s' : State} {c n : Nat} (h : Run oracle Q s c n s') :
    Q s' :=
  h.1.all n (Nat.le_refl _) _ h.1.run

/-- One machine step that executes the instruction encoded at `rip`, from and to states that
satisfy `Q`, is a run. -/
theorem run_one {oracle : Oracle} {Q : State → Prop} {s s' : State} {i : Instr} (c : Nat)
    (hh : s.world.halted = false) (hc : s.mem.CodeAt s.regs.rip (encode i))
    (hx : exec (linux.trap oracle) i (encode i).length s = some s') (hQ : Q s) (hQ' : Q s') :
    Run oracle Q s c 1 s' :=
  ⟨Sel.Leg.one (step_exec hh hc hx) hQ hQ',
    (laws.exec_respects (linux.trap oracle) i _ s s' (linux.trap_respects oracle) hx).1⟩

/-- Executes `is` from `s`, provided that the world has not halted before an instruction, that
every instruction falls through to the next and that every state after one satisfies `q`. -/
def go (oracle : Oracle) (q : State → Bool) : List Instr → State → Option State
  | [], s => some s
  | i :: is, s =>
    if s.world.halted then none else
    match exec (linux.trap oracle) i (encode i).length s with
    | some s₁ =>
      if s₁.regs.rip = s.regs.rip + UInt64.ofNat (encode i).length ∧ q s₁ = true then go oracle q is s₁
      else none
    | none => none

@[simp] theorem go_nil (oracle : Oracle) (q : State → Bool) (s : State) : go oracle q [] s = some s := rfl

theorem go_cons {oracle : Oracle} {q : State → Bool} {i : Instr} {is : List Instr} {s s₁ : State}
    (hh : s.world.halted = false) (hx : exec (linux.trap oracle) i (encode i).length s = some s₁)
    (hpc : s₁.regs.rip = s.regs.rip + UInt64.ofNat (encode i).length) (hq : q s₁ = true) :
    go oracle q (i :: is) s = go oracle q is s₁ := by
  simp only [go, hh, hx, Bool.false_eq_true, ite_false]
  exact ite_eq_left_iff.mpr fun h => absurd ⟨hpc, hq⟩ h

theorem go_append (oracle : Oracle) (q : State → Bool) : ∀ (xs ys : List Instr) (s : State),
    go oracle q (xs ++ ys) s = (go oracle q xs s).bind (go oracle q ys)
  | [], _, _ => rfl
  | x :: xs, ys, s => by
    simp only [List.cons_append, go]
    split
    · rfl
    · cases exec (linux.trap oracle) x (encode x).length s with
      | none => rfl
      | some s₁ =>
        simp only
        split
        · exact go_append oracle q xs ys s₁
        · rfl

/-- A stretch that `go` completes from a state that satisfies `q`, whose instructions are at
`rip` in W^X memory, is a run of one step per instruction, every state of which satisfies `q`,
and it ends after the stretch. -/
theorem go_leg {oracle : Oracle} {q : State → Bool} : ∀ {is : List Instr} {s s' : State} (c : Nat),
    s.mem.WxorX → s.mem.CodeAt s.regs.rip (is.flatMap encode) → q s = true →
    go oracle q is s = some s' →
    Run oracle (fun x => q x = true) s c is.length s' ∧
      s'.regs.rip = s.regs.rip + UInt64.ofNat (is.flatMap encode).length
  | [], s, s', c, _, _, hq, h => by
    cases h
    exact ⟨⟨⟨rfl, Sel.RunAll.zero hq⟩, Memory.Frame.refl _⟩, by simp⟩
  | i :: is, s, s', c, hwx, hc, hq, h => by
    simp only [go] at h
    split at h
    · cases h
    · rename_i hh
      cases hx : exec (linux.trap oracle) i (encode i).length s with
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
theorem run_go {oracle : Oracle} {q : State → Bool} {m : Memory} {is : List Instr} {s s' : State}
    (c : Nat) (hwx : m.WxorX) (hF : Memory.Frame m s.mem)
    (hc : m.CodeAt s.regs.rip (is.flatMap encode)) (hq : q s = true) (hg : go oracle q is s = some s') :
    Run oracle (fun x => q x = true) s c is.length s' ∧
      s'.regs.rip = s.regs.rip + UInt64.ofNat (is.flatMap encode).length :=
  go_leg c (hF.wxorx hwx) (Sel.codeAt_frame hwx hF _ _ hc) hq hg

/-- One instruction in the same setting as `run_go`, which need not fall through. -/
theorem run_one' {oracle : Oracle} {Q : State → Prop} {m : Memory} {i : Instr} {s s' : State} (c : Nat)
    (hwx : m.WxorX) (hF : Memory.Frame m s.mem) (hh : s.world.halted = false)
    (hc : m.CodeAt s.regs.rip (encode i))
    (hx : exec (linux.trap oracle) i (encode i).length s = some s') (hQ : Q s) (hQ' : Q s') :
    Run oracle Q s c 1 s' :=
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
theorem code_of_seq {m : Memory} {refAddr : Asm.Ref → Option UInt64} {a : UInt64} {sis : List SI}
    (h : Sel.SeqAt (A := arch) m refAddr a sis) :
    ∃ is, Asm.resolveAt arch refAddr a sis = some is ∧ m.CodeAt a (is.flatMap encode) := by
  obtain ⟨is, code, hr, he, hc⟩ := h
  rw [encodeAll_eq] at he
  cases he
  exact ⟨is, hr, hc⟩

/-- The length of `lea d, [rip + disp32]`. -/
def leaLen (d : Reg) : Nat := (encode (.lea d (.rip 0))).length

theorem leaLen_eq (d : Reg) : leaLen d = 7 := by cases d <;> rfl

/-- A resolved `lea` of a reference `r` at `q`, followed by `ys`. -/
theorem res_lea {refAddr : Asm.Ref → Option UInt64} {q : UInt64} {d : Reg} {r : Asm.Ref} {ys : List SI}
    {is : List Instr} (h : Asm.resolveAt arch refAddr q (.lea d r :: ys) = some is) :
    ∃ T x is', refAddr r = some T ∧ q + 7 + sext32 x = T ∧ is = .lea d (.rip x) :: is' ∧
      Asm.resolveAt arch refAddr (q + 7) ys = some is' := by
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
theorem res_jcc {refAddr : Asm.Ref → Option UInt64} {q : UInt64} {c : Cond} {r : Asm.Ref} {ys : List SI}
    {is : List Instr} (h : Asm.resolveAt arch refAddr q (.jcc c r :: ys) = some is) :
    ∃ T x is', refAddr r = some T ∧ q + 6 + sext32 x = T ∧ is = .jcc c x :: is' ∧
      Asm.resolveAt arch refAddr (q + 6) ys = some is' := by
  obtain ⟨i, is', h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv h
  simp only [arch, SI.resolve] at h₁
  obtain ⟨T, hT, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h₁
  exact ⟨T, x, is', hT, rel32_spec hx, rfl, by simpa [arch, SI.size] using h₂⟩

/-! ## The routine's code -/

/-- Plain instructions, a `jcc` to `r` and plain instructions resolve at `q` to themselves and
the `jcc` with the displacement that reaches `r`'s address. -/
theorem res_opsJcc {refAddr : Asm.Ref → Option UInt64} {q : UInt64} {xs ys : List Instr} {c : Cond}
    {r : Asm.Ref} {is : List Instr} (h : Asm.resolveAt arch refAddr q (ops xs ++ [.jcc c r] ++ ops ys) = some is) :
    ∃ T x, refAddr r = some T ∧ q + UInt64.ofNat (xs.flatMap encode).length + 6 + sext32 x = T ∧
      is = xs ++ [.jcc c x] ++ ys := by
  rw [List.append_assoc] at h
  obtain ⟨is₁, rfl, h₁⟩ := resolveAt_ops_append xs _ _ _ h
  obtain ⟨T, x, is₂, hT, hx, rfl, h₂⟩ := res_jcc h₁
  cases resolveAt_ops_inv h₂
  exact ⟨T, x, hT, hx, by simp⟩

/-- Plain instructions and `callRax back` resolve at `q` to themselves and the `lea` of the
return address. -/
theorem res_opsCall {refAddr : Asm.Ref → Option UInt64} {q : UInt64} {xs : List Instr} {back : Nat}
    {is : List Instr} (h : Asm.resolveAt arch refAddr q (ops xs ++ callRax back) = some is) :
    ∃ T x, refAddr (.label back) = some T ∧ q + UInt64.ofNat (xs.flatMap encode).length + 7 + sext32 x = T ∧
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
theorem res_entry {refAddr : Asm.Ref → Option UInt64} {a : UInt64} {is : List Instr}
    (h : Asm.resolveAt arch refAddr a (sysFn {}).entry = some is) :
    ∃ D T₅ T₀ xD x₅ x₀, refAddr (.sym endSym) = some D ∧ a + 32 + sext32 xD = D ∧
      refAddr (.label 5) = some T₅ ∧ a + 59 + sext32 x₅ = T₅ ∧
      refAddr (.label 0) = some T₀ ∧ a + 110 + sext32 x₀ = T₀ ∧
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
the routine's code, resolved with the symbol map `symTab`, and satisfies `Sys`. -/
structure Ctx (symTab : String → Option UInt64) (m : Memory) (a₀ : UInt64) : Prop where
  wx : m.WxorX
  sys : Sys symTab m
  entry : Sel.SeqAt (A := arch) m ((sysFn {}).refAddr symTab a₀) a₀ (sysFn {}).entry
  blocks : ∀ l b, (sysFn {}).blocks[l]? = some b →
    Sel.SeqAt (A := arch) m ((sysFn {}).refAddr symTab a₀) (a₀ + UInt64.ofNat ((sysFn {}).labelOff l)) b

theorem labelOff_sys : (sysFn {}).labelOff 0 = 114 ∧ (sysFn {}).labelOff 1 = 155 ∧
    (sysFn {}).labelOff 2 = 222 ∧ (sysFn {}).labelOff 3 = 233 ∧ (sysFn {}).labelOff 4 = 277 ∧
    (sysFn {}).labelOff 5 = 293 ∧ (sysFn {}).labelOff 6 = 314 := by decide

theorem label_sys {symTab : String → Option UInt64} {a₀ : UInt64} {l : Nat} (hl : l ≤ 7) {T : UInt64}
    (h : (sysFn {}).refAddr symTab a₀ (.label l) = some T) : T = a₀ + UInt64.ofNat ((sysFn {}).labelOff l) := by
  rw [Sel.label_addr hl] at h; exact (Option.some.inj h).symm

/-- The resolved entry of the routine. -/
def entryIs (xD x₅ x₀ : UInt32) : List Instr :=
  entryA ++ [.lea .rbx (.rip xD)] ++ entryB ++ [.jcc .e x₅] ++ entryC ++
    [.load .rax (slotMem {} 1), .lea .r11 (.rip x₀), .push .r11, .push .rax, .ret]

/-- The routine's entry at `a₀`: the address `D` of `mp_win_end`, the displacements of the `lea`
of `D`, of the jump to block 5 and of the return address, block 0, and the instructions' bytes. -/
theorem Ctx.entryCode {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀) :
    ∃ D xD x₅ x₀, symTab endSym = some D ∧ a₀ + 32 + sext32 xD = D ∧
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
theorem go_ex {oracle : Oracle} {q : State → Bool} {P : State → Prop} {i : Instr} {is : List Instr}
    {s s₁ : State} (hh : s.world.halted = false) (hx : exec (linux.trap oracle) i (encode i).length s = some s₁)
    (hpc : s₁.regs.rip = s.regs.rip + UInt64.ofNat (encode i).length) (hq : q s₁ = true)
    (h : ∃ u, go oracle q is s₁ = some u ∧ P u) : ∃ u, go oracle q (i :: is) s = some u ∧ P u := by
  rw [go_cons hh hx hpc hq]; exact h

/-- A `push` in a stretch whose end satisfies `P`. -/
theorem go_push {oracle : Oracle} {q : State → Bool} {P : State → Prop} {r : Reg} {is : List Instr}
    {s : State} {m' : Memory} (hh : s.world.halted = false)
    (hs : store64 s.mem (s.regs.gpr .rsp - 8) (s.regs.gpr r) = some m')
    (hq : q { s with mem := m', regs := { s.regs.set .rsp (s.regs.gpr .rsp - 8) with
      rip := s.regs.rip + UInt64.ofNat (encode (.push r)).length } } = true)
    (h : ∃ u, go oracle q is { s with mem := m', regs := { s.regs.set .rsp (s.regs.gpr .rsp - 8) with
      rip := s.regs.rip + UInt64.ofNat (encode (.push r)).length } } = some u ∧ P u) :
    ∃ u, go oracle q (.push r :: is) s = some u ∧ P u :=
  go_ex hh (by simp [exec, hs]) rfl hq h

/-- The registers the routine saves, in the order of their pushes. -/
def savedRegs : List Reg := [.rbp, .rbx, .r8, .r9, .r10]

/-- The registers `r` saved on the stack below the return address at `sp0 - 8`. -/
def Saved (mem : Memory) (sp0 : UInt64) (r : Regs) : Prop :=
  ∀ k < 5, Sel.bytesFrom mem (sp0 - UInt64.ofNat (16 + 8 * k)) 8 =
    natBytes 8 (r.gpr (savedRegs.getD k .rax)).toNat

/-- The entry up to the `lea` of `mp_win_end`: the five saves, the alignment of `rsp` and the
80-byte frame. Only the saves' bytes change, below the return address at `sp0 - 8`. -/
theorem run_entryA {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64}
    {lo N : Nat} {sp0 : UInt64} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀) (hsp : u.regs.gpr .rsp = sp0 - 8)
    (hR : Sel.Region u.mem lo N) (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 8 u' ∧ u'.regs.rip = a₀ + 25 ∧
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
  have hg : ∃ u', go oracle (inWin sp0) entryA u = some u' ∧ u'.regs.rip = u.regs.rip + 25 ∧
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

set_option maxRecDepth 20000 in
theorem iatBytes_slot : ∀ k < 4, ∀ i < 8,
    iatBytes.getD (8 * k + i) 0 = (natBytes 8 (k32Addr k).toNat).getD i 0 := by decide

/-- Import slot `k` of the routine, at `idataAt D + 80 + 8 k`, holds the address of model
function `k`. -/
theorem load_slot {symTab : String → Option UInt64} {m : Memory} {D : UInt64} (hs : Sys symTab m)
    (hD : symTab endSym = some D) {k : Nat} (hk : k < 4) :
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
  have e := Sel.bytesFrom_eq m (natBytes 8 (k32Addr k).toNat) (idataAt D + UInt64.ofNat (80 + 8 * k))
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
theorem run_entryB {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 D : UInt64}
    {xD : UInt32} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 25) (hq : inWin sp0 u = true)
    (hcd : m.CodeAt (a₀ + UInt64.ofNat 25) (([Instr.lea .rbx (.rip xD)] ++ entryB).flatMap encode))
    (hxD : a₀ + 32 + sext32 xD = D) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 4 u' ∧ u'.regs.rip = a₀ + UInt64.ofNat 53 ∧
      u'.regs.gpr .rbx = idataAt D ∧ (∀ r, r ≠ .rbx → u'.regs.gpr r = u.regs.gpr r) ∧
      u'.regs.flags = (Alu.eval .cmp (u.regs.gpr .rax) (sext32 60)).2 ∧ u'.mem = u.mem ∧
      u'.world = u.world := by
  have hg : ∃ u', go oracle (inWin sp0) ([Instr.lea .rbx (.rip xD)] ++ entryB) u = some u' ∧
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
theorem run_jccE {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 v : UInt64}
    {x₅ : UInt32} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 53) (hq : inWin sp0 u = true)
    (hfl : u.regs.flags = (Alu.eval .cmp v (sext32 60)).2)
    (hcd : m.CodeAt (a₀ + UInt64.ofNat 53) ([Instr.jcc .e x₅].flatMap encode))
    (hx₅ : a₀ + 59 + sext32 x₅ = a₀ + 293) (c : Nat) :
    Run oracle (fun x => inWin sp0 x = true) u c 1 (u.jump (if v = 60 then a₀ + 293 else a₀ + 59)) := by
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

theorem Ctx.blockCode {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀)
    (l : Nat) (hl : l < 7) :
    ∃ is, Asm.resolveAt arch ((sysFn {}).refAddr symTab a₀) (a₀ + UInt64.ofNat ((sysFn {}).labelOff l))
      ((sysFn {}).blocks[l]'(by simp [sysFn]; omega)) = some is ∧
      m.CodeAt (a₀ + UInt64.ofNat ((sysFn {}).labelOff l)) (is.flatMap encode) :=
  code_of_seq (hc.blocks l _ (List.getElem?_eq_getElem _))

/-- Block 5, the call of `ExitProcess` through import slot 0, which returns to block 6. -/
theorem Ctx.block5 {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀) :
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

/-- A `load` in a stretch whose end satisfies `P`. -/
theorem go_load {oracle : Oracle} {q : State → Bool} {P : State → Prop} {d : Reg} {mm : Mem}
    {is : List Instr} {s : State} {v : UInt64} (hh : s.world.halted = false)
    (hl : load64 s.mem (mm.addr s.regs (s.regs.rip + UInt64.ofNat (encode (.load d mm)).length)) = some v)
    (hq : q { s with regs := { s.regs.set d v with
      rip := s.regs.rip + UInt64.ofNat (encode (.load d mm)).length } } = true)
    (h : ∃ u, go oracle q is { s with regs := { s.regs.set d v with
      rip := s.regs.rip + UInt64.ofNat (encode (.load d mm)).length } } = some u ∧ P u) :
    ∃ u, go oracle q (.load d mm :: is) s = some u ∧ P u :=
  go_ex hh (by simp only [exec, hl, Option.bind_some]; rfl) rfl hq h

/-- The frame's words below `frameSp sp0`. -/
theorem frameSp_sub {sp0 : UInt64} (h : 159 ≤ sp0.toNat) {d : Nat} (hd : d ≤ 16) :
    (frameSp sp0 - UInt64.ofNat d).toNat = (frameSp sp0).toNat - d := by
  have := frameSp_toNat (sp0 := sp0) (by omega)
  rw [toNat_sub' (by simp; omega)]; simp; omega

/-- The words up to 16 bytes below the frame are in the window. -/
theorem win_sub {sp0 : UInt64} (h : 159 ≤ sp0.toNat) {d : Nat} (hd : d ≤ 16) :
    (sp0 - (frameSp sp0 - UInt64.ofNat d)).toNat ≤ sysStack := by
  have := frameSp_toNat (sp0 := sp0) (by omega)
  rw [toNat_sub' (by rw [frameSp_sub h hd]; omega), frameSp_sub h hd]
  simp [sysStack]; omega

/-- Block 5, from the `je` of the entry: the argument of `ExitProcess` in `rcx`, its address from
import slot 0 and the call through the pushed return address, which enters the model function at
`k32Addr 0` with `rsp` 8 below the frame. -/
theorem run_block5 {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 D : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 293)
    (hD : symTab endSym = some D) (hbx : u.regs.gpr .rbx = idataAt D)
    (hsp : u.regs.gpr .rsp = frameSp sp0) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 6 u' ∧ u'.regs.rip = k32Addr 0 ∧
      u'.regs.gpr .rsp = frameSp sp0 - 8 ∧ u'.regs.gpr .rcx = u.regs.gpr .rdi ∧
      u'.world = u.world ∧ Sel.Region u'.mem lo N := by
  obtain ⟨x, hx, hcd⟩ := hc.block5
  rw [show [Instr.movRR .rcx .rdi, .load .rax (slotMem {} 0)] ++
      [Instr.lea .r11 (.rip x), .push .r11, .push .rax, .ret] =
      [Instr.movRR .rcx .rdi, .load .rax (slotMem {} 0), .lea .r11 (.rip x), .push .r11, .push .rax] ++
      [.ret] from rfl] at hcd
  obtain ⟨hc₁, hc₂⟩ := code_split hcd
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  clear hlo
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have t8 := frameSp_sub (sp0 := sp0) (by omega) (d := 8) (by omega)
  have t16 := frameSp_sub (sp0 := sp0) (by omega) (d := 16) (by omega)
  have hl := load_slot (hc.sys.frame hF) hD (k := 0) (by omega)
  obtain ⟨m1, hs1, hR1, -, -, -⟩ := store_at hR (a := frameSp sp0 - UInt64.ofNat 8)
    (by rw [t8]; omega) (by rw [t8]; omega) (a₀ + UInt64.ofNat 314)
  obtain ⟨m2, hs2, hR2, -, hb2, -⟩ := store_at hR1 (a := frameSp sp0 - UInt64.ofNat 16)
    (by rw [t16]; omega) (by rw [t16]; omega) (k32Addr 0)
  have st : ∀ {mm mm' : Memory} {a a' v v' : UInt64}, store64 mm a v = some mm' → a' = a → v' = v →
      store64 mm a' v' = some mm' := by intros; subst_vars; assumption
  have w : ∀ d : Nat, d ≤ 16 → (sp0 - (frameSp sp0 - UInt64.ofNat d)).toNat ≤ sysStack :=
    fun d hd => win_sub (by omega) hd
  have w0 : (sp0 - frameSp sp0).toNat ≤ sysStack := by simpa using w 0 (by omega)
  have hg : ∃ u', go oracle (inWin sp0) [Instr.movRR .rcx .rdi, .load .rax (slotMem {} 0),
      .lea .r11 (.rip x), .push .r11, .push .rax] u = some u' ∧
      u'.regs.gpr .rsp = frameSp sp0 - 16 ∧ u'.regs.gpr .rcx = u.regs.gpr .rdi ∧
      u'.world = u.world ∧ u'.mem = m2 := by
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, hsp, w0]) ?_
    refine go_load hh (v := k32Addr 0) (by
      simp [Mem.addr, slotMem, hbx, State.withRegs]
      rw [show sext32 80 = UInt64.ofNat (80 + 8 * 0) by decide]; exact hl)
      (by simp [inWin, State.withRegs, hsp, w0]) ?_
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, hsp, w0]) ?_
    refine go_push hh (st hs1 (by simp [State.withRegs, hsp]) (by
      simp only [State.withRegs, Mem.addr, hp, Regs.set]
      rw [show (encode (Instr.movRR .rcx .rdi)).length = 3 from rfl,
        show (encode (Instr.load .rax (slotMem {} 0))).length = 7 from rfl,
        show (encode (Instr.lea .r11 (.rip x))).length = 7 from rfl]
      rw [show ([Instr.movRR .rcx .rdi, .load .rax (slotMem {} 0)].flatMap encode).length = 10
        from rfl] at hx
      simp
      grind)) (by
      simp [inWin, State.withRegs, hsp]; exact w 8 (by omega)) ?_
    refine go_push hh (st hs2 (by simp [State.withRegs, hsp]; grind) (by
      simp [State.withRegs])) (by
      simp [inWin, State.withRegs, hsp, sub_sub_eq]; exact w 16 (by omega)) ?_
    refine ⟨_, rfl, ?_⟩
    simp [State.withRegs, hsp]
    grind
  obtain ⟨u₁, hg, hsp₁, hcx₁, hw₁, hm₁⟩ := hg
  obtain ⟨hR₁, hpc₁⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact hc₁)
    (by simp [inWin, hsp, w0]) hg
  have hld : load64 u₁.mem (u₁.regs.gpr .rsp) = some (k32Addr 0) := by
    rw [hm₁, hsp₁, show (frameSp sp0 - 16 : UInt64) = frameSp sp0 - UInt64.ofNat 16 from rfl,
      load_at hR2 (by rw [t16]; omega) (by rw [t16]; omega), hb2]
    simp [decodeLE_natBytes8]
  have hR₂ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .ret) (c + 5) hc.wx (hF.trans hR₁.2)
    (by rw [hw₁]; exact hh) (by rw [hpc₁, hp]; simpa using hc₂)
    (s' := u₁.withRegs { u₁.regs.set .rsp (u₁.regs.gpr .rsp + 8) with rip := k32Addr 0 })
    (by simp [exec, hld]) (by simp [inWin, hsp₁]; exact w 16 (by omega))
    (by simp [inWin, State.withRegs, hsp₁]; rw [show frameSp sp0 - 16 + 8 = frameSp sp0 - 8 by grind]
        exact w 8 (by omega))
  refine ⟨_, hR₁.trans hR₂, rfl, by simp [State.withRegs, hsp₁]; grind, ?_, hw₁, hm₁ ▸ hR2⟩
  simp [State.withRegs, Regs.set, hcx₁]

/-! ## The model code -/

/-- Model function `k` is at `k32Addr k`. -/
theorem k32_code {m : Memory} (h : m.CodeAt k32Base k32Page.bytes) {k : Nat} {f : List UInt8}
    (hf : k32Fns[k]? = some f) : m.CodeAt (k32Addr k) f :=
  Sel.codeAt_chunks k32Fns k32Base (fun g hg => by
    have := List.all_eq_true.mp k32Fns_fit g hg; simpa using this) h k f hf

/-- The test of a model function that `rsp + 8` is a multiple of 16, which jumps over `rest` to
the stuck bytes when it is not. -/
def checkIs (rest : List Instr) : List Instr :=
  [.movRR .rax .rsp, .aluRI .and .rax 15, .aluRI .cmp .rax 8, jccOver .ne rest]

/-- The body of `ExitProcess`. -/
def exitBody : List Instr := [.movRR .rdi .rcx, .movRI .rax 60, .syscall]

/-- The instructions of `ExitProcess` up to its system call are at `k32Addr 0`. -/
theorem exit_code {m : Memory} (h : m.CodeAt k32Base k32Page.bytes) :
    m.CodeAt (k32Addr 0) ((checkIs (shadow ++ exitBody ++ [.ret]) ++ shadow ++ exitBody).flatMap encode) := by
  have hc := k32_code h (k := 0) (f := exitProcess) rfl
  have e : exitProcess = (checkIs (shadow ++ exitBody ++ [.ret]) ++ shadow ++ exitBody).flatMap encode ++
      ([Instr.ret].flatMap encode ++ stuck) := by
    simp [exitProcess, withChecks, checkIs, exitBody]
  rw [e] at hc
  exact (Sel.codeAt_append _ _ _ _ hc).1

/-- A `jcc` that does not jump, in a stretch whose end satisfies `P`. -/
theorem go_jccNot {oracle : Oracle} {q : State → Bool} {P : State → Prop} {cc : Cond} {x : UInt32}
    {is : List Instr} {s : State} (hh : s.world.halted = false) (hc : cc.eval s.regs.flags = false)
    (hq : q (s.jump (s.regs.rip + UInt64.ofNat (encode (.jcc cc x)).length)) = true)
    (h : ∃ u, go oracle q is (s.jump (s.regs.rip + UInt64.ofNat (encode (.jcc cc x)).length)) = some u ∧ P u) :
    ∃ u, go oracle q (.jcc cc x :: is) s = some u ∧ P u :=
  go_ex hh (by simp [exec, hc]) rfl hq h

/-- A `storeI` in a stretch whose end satisfies `P`. -/
theorem go_storeI {oracle : Oracle} {q : State → Bool} {P : State → Prop} {mm : Mem} {imm : UInt32}
    {is : List Instr} {s : State} {m' : Memory} (hh : s.world.halted = false)
    (hs : store64 s.mem (mm.addr s.regs (s.regs.rip + UInt64.ofNat (encode (.storeI mm imm)).length))
      (sext32 imm) = some m')
    (hq : q { s with mem := m', regs := { s.regs with
      rip := s.regs.rip + UInt64.ofNat (encode (.storeI mm imm)).length } } = true)
    (h : ∃ u, go oracle q is { s with mem := m', regs := { s.regs with
      rip := s.regs.rip + UInt64.ofNat (encode (.storeI mm imm)).length } } = some u ∧ P u) :
    ∃ u, go oracle q (.storeI mm imm :: is) s = some u ∧ P u :=
  go_ex hh (by simp [exec, hs]) rfl hq h

/-- A `syscall` in a stretch whose end satisfies `P`. -/
theorem go_syscall {oracle : Oracle} {q : State → Bool} {P : State → Prop} {is : List Instr}
    {s s' : State} (hh : s.world.halted = false) (ht : linux.trap oracle s = some s')
    (hq : q (s'.withRegs { (s'.regs.set .rcx (s.regs.rip + UInt64.ofNat (encode .syscall).length)).set
      .r11 s'.regs.flags.image with rip := s.regs.rip + UInt64.ofNat (encode .syscall).length }) = true)
    (h : ∃ u, go oracle q is (s'.withRegs { (s'.regs.set .rcx (s.regs.rip +
      UInt64.ofNat (encode .syscall).length)).set .r11 s'.regs.flags.image with
        rip := s.regs.rip + UInt64.ofNat (encode .syscall).length }) = some u ∧ P u) :
    ∃ u, go oracle q (.syscall :: is) s = some u ∧ P u :=
  go_ex hh (by simp [exec, ht]) (by simp [State.withRegs]) hq h

/-- The four stores of the shadow space above `rsp + 8`, in a stretch whose end satisfies `P`,
keep `rsp` and change only the 32 bytes from `rsp + 8`. -/
theorem go_shadow {oracle : Oracle} {sp0 : UInt64} {P : State → Prop} {is : List Instr} {s : State}
    {lo N : Nat} (hh : s.world.halted = false) (hR : Sel.Region s.mem lo N)
    (h₁ : lo ≤ (s.regs.gpr .rsp + 8).toNat) (h₂ : (s.regs.gpr .rsp + 8).toNat + 32 ≤ lo + 8 * N)
    (hq : inWin sp0 s = true)
    (h : ∀ m', Sel.Region m' lo N → Memory.Frame s.mem m' →
      Keeps s.mem m' (s.regs.gpr .rsp + 8).toNat ((s.regs.gpr .rsp + 8).toNat + 32) →
      ∃ u, go oracle (inWin sp0) is { s with mem := m', regs := { s.regs with
        rip := s.regs.rip + UInt64.ofNat (shadow.flatMap encode).length } } = some u ∧ P u) :
    ∃ u, go oracle (inWin sp0) (shadow ++ is) s = some u ∧ P u := by
  have hT := hR.top
  generalize hb : s.regs.gpr .rsp + 8 = b at h₁ h₂ h
  have t : ∀ k : Nat, k ≤ 24 → (b + UInt64.ofNat k).toNat = b.toNat + k := fun k hk => by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨m1, hs1, hR1, hF1, -, ho1⟩ := store_at hR (a := b + UInt64.ofNat 0)
    (by rw [t 0 (by omega)]; omega) (by rw [t 0 (by omega)]; omega) (sext32 0x5A5A5A5A)
  obtain ⟨m2, hs2, hR2, hF2, -, ho2⟩ := store_at hR1 (a := b + UInt64.ofNat 8)
    (by rw [t 8 (by omega)]; omega) (by rw [t 8 (by omega)]; omega) (sext32 0x5A5A5A5A)
  obtain ⟨m3, hs3, hR3, hF3, -, ho3⟩ := store_at hR2 (a := b + UInt64.ofNat 16)
    (by rw [t 16 (by omega)]; omega) (by rw [t 16 (by omega)]; omega) (sext32 0x5A5A5A5A)
  obtain ⟨m4, hs4, hR4, hF4, -, ho4⟩ := store_at hR3 (a := b + UInt64.ofNat 24)
    (by rw [t 24 (by omega)]; omega) (by rw [t 24 (by omega)]; omega) (sext32 0x5A5A5A5A)
  have st : ∀ {mm mm' : Memory} {a a' v : UInt64}, store64 mm a v = some mm' → a' = a →
      store64 mm a' v = some mm' := by intros; subst_vars; assumption
  have hq' : ∀ (mm : Memory) (r : UInt64), inWin sp0 { s with mem := mm, regs := { s.regs with rip := r } } = true :=
    fun _ _ => hq
  simp only [shadow, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine go_storeI hh (st hs1 (by simp [Mem.addr, ← hb]; decide)) (hq' _ _) ?_
  refine go_storeI hh (st hs2 (by simp [Mem.addr, ← hb]; rw [show sext32 16 = 8 + 8 by decide]; grind)) (hq' _ _) ?_
  refine go_storeI hh (st hs3 (by simp [Mem.addr, ← hb]; rw [show sext32 24 = 8 + 16 by decide]; grind)) (hq' _ _) ?_
  refine go_storeI hh (st hs4 (by simp [Mem.addr, ← hb]; rw [show sext32 32 = 8 + 24 by decide]; grind)) (hq' _ _) ?_
  have := h m4 hR4 (hF1.trans (hF2.trans (hF3.trans hF4))) (by
    rw [t 0 (by omega)] at ho1; rw [t 8 (by omega)] at ho2; rw [t 16 (by omega)] at ho3
    rw [t 24 (by omega)] at ho4
    exact (ho1.mono (by omega) (by omega)).trans <| (ho2.mono (by omega) (by omega)).trans <|
      (ho3.mono (by omega) (by omega)).trans (ho4.mono (by omega) (by omega)))
  obtain ⟨u, hu, hP⟩ := this; refine ⟨u, Eq.trans ?_ hu, hP⟩; simp only [UInt64.add_assoc]; rfl

/-- The alignment test of a model function passes when `rsp + 8` is a multiple of 16. -/
theorem and15 {x : UInt64} (h : x.toNat % 16 = 0) (h8 : 8 ≤ x.toNat) : (x - 8) &&& sext32 15 = 8 := by
  apply UInt64.toNat_inj.mp
  rw [show sext32 15 = 15 by decide, UInt64.toNat_and, toNat_sub' (by simp; omega),
    show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp; omega

theorem frameSp_mod {sp0 : UInt64} (h : 159 ≤ sp0.toNat) : (frameSp sp0).toNat % 16 = 0 := by
  rw [frameSp_toNat (by omega)]; omega

/-- `exit` writes `0` to `rax`, keeps memory and halts the world after its event. -/
theorem trap_exit {oracle : Oracle} {u : State} (h : u.regs.gpr .rax = 60) :
    linux.trap oracle u = some ⟨u.regs.set .rax 0, u.mem,
      (u.world.ask oracle ⟨"exit", [u.regs.gpr .rdi], [], []⟩ true).2⟩ := by
  have e : linux.sysCall u = some (⟨"exit", [u.regs.gpr .rdi], [], []⟩, true) := by simp [linux, h]
  have e' : linux.sysOut u = [] := by simp [linux, h]
  unfold Abi.trap
  rw [e, e']
  simp only [Memory.writeAll, Option.map_some]
  congr 2
  show u.regs.set .rax _ = _
  unfold World.ask; split <;> rfl

/-- The start of a model function, entered with `rsp` 8 below the frame: the alignment test passes
and the four stores of the shadow space change only the 32 bytes of the frame from `frameSp sp0`.
Afterwards `rax` is 8 and every other register is kept. -/
theorem go_checks {oracle : Oracle} {sp0 : UInt64} {P : State → Prop} {rest is : List Instr} {s : State}
    {lo N : Nat} (hh : s.world.halted = false) (hsp : s.regs.gpr .rsp = frameSp sp0 - 8)
    (hR : Sel.Region s.mem lo N) (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (h : ∀ s', s'.regs.gpr = (s.regs.set .rax 8).gpr →
      s'.regs.rip = s.regs.rip + UInt64.ofNat ((checkIs rest ++ shadow).flatMap encode).length →
      s'.world = s.world → Sel.Region s'.mem lo N → Memory.Frame s.mem s'.mem →
      Keeps s.mem s'.mem (frameSp sp0).toNat ((frameSp sp0).toNat + 32) → inWin sp0 s' = true →
      ∃ u, go oracle (inWin sp0) is s' = some u ∧ P u) :
    ∃ u, go oracle (inWin sp0) (checkIs rest ++ shadow ++ is) s = some u ∧ P u := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have hq : inWin sp0 s = true := by
    simp only [inWin, hsp, decide_eq_true_eq]
    exact win_sub (d := 8) (by omega) (by omega)
  have e8 : frameSp sp0 - 8 + 8 = frameSp sp0 := by grind
  simp only [checkIs, List.append_assoc, List.cons_append]
  refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs] using hq) ?_
  refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Alu.writes] using hq) ?_
  refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Alu.writes] using hq) ?_
  refine go_jccNot hh (by
    simp [State.withRegs, Alu.writes, Regs.set, hsp, and15 (x := frameSp sp0) (frameSp_mod (by omega)) (by omega),
      Cond.eval, flagsOf]; decide) (by simpa [inWin, State.withRegs, State.jump, Alu.writes, Regs.set] using hq) ?_
  refine go_shadow (lo := lo) (N := N) hh (by simpa [State.jump, State.withRegs, Alu.writes] using hR)
    (by simp [State.jump, State.withRegs, Regs.set, Alu.writes, hsp, e8]; omega)
    (by simp [State.jump, State.withRegs, Regs.set, Alu.writes, hsp, e8]; omega)
    (by simpa [inWin, State.withRegs, State.jump, Alu.writes, Regs.set] using hq) fun m' hR' hF' hK' => ?_
  refine h _ ?_ ?_ rfl hR' hF' (by simpa [State.jump, State.withRegs, Regs.set, Alu.writes, hsp, e8] using hK')
    (by simpa [inWin, State.withRegs, State.jump, Alu.writes, Regs.set] using hq)
  · funext r
    simp [State.jump, State.withRegs, Regs.set, Alu.writes, hsp,
      and15 (x := frameSp sp0) (frameSp_mod (by omega)) (by omega)]
    by_cases hr : r = Reg.rax <;> simp [hr]
  · simp only [State.jump, State.withRegs, Regs.set, Alu.writes, Bool.false_eq_true, ite_true,
      ite_false]
    simp only [UInt64.add_assoc, ← UInt64.ofNat_add]
    rfl

/-- The model code of `ExitProcess`, entered with `rsp` 8 below the frame: its 11 instructions
up to and including the system call `exit(rcx)`, which halts the world. -/
theorem run_exitModel {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = k32Addr 0)
    (hsp : u.regs.gpr .rsp = frameSp sp0 - 8) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 11 u' ∧
      u'.world = (u.world.ask oracle ⟨"exit", [u.regs.gpr .rcx], [], []⟩ true).2 := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have hq : inWin sp0 u = true := by
    simp only [inWin, hsp, decide_eq_true_eq]
    exact win_sub (d := 8) (by omega) (by omega)
  have hg : ∃ u', go oracle (inWin sp0) (checkIs (shadow ++ exitBody ++ [.ret]) ++ shadow ++ exitBody) u =
      some u' ∧ u'.world = (u.world.ask oracle ⟨"exit", [u.regs.gpr .rcx], [], []⟩ true).2 := by
    refine go_checks hh hsp hR hlo htop fun s' hg _ hw _ _ _ hq => ?_
    have hs : s'.world.halted = false := by rw [hw]; exact hh
    have hg' : ∀ r, s'.regs.gpr r = (u.regs.set .rax 8).gpr r := fun r => congrFun hg r
    simp only [exitBody]
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_syscall hs (trap_exit (by simp [State.withRegs, Regs.set])) (by
      simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    exact ⟨_, rfl, by simp [State.withRegs, Regs.set, hg', hw]⟩
  obtain ⟨u', hg, hw⟩ := hg
  exact ⟨u', (run_go c hc.wx hF (by rw [hp]; exact exit_code hc.sys.1.1) hq hg).1, hw⟩

/-! ## The model code of `GetStdHandle` -/

/-- The body of `GetStdHandle`. -/
def gshBody : List Instr := [.movRR .rax .rcx] ++ clobber

/-- The instructions of `GetStdHandle` are at `k32Addr 1`. -/
theorem gsh_code {m : Memory} (h : m.CodeAt k32Base k32Page.bytes) :
    m.CodeAt (k32Addr 1) ((checkIs (shadow ++ gshBody ++ [.ret]) ++ shadow ++ gshBody ++ [Instr.ret]).flatMap encode) := by
  have hc := k32_code h (k := 1) (f := getStdHandle) rfl
  have e : getStdHandle = (checkIs (shadow ++ gshBody ++ [.ret]) ++ shadow ++ gshBody ++ [Instr.ret]).flatMap encode ++
      stuck := by
    simp [getStdHandle, withChecks, checkIs, gshBody]
  rw [e] at hc
  exact (Sel.codeAt_append _ _ _ _ hc).1

/-- The registers that `GetStdHandle` writes besides `rax`, and `rsp`. -/
def gshRegs : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .rsp]

/-- The model code of `GetStdHandle`, entered with `rsp` 8 below the frame and the return address
`R` there: its 16 instructions return the argument `rcx` in `rax`, write fixed values to the
shadow space and the registers of `clobber`, and return to `R`. -/
theorem run_gshModel {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 R : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = k32Addr 1)
    (hsp : u.regs.gpr .rsp = frameSp sp0 - 8) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (hret : Sel.bytesFrom u.mem (frameSp sp0 - 8) 8 = natBytes 8 R.toNat) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 16 u' ∧ u'.regs.rip = R ∧
      u'.regs.gpr .rsp = frameSp sp0 ∧ u'.regs.gpr .rax = u.regs.gpr .rcx ∧
      (∀ r, r ∉ gshRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      Sel.Region u'.mem lo N ∧ Keeps u.mem u'.mem (frameSp sp0).toNat ((frameSp sp0).toNat + 32) := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have hg : ∃ u', go oracle (inWin sp0) (checkIs (shadow ++ gshBody ++ [.ret]) ++ shadow ++ gshBody) u =
      some u' ∧ u'.regs.gpr .rsp = frameSp sp0 - 8 ∧ u'.regs.gpr .rax = u.regs.gpr .rcx ∧
      (∀ r, r ∉ gshRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      Sel.Region u'.mem lo N ∧ Keeps u.mem u'.mem (frameSp sp0).toNat ((frameSp sp0).toNat + 32) := by
    refine go_checks hh hsp hR hlo htop fun s' hg _ hw hR' _ hK hq => ?_
    have hg' : ∀ r, s'.regs.gpr r = (u.regs.set .rax 8).gpr r := fun r => congrFun hg r
    have hs : s'.world.halted = false := by rw [hw]; exact hh
    simp only [gshBody, clobber, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine ⟨_, rfl, by simp [State.withRegs, Regs.set, hg', hsp], by simp [State.withRegs, Regs.set, hg'],
      fun r hr => ?_, hw, hR', hK⟩
    simp only [gshRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [State.withRegs, Regs.set, hg', hr]
  obtain ⟨u₁, hg, hsp₁, hax₁, hr₁, hw₁, hR₁, hK₁⟩ := hg
  obtain ⟨hRun, hpc⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact (code_split (gsh_code hc.sys.1.1)).1)
    (by simp only [inWin, hsp, decide_eq_true_eq]; exact win_sub (d := 8) (by omega) (by omega)) hg
  have t8 := frameSp_sub (sp0 := sp0) (by omega) (d := 8) (by omega)
  have hld : load64 u₁.mem (u₁.regs.gpr .rsp) = some R := by
    rw [hsp₁, show (frameSp sp0 - 8 : UInt64) = frameSp sp0 - UInt64.ofNat 8 from rfl,
      load_at hR₁ (by rw [t8]; omega) (by rw [t8]; omega), hK₁.bytesFrom (by rw [t8]; omega) (by have := hR.top; rw [t8]; omega)]
    rw [show (frameSp sp0 - UInt64.ofNat 8) = frameSp sp0 - 8 from rfl, hret]
    simp [decodeLE_natBytes8]
  have hR₂ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .ret) (c + 15) hc.wx
    (hF.trans hRun.2) (by rw [hw₁]; exact hh)
    (by rw [hpc, hp]; simpa using (code_split (gsh_code hc.sys.1.1)).2)
    (s' := u₁.withRegs { u₁.regs.set .rsp (u₁.regs.gpr .rsp + 8) with rip := R })
    (by simp [exec, hld]) hRun.last
    (by simp [inWin, State.withRegs, hsp₁, show frameSp sp0 - 8 + 8 = frameSp sp0 by grind]
        simpa using win_sub (sp0 := sp0) (d := 0) (by omega) (by omega))
  refine ⟨_, hRun.trans hR₂, rfl, by simp [State.withRegs, hsp₁], by simp [State.withRegs, Regs.set, hax₁],
    fun r hr => ?_, hw₁, hR₁, hK₁⟩
  have : r ≠ .rsp := fun e => hr (by simp [e, gshRegs])
  simp [State.withRegs, Regs.set, this, hr₁ r hr]

/-! ## The call of `GetStdHandle` -/

/-- A `store` in a stretch whose end satisfies `P`. -/
theorem go_store {oracle : Oracle} {q : State → Bool} {P : State → Prop} {mm : Mem} {r : Reg}
    {is : List Instr} {s : State} {m' : Memory} (hh : s.world.halted = false)
    (hs : store64 s.mem (mm.addr s.regs (s.regs.rip + UInt64.ofNat (encode (.store mm r)).length))
      (s.regs.gpr r) = some m')
    (hq : q { s with mem := m', regs := { s.regs with
      rip := s.regs.rip + UInt64.ofNat (encode (.store mm r)).length } } = true)
    (h : ∃ u, go oracle q is { s with mem := m', regs := { s.regs with
      rip := s.regs.rip + UInt64.ofNat (encode (.store mm r)).length } } = some u ∧ P u) :
    ∃ u, go oracle q (.store mm r :: is) s = some u ∧ P u :=
  go_ex hh (by simp [exec, hs]) rfl hq h

/-- The registers that the entry's call of `GetStdHandle` writes. -/
def callRegs : List Reg := [.rax, .rcx, .r11, .rsp]

/-- The entry after the test of `exit`: the call number, buffer and length saved in the frame at
`rsp + 48`, `rsp + 56` and `rsp + 64`, the argument `-10 - rdi` of `GetStdHandle` in `rcx`, and the
call of import slot 1 with the return address of block 0, which enters `GetStdHandle`'s model code
with `rsp` 8 below the frame. -/
theorem run_entryC {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 D : UInt64}
    {x₀ : UInt32} {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 59)
    (hcd : m.CodeAt (a₀ + UInt64.ofNat 59) ((entryC ++ [Instr.load .rax (slotMem {} 1),
      .lea .r11 (.rip x₀), .push .r11, .push .rax]).flatMap encode))
    (hcr : m.CodeAt (a₀ + UInt64.ofNat 113) ([Instr.ret].flatMap encode))
    (hx₀ : a₀ + 110 + sext32 x₀ = a₀ + 114)
    (hD : symTab endSym = some D) (hbx : u.regs.gpr .rbx = idataAt D)
    (hsp : u.regs.gpr .rsp = frameSp sp0) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 10 u' ∧ u'.regs.rip = k32Addr 1 ∧
      u'.regs.gpr .rsp = frameSp sp0 - 8 ∧ u'.regs.gpr .rcx = (0 - 10) - u.regs.gpr .rdi ∧
      (∀ r, r ∉ callRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      Sel.Region u'.mem lo N ∧
      Sel.bytesFrom u'.mem (frameSp sp0 - UInt64.ofNat 8) 8 = natBytes 8 (a₀ + 114).toNat ∧
      Sel.bytesFrom u'.mem (frameSp sp0 + UInt64.ofNat 48) 8 = natBytes 8 (u.regs.gpr .rax).toNat ∧
      Sel.bytesFrom u'.mem (frameSp sp0 + UInt64.ofNat 56) 8 = natBytes 8 (u.regs.gpr .rsi).toNat ∧
      Sel.bytesFrom u'.mem (frameSp sp0 + UInt64.ofNat 64) 8 = natBytes 8 (u.regs.gpr .rdx).toNat ∧
      Keeps u.mem u'.mem ((frameSp sp0).toNat - 16) ((frameSp sp0).toNat + 72) := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hT := hR.top
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have ta : ∀ k : Nat, k ≤ 72 → (frameSp sp0 + UInt64.ofNat k).toNat = (frameSp sp0).toNat + k :=
    fun k hk => by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have t8 := frameSp_sub (sp0 := sp0) (by omega) (d := 8) (by omega)
  have t16 := frameSp_sub (sp0 := sp0) (by omega) (d := 16) (by omega)
  have a48 := ta 48 (by omega)
  have a56 := ta 56 (by omega)
  have a64 := ta 64 (by omega)
  obtain ⟨m1, hs1, hR1, hF1, hb1, ho1⟩ := store_at hR (a := frameSp sp0 + UInt64.ofNat 48)
    (by rw [a48]; omega) (by rw [a48]; omega) (u.regs.gpr .rax)
  obtain ⟨m2, hs2, hR2, hF2, hb2, ho2⟩ := store_at hR1 (a := frameSp sp0 + UInt64.ofNat 56)
    (by rw [a56]; omega) (by rw [a56]; omega) (u.regs.gpr .rsi)
  obtain ⟨m3, hs3, hR3, hF3, hb3, ho3⟩ := store_at hR2 (a := frameSp sp0 + UInt64.ofNat 64)
    (by rw [a64]; omega) (by rw [a64]; omega) (u.regs.gpr .rdx)
  obtain ⟨m4, hs4, hR4, -, hb4, ho4⟩ := store_at hR3 (a := frameSp sp0 - UInt64.ofNat 8)
    (by rw [t8]; omega) (by rw [t8]; omega) (a₀ + 114)
  obtain ⟨m5, hs5, hR5, -, hb5, ho5⟩ := store_at hR4 (a := frameSp sp0 - UInt64.ofNat 16)
    (by rw [t16]; omega) (by rw [t16]; omega) (k32Addr 1)
  have hl := load_slot (hc.sys.frame (hF.trans (hF1.trans (hF2.trans hF3)))) hD (k := 1) (by omega)
  rw [a48] at ho1; rw [a56] at ho2; rw [a64] at ho3; rw [t8] at ho4; rw [t16] at ho5
  have st : ∀ {mm mm' : Memory} {a a' v v' : UInt64}, store64 mm a v = some mm' → a' = a → v' = v →
      store64 mm a' v' = some mm' := by intros; subst_vars; assumption
  have w0 : (sp0 - frameSp sp0).toNat ≤ sysStack := by
    simpa using win_sub (sp0 := sp0) (d := 0) (by omega) (by omega)
  have hg : ∃ u', go oracle (inWin sp0) (entryC ++ [Instr.load .rax (slotMem {} 1), .lea .r11 (.rip x₀),
      .push .r11, .push .rax]) u = some u' ∧
      u'.regs.gpr .rsp = frameSp sp0 - 16 ∧ u'.regs.gpr .rcx = (0 - 10) - u.regs.gpr .rdi ∧
      (∀ r, r ∉ callRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧ u'.mem = m5 := by
    simp only [entryC, List.cons_append, List.nil_append]
    refine go_store hh (st hs1 (by simp [Mem.addr, fr, hsp]; decide) rfl) (by simp [inWin, hsp, w0]) ?_
    refine go_store hh (st hs2 (by simp [Mem.addr, fr, hsp]; decide) rfl) (by simp [inWin, hsp, w0]) ?_
    refine go_store hh (st hs3 (by simp [Mem.addr, fr, hsp]; decide) rfl) (by simp [inWin, hsp, w0]) ?_
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, hsp, w0]) ?_
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, Alu.writes, Regs.set, hsp, w0]) ?_
    refine go_load hh (v := k32Addr 1) (by
      simp [Mem.addr, slotMem, hbx, State.withRegs, Alu.writes, Regs.set]
      rw [show sext32 88 = UInt64.ofNat (80 + 8 * 1) by decide]; exact hl)
      (by simp [inWin, State.withRegs, Alu.writes, Regs.set, hsp, w0]) ?_
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, Alu.writes, Regs.set, hsp, w0]) ?_
    refine go_push hh (st hs4 (by simp [State.withRegs, Alu.writes, Regs.set, hsp]) (by
      simp [State.withRegs, Mem.addr, hp, Regs.set, Alu.writes]
      rw [show (encode (Instr.store (fr 48) .rax)).length = 8 from rfl,
        show (encode (Instr.store (fr 56) .rsi)).length = 8 from rfl,
        show (encode (Instr.store (fr 64) .rdx)).length = 8 from rfl,
        show (encode (Instr.movRI .rcx (-10))).length = 10 from rfl,
        show (encode (Instr.aluRR .sub .rcx .rdi)).length = 3 from rfl,
        show (encode (Instr.load .rax (slotMem {} 1))).length = 7 from rfl,
        show (encode (Instr.lea .r11 (.rip x₀))).length = 7 from rfl]
      simp
      grind)) (by
      simp [inWin, State.withRegs, Alu.writes, Regs.set, hsp]
      exact win_sub (d := 8) (by omega) (by omega)) ?_
    refine go_push hh (st hs5 (by simp [State.withRegs, Alu.writes, Regs.set, hsp]; grind) (by
      simp [State.withRegs, Alu.writes, Regs.set])) (by
      simp [inWin, State.withRegs, Alu.writes, Regs.set, hsp, sub_sub_eq]
      exact win_sub (d := 16) (by omega) (by omega)) ?_
    refine ⟨_, rfl, by simp [State.withRegs, Regs.set, Alu.writes, hsp]; grind,
      by simp [State.withRegs, Regs.set, Alu.writes], fun r hr => ?_, rfl, rfl⟩
    simp only [callRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [State.withRegs, Regs.set, Alu.writes, hr]
  obtain ⟨u₁, hg, hsp₁, hcx₁, hr₁, hw₁, hm₁⟩ := hg
  obtain ⟨hRun, hpc⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact hcd)
    (by simp [inWin, hsp, w0]) hg
  have hld : load64 u₁.mem (u₁.regs.gpr .rsp) = some (k32Addr 1) := by
    rw [hm₁, hsp₁, show (frameSp sp0 - 16 : UInt64) = frameSp sp0 - UInt64.ofNat 16 from rfl,
      load_at hR5 (by rw [t16]; omega) (by rw [t16]; omega), hb5]
    simp [decodeLE_natBytes8]
  have hR₂ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .ret) (c + 9) hc.wx
    (hF.trans hRun.2) (by rw [hw₁]; exact hh)
    (by
      rw [hpc, hp, show ((entryC ++ [Instr.load .rax (slotMem {} 1), .lea .r11 (.rip x₀), .push .r11,
        .push .rax]).flatMap encode).length = 54 from rfl, ofNat_add3]
      simpa using hcr)
    (s' := u₁.withRegs { u₁.regs.set .rsp (u₁.regs.gpr .rsp + 8) with rip := k32Addr 1 })
    (by simp [exec, hld]) hRun.last
    (by simp [inWin, State.withRegs, hsp₁, show frameSp sp0 - 16 + 8 = frameSp sp0 - 8 by grind]
        exact win_sub (d := 8) (by omega) (by omega))
  refine ⟨_, hRun.trans hR₂, rfl, by simp [State.withRegs, hsp₁]; grind,
    by simp [State.withRegs, Regs.set, hcx₁], fun r hr => ?_, hw₁, hm₁ ▸ hR5, ?_, ?_, ?_, ?_, ?_⟩
  · have : r ≠ .rsp := fun e => hr (by simp [e, callRegs])
    simp [State.withRegs, Regs.set, this, hr₁ r hr]
  · show Sel.bytesFrom u₁.mem _ 8 = _
    rw [hm₁, ho5.bytesFrom (by rw [t8]; omega) (by rw [t8]; omega)]; exact hb4
  · show Sel.bytesFrom u₁.mem _ 8 = _
    rw [hm₁, ho5.bytesFrom (by rw [a48]; omega) (by rw [a48]; omega),
      ho4.bytesFrom (by rw [a48]; omega) (by rw [a48]; omega),
      ho3.bytesFrom (by rw [a48]; omega) (by rw [a48]; omega),
      ho2.bytesFrom (by rw [a48]; omega) (by rw [a48]; omega)]; exact hb1
  · show Sel.bytesFrom u₁.mem _ 8 = _
    rw [hm₁, ho5.bytesFrom (by rw [a56]; omega) (by rw [a56]; omega),
      ho4.bytesFrom (by rw [a56]; omega) (by rw [a56]; omega),
      ho3.bytesFrom (by rw [a56]; omega) (by rw [a56]; omega)]; exact hb2
  · show Sel.bytesFrom u₁.mem _ 8 = _
    rw [hm₁, ho5.bytesFrom (by rw [a64]; omega) (by rw [a64]; omega),
      ho4.bytesFrom (by rw [a64]; omega) (by rw [a64]; omega)]; exact hb3
  · show Keeps u.mem u₁.mem _ _
    rw [hm₁]
    exact (ho1.mono (by omega) (by omega)).trans <| (ho2.mono (by omega) (by omega)).trans <|
      (ho3.mono (by omega) (by omega)).trans <| (ho4.mono (by omega) (by omega)).trans <|
      ho5.mono (by omega) (by omega)

/-! ## The exit path -/

/-- The routine on `exit`: from its entry at `a₀`, with the return address at `sp0 - 8` and the
call number 60, its 19 instructions up to the call of `ExitProcess` and the 11 of the model code
halt the world with the event of `exit(rdi)`. -/
theorem run_exit {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀) (hsp : u.regs.gpr .rsp = sp0 - 8)
    (hrax : u.regs.gpr .rax = 60) (hR : Sel.Region u.mem lo N) (hlo : lo + sysStack ≤ sp0.toNat)
    (htop : sp0.toNat ≤ lo + 8 * N) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 30 u' ∧
      u'.world = (u.world.ask oracle ⟨"exit", [u.regs.gpr .rdi], [], []⟩ true).2 := by
  obtain ⟨D, xD, x₅, x₀, hD, hxD, hx₅, -, hcd⟩ := hc.entryCode
  obtain ⟨-, hcB, hcJ, -, -⟩ := entry_parts hcd
  obtain ⟨u₁, hR₁, hp₁, -, hsp₁, hr₁, hw₁, hRg₁, -, -⟩ := run_entryA (oracle := oracle) hc hF hh hp hsp hR hlo htop c
  have hh₁ : u₁.world.halted = false := by rw [hw₁]; exact hh
  obtain ⟨u₂, hR₂, hp₂, hbx₂, hr₂, hfl₂, hm₂, hw₂⟩ := run_entryB (oracle := oracle) (sp0 := sp0) hc
    (hF.trans hR₁.2) hh₁ hp₁ hR₁.last hcB hxD (c + 8)
  have hrax₁ : u₁.regs.gpr .rax = 60 := by rw [hr₁ _ (by decide) (by decide)]; exact hrax
  have hh₂ : u₂.world.halted = false := by rw [hw₂]; exact hh₁
  have hq₂ : inWin sp0 u₂ = true := hR₂.last
  have hJ := run_jccE (oracle := oracle) (v := 60) (sp0 := sp0) hc (hF.trans (hR₁.2.trans hR₂.2)) hh₂ hp₂
    hq₂ (by rw [hfl₂, hrax₁]) hcJ hx₅ (c + 8 + 4)
  simp only [↓reduceIte] at hJ
  obtain ⟨u₄, hR₄, hp₄, hsp₄, hcx₄, hw₄, hRg₄⟩ := run_block5 (oracle := oracle) (sp0 := sp0) (D := D) (lo := lo) (N := N) hc
    (hF.trans (hR₁.2.trans (hR₂.2.trans hJ.2))) (by simpa [State.jump] using hh₂)
    (by simp [State.jump]) hD (by simpa [State.jump] using hbx₂)
    (by simp [State.jump, hr₂ .rsp (by decide), hsp₁]) (by simpa [State.jump, hm₂] using hRg₁)
    hlo htop (c + 8 + 4 + 1)
  obtain ⟨u₅, hR₅, hw₅⟩ := run_exitModel (oracle := oracle) (sp0 := sp0) (lo := lo) (N := N) hc
    (hF.trans (hR₁.2.trans (hR₂.2.trans (hJ.2.trans hR₄.2))))
    (by rw [hw₄]; simpa [State.jump] using hh₂) hp₄ hsp₄ hRg₄ hlo htop (c + 8 + 4 + 1 + 6)
  refine ⟨u₅, hR₁.trans (hR₂.trans (hJ.trans (hR₄.trans hR₅))), ?_⟩
  rw [hw₅, hcx₄, hw₄]
  simp [State.jump, hr₂ _ (show Reg.rdi ≠ .rbx by decide), hr₁ _ (show Reg.rdi ≠ .rsp by decide)
    (by decide), hw₂, hw₁]

/-! ## The write and read path -/

/-- Block 0 up to its `jbe`: the handle to `rcx`, the buffer and the length from the frame, and the
comparison of the length with `2^31 - 1`. -/
def block0Is : List Instr :=
  [.movRR .rcx .rax, .load .rdx (fr 56), .load .r8 (fr 64), .movRI .rax 0x7FFFFFFF,
    .aluRR .cmp .r8 .rax]

/-- Block 0 at `a₀ + 114`, whose `jbe` jumps to block 1 at `a₀ + 155`. -/
theorem Ctx.block0 {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀) :
    ∃ x, a₀ + UInt64.ofNat 114 + UInt64.ofNat (block0Is.flatMap encode).length + 6 + sext32 x =
        a₀ + UInt64.ofNat 155 ∧
      m.CodeAt (a₀ + UInt64.ofNat 114)
        ((block0Is ++ [Instr.jcc .be x] ++ [Instr.movRR .r8 .rax]).flatMap encode) := by
  obtain ⟨is, hr, hcd⟩ := hc.blockCode 0 (by omega)
  rw [labelOff_sys.1] at hr hcd
  have e : (sysFn {}).blocks[0]'(by simp [sysFn]) =
      ops block0Is ++ [.jcc .be (.label 1)] ++ ops [.movRR .r8 .rax] := rfl
  rw [e] at hr
  obtain ⟨T, x, hT, hx, rfl⟩ := res_opsJcc hr
  rw [label_sys (by decide) hT, labelOff_sys.2.1] at hx
  exact ⟨x, hx, hcd⟩

/-- The registers that block 0 writes. -/
def block0Regs : List Reg := [.rax, .rcx, .rdx, .r8]

/-- A word load in the stack region of bytes known as those of `v`. -/
theorem load_word {m : Memory} {lo N : Nat} {a v : UInt64} (hR : Sel.Region m lo N) (h₁ : lo ≤ a.toNat)
    (h₂ : a.toNat + 8 ≤ lo + 8 * N) (hb : Sel.bytesFrom m a 8 = natBytes 8 v.toNat) :
    load64 m a = some v := by
  rw [load_at hR h₁ h₂, hb]; simp [decodeLE_natBytes8]

/-- `jbe` after the comparison of a length below `2^31` with `2^31 - 1` jumps. -/
theorem be_cap {n : UInt64} (h : n.toNat < 2 ^ 31) :
    Cond.eval (Alu.eval .cmp n 0x7FFFFFFF).2 .be = true := by
  simp only [Alu.eval, flagsOf, Cond.eval]
  by_cases e : n = 0x7FFFFFFF
  · subst e; decide
  · have : n < 0x7FFFFFFF := by
      rw [UInt64.lt_iff_toNat_lt]
      have : n.toNat ≠ 0x7FFFFFFF := fun h' => e (UInt64.toNat_inj.mp h')
      simp; omega
    simp [this]

/-- Block 0, where `GetStdHandle` returns with the handle in `rax`: the handle goes to `rcx`, the
buffer and the length saved in the frame to `rdx` and `r8`, and the `jbe` over the cap of the
length jumps to block 1 because the length is below `2^31`. -/
theorem run_block0 {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 buf n : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 114)
    (hsp : u.regs.gpr .rsp = frameSp sp0) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (hbuf : Sel.bytesFrom u.mem (frameSp sp0 + UInt64.ofNat 56) 8 = natBytes 8 buf.toNat)
    (hn : Sel.bytesFrom u.mem (frameSp sp0 + UInt64.ofNat 64) 8 = natBytes 8 n.toNat)
    (hn31 : n.toNat < 2 ^ 31) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 6 u' ∧ u'.regs.rip = a₀ + UInt64.ofNat 155 ∧
      u'.regs.gpr .rcx = u.regs.gpr .rax ∧ u'.regs.gpr .rdx = buf ∧ u'.regs.gpr .r8 = n ∧
      (∀ r, r ∉ block0Regs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      u'.mem = u.mem := by
  obtain ⟨x, hx, hcd⟩ := hc.block0
  obtain ⟨hc₁, hc₃⟩ := code_split hcd
  obtain ⟨hc₁, hc₂⟩ := code_split hc₁
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hT := hR.top
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have ta : ∀ k : Nat, k ≤ 72 → (frameSp sp0 + UInt64.ofNat k).toNat = (frameSp sp0).toNat + k :=
    fun k hk => by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have a56 := ta 56 (by omega)
  have a64 := ta 64 (by omega)
  have l56 := load_word hR (by rw [a56]; omega) (by rw [a56]; omega) hbuf
  have l64 := load_word hR (by rw [a64]; omega) (by rw [a64]; omega) hn
  have ld : ∀ {mm : Memory} {a a' v : UInt64}, load64 mm a = some v → a' = a → load64 mm a' = some v := by
    intros; subst_vars; assumption
  have w0 : (sp0 - frameSp sp0).toNat ≤ sysStack := by
    simpa using win_sub (sp0 := sp0) (d := 0) (by omega) (by omega)
  have hq : inWin sp0 u = true := by simp [inWin, hsp, w0]
  have hg : ∃ u', go oracle (inWin sp0) block0Is u = some u' ∧ u'.regs.gpr .rcx = u.regs.gpr .rax ∧
      u'.regs.gpr .rdx = buf ∧ u'.regs.gpr .r8 = n ∧
      (∀ r, r ∉ block0Regs → u'.regs.gpr r = u.regs.gpr r) ∧
      u'.regs.flags = (Alu.eval .cmp n 0x7FFFFFFF).2 ∧ u'.world = u.world ∧ u'.mem = u.mem := by
    simp only [block0Is]
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, hsp, w0]) ?_
    refine go_load hh (v := buf) (ld l56 (by simp [Mem.addr, fr, State.withRegs, Regs.set, hsp]; decide))
      (by simp [inWin, State.withRegs, Regs.set, hsp, w0]) ?_
    refine go_load hh (v := n) (ld l64 (by simp [Mem.addr, fr, State.withRegs, Regs.set, hsp]; decide))
      (by simp [inWin, State.withRegs, Regs.set, hsp, w0]) ?_
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, Regs.set, hsp, w0]) ?_
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, Alu.writes, Regs.set, hsp, w0]) ?_
    refine ⟨_, rfl, by simp [State.withRegs, Regs.set, Alu.writes], by simp [State.withRegs, Regs.set, Alu.writes],
      by simp [State.withRegs, Regs.set, Alu.writes], fun r hr => ?_, by simp [State.withRegs, Regs.set, Alu.writes]; rfl,
      rfl, rfl⟩
    simp only [block0Regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [State.withRegs, Regs.set, Alu.writes, hr]
  obtain ⟨u₁, hg, hcx₁, hdx₁, hr8₁, hr₁, hfl₁, hw₁, hm₁⟩ := hg
  obtain ⟨hRun, hpc⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact hc₁) hq hg
  have hJ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .jcc .be x) (c + 5) hc.wx
    (hF.trans hRun.2) (by rw [hw₁]; exact hh) (by rw [hpc, hp]; simpa using hc₂)
    (s' := u₁.jump (a₀ + UInt64.ofNat 155))
    (by simp only [exec, hfl₁, be_cap hn31, ite_true, hpc, hp]; rw [← hx]; rfl) hRun.last
    hRun.last
  refine ⟨_, hRun.trans hJ, rfl, hcx₁, hdx₁, hr8₁, hr₁, hw₁, hm₁⟩

/-- Block 1 up to its `je`: the address of the count word in `r9`, the count word and the fifth
argument zeroed, the test of `write` and the address of `WriteFile`. -/
def block1Is : List Instr :=
  [.lea .r9 (fr 40), .storeI (fr 40) 0, .storeI (fr 32) 0, .load .rax (fr 48), .aluRI .cmp .rax 1,
    .load .rax (slotMem {} 2)]

/-- Block 1 at `a₀ + 155`, whose `je` jumps to block 2 at `a₀ + 222`. -/
theorem Ctx.block1 {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀) :
    ∃ x, a₀ + UInt64.ofNat 155 + UInt64.ofNat (block1Is.flatMap encode).length + 6 + sext32 x =
        a₀ + UInt64.ofNat 222 ∧
      m.CodeAt (a₀ + UInt64.ofNat 155)
        ((block1Is ++ [Instr.jcc .e x] ++ [Instr.load .rax (slotMem {} 3)]).flatMap encode) := by
  obtain ⟨is, hr, hcd⟩ := hc.blockCode 1 (by omega)
  rw [labelOff_sys.2.1] at hr hcd
  have e : (sysFn {}).blocks[1]'(by simp [sysFn]) =
      ops block1Is ++ [.jcc .e (.label 2)] ++ ops [.load .rax (slotMem {} 3)] := rfl
  rw [e] at hr
  obtain ⟨T, x, hT, hx, rfl⟩ := res_opsJcc hr
  rw [label_sys (by decide) hT, labelOff_sys.2.2.1] at hx
  exact ⟨x, hx, hcd⟩

/-- `je` after a comparison jumps exactly when the operands are equal. -/
theorem e_cmp (v w : UInt64) : Cond.eval (Alu.eval .cmp v w).2 .e = decide (v = w) := by
  simp only [Alu.eval, flagsOf, Cond.eval]
  by_cases h : v = w
  · simp [h]
  · simp [h]; intro h'; exact h (by grind)

/-- Block 1: `r9` gets the address of the count word at `rsp + 40`, which is zeroed with the fifth
argument at `rsp + 32`, and `rax` the address of `WriteFile` when the saved call number is 1 and
that of `ReadFile` otherwise; the run reaches block 2 at `a₀ + 222` in 7 or 8 steps. -/
theorem run_block1 {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 D v : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 155)
    (hD : symTab endSym = some D) (hbx : u.regs.gpr .rbx = idataAt D)
    (hsp : u.regs.gpr .rsp = frameSp sp0) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (hv : Sel.bytesFrom u.mem (frameSp sp0 + UInt64.ofNat 48) 8 = natBytes 8 v.toNat) (c : Nat) :
    ∃ u' n, Run oracle (fun x => inWin sp0 x = true) u c n u' ∧ 0 < n ∧ n ≤ 8 ∧
      u'.regs.rip = a₀ + UInt64.ofNat 222 ∧
      u'.regs.gpr .rax = k32Addr (if v = 1 then 2 else 3) ∧
      u'.regs.gpr .r9 = frameSp sp0 + UInt64.ofNat 40 ∧
      (∀ r, r ≠ .rax → r ≠ .r9 → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      Sel.Region u'.mem lo N ∧
      Sel.bytesFrom u'.mem (frameSp sp0 + UInt64.ofNat 32) 8 = natBytes 8 0 ∧
      Sel.bytesFrom u'.mem (frameSp sp0 + UInt64.ofNat 40) 8 = natBytes 8 0 ∧
      Keeps u.mem u'.mem ((frameSp sp0).toNat + 32) ((frameSp sp0).toNat + 48) := by
  obtain ⟨x, hx, hcd⟩ := hc.block1
  rw [List.append_assoc] at hcd
  obtain ⟨hc₁, hc₂₃⟩ := code_split hcd
  obtain ⟨hc₂, hc₃⟩ := code_split (xs := [Instr.jcc .e x]) hc₂₃
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hT := hR.top
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have ta : ∀ k : Nat, k ≤ 72 → (frameSp sp0 + UInt64.ofNat k).toNat = (frameSp sp0).toNat + k :=
    fun k hk => by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have a32 := ta 32 (by omega)
  have a40 := ta 40 (by omega)
  have a48 := ta 48 (by omega)
  obtain ⟨m1, hs1, hR1, hF1, hb1, ho1⟩ := store_at hR (a := frameSp sp0 + UInt64.ofNat 40)
    (by rw [a40]; omega) (by rw [a40]; omega) (sext32 0)
  obtain ⟨m2, hs2, hR2, hF2, hb2, ho2⟩ := store_at hR1 (a := frameSp sp0 + UInt64.ofNat 32)
    (by rw [a32]; omega) (by rw [a32]; omega) (sext32 0)
  rw [a40] at ho1; rw [a32] at ho2
  have l48 := load_word hR2 (by rw [a48]; omega) (by rw [a48]; omega) (by
    rw [ho2.bytesFrom (by rw [a48]; omega) (by rw [a48]; omega),
      ho1.bytesFrom (by rw [a48]; omega) (by rw [a48]; omega)]; exact hv)
  have hs := hc.sys.frame (hF.trans (hF1.trans hF2))
  have ld : ∀ {mm : Memory} {a a' v : UInt64}, load64 mm a = some v → a' = a → load64 mm a' = some v := by
    intros; subst_vars; assumption
  have st : ∀ {mm mm' : Memory} {a a' v : UInt64}, store64 mm a v = some mm' → a' = a →
      store64 mm a' v = some mm' := by intros; subst_vars; assumption
  have w0 : (sp0 - frameSp sp0).toNat ≤ sysStack := by
    simpa using win_sub (sp0 := sp0) (d := 0) (by omega) (by omega)
  have hq : inWin sp0 u = true := by simp [inWin, hsp, w0]
  have hg : ∃ u', go oracle (inWin sp0) block1Is u = some u' ∧ u'.regs.gpr .rax = k32Addr 2 ∧
      u'.regs.gpr .r9 = frameSp sp0 + UInt64.ofNat 40 ∧
      (∀ r, r ≠ .rax → r ≠ .r9 → u'.regs.gpr r = u.regs.gpr r) ∧
      u'.regs.flags = (Alu.eval .cmp v (sext32 1)).2 ∧ u'.world = u.world ∧ u'.mem = m2 := by
    simp only [block1Is]
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, Regs.set, hsp, w0]) ?_
    refine go_storeI hh (st hs1 (by simp [Mem.addr, fr, State.withRegs, Regs.set, hsp]; decide))
      (by simp [inWin, State.withRegs, Regs.set, hsp, w0]) ?_
    refine go_storeI hh (st hs2 (by simp [Mem.addr, fr, State.withRegs, Regs.set, hsp]; decide))
      (by simp [inWin, State.withRegs, Regs.set, hsp, w0]) ?_
    refine go_load hh (v := v) (ld l48 (by simp [Mem.addr, fr, State.withRegs, Regs.set, hsp]; decide))
      (by simp [inWin, State.withRegs, Regs.set, hsp, w0]) ?_
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, Alu.writes, Regs.set, hsp, w0]) ?_
    refine go_load hh (v := k32Addr 2) (ld (load_slot hs hD (k := 2) (by omega)) (by
      simp [Mem.addr, slotMem, State.withRegs, Alu.writes, Regs.set, hbx]; decide))
      (by simp [inWin, State.withRegs, Alu.writes, Regs.set, hsp, w0]) ?_
    refine ⟨_, rfl, by simp [State.withRegs, Regs.set], ?_, fun r h1 h2 => ?_,
      rfl, rfl, rfl⟩
    · simp [State.withRegs, Regs.set, Alu.writes, Mem.addr, fr, hsp, hp]; decide
    · simp [State.withRegs, Regs.set, Alu.writes, h1, h2]
  obtain ⟨u₁, hg, hax₁, hr9₁, hr₁, hfl₁, hw₁, hm₁⟩ := hg
  obtain ⟨hRun, hpc⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact hc₁) hq hg
  have hh₁ : u₁.world.halted = false := by rw [hw₁]; exact hh
  have hK : Keeps u.mem m2 ((frameSp sp0).toNat + 32) ((frameSp sp0).toNat + 48) :=
    (ho1.mono (by omega) (by omega)).trans (ho2.mono (by omega) (by omega))
  have h32 : Sel.bytesFrom m2 (frameSp sp0 + UInt64.ofNat 32) 8 = natBytes 8 0 := hb2
  have h40 : Sel.bytesFrom m2 (frameSp sp0 + UInt64.ofNat 40) 8 = natBytes 8 0 := by
    rw [ho2.bytesFrom (by rw [a40]; omega) (by rw [a40]; omega)]; exact hb1
  have hj := e_cmp v (sext32 1)
  rw [show sext32 1 = 1 by decide] at hj hfl₁
  by_cases hv1 : v = 1
  · have hJ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .jcc .e x) (c + 6) hc.wx
      (hF.trans hRun.2) hh₁ (by rw [hpc, hp]; simpa using hc₂)
      (s' := u₁.jump (a₀ + UInt64.ofNat 222))
      (by simp only [exec, hfl₁, hv1, hpc, hp]; rw [← hx]; rfl) hRun.last
      hRun.last
    refine ⟨_, 7, hRun.trans hJ, by omega, by omega, rfl, by simp [State.jump, hax₁, hv1], hr9₁, hr₁,
      hw₁, hm₁ ▸ hR2, hm₁ ▸ h32, hm₁ ▸ h40, hm₁ ▸ hK⟩
  · have hg' : ∃ u', go oracle (inWin sp0) [Instr.jcc .e x, .load .rax (slotMem {} 3)] u₁ = some u' ∧
        u'.regs = { u₁.regs.set .rax (k32Addr 3) with
          rip := u₁.regs.rip + UInt64.ofNat ([Instr.jcc .e x, .load .rax (slotMem {} 3)].flatMap encode).length } ∧
        u'.world = u₁.world ∧ u'.mem = u₁.mem := by
      refine go_jccNot hh₁ (by rw [hfl₁, hj]; simpa using hv1) hRun.last ?_
      refine go_load hh₁ (v := k32Addr 3) (ld (load_slot (hm₁ ▸ hs) hD (k := 3) (by omega)) (by
        simp [Mem.addr, slotMem, State.jump, hr₁ .rbx (by decide) (by decide), hbx]; decide))
        (by simpa [inWin, State.jump, State.withRegs, Regs.set] using hRun.last) ?_
      refine ⟨_, rfl, ?_, rfl, rfl⟩
      simp only [State.jump, Regs.set, UInt64.add_assoc, ← UInt64.ofNat_add]
      rfl
    obtain ⟨u₂, hg', hr₂, hw₂, hm₂⟩ := hg'
    obtain ⟨hRun', -⟩ := run_go (q := inWin sp0) (c + 6) hc.wx (hF.trans hRun.2)
      (by rw [hpc, hp]; exact hc₂₃) hRun.last hg'
    refine ⟨_, 6 + 2, hRun.trans hRun', by omega, by omega, ?_, by simp [hr₂, Regs.set, hv1], ?_,
      fun r h1 h2 => ?_, hw₂.trans hw₁, ?_, ?_, ?_, ?_⟩
    · rw [hr₂, hpc, hp]
      simp only [UInt64.add_assoc, ← UInt64.ofNat_add]
      rfl
    · simp [hr₂, Regs.set, hr9₁]
    · simp [hr₂, Regs.set, h1, hr₁ r h1 h2]
    · rw [hm₂, hm₁]; exact hR2
    · rw [hm₂, hm₁]; exact h32
    · rw [hm₂, hm₁]; exact h40
    · rw [hm₂, hm₁]; exact hK

/-- Block 2 at `a₀ + 222`, the call of the address in `rax`, which returns to block 3 at
`a₀ + 233`. -/
theorem Ctx.block2 {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀) :
    ∃ x, a₀ + UInt64.ofNat 222 + 7 + sext32 x = a₀ + UInt64.ofNat 233 ∧
      m.CodeAt (a₀ + UInt64.ofNat 222)
        (([Instr.lea .r11 (.rip x), .push .r11, .push .rax] ++ [Instr.ret]).flatMap encode) := by
  obtain ⟨is, hr, hcd⟩ := hc.blockCode 2 (by omega)
  rw [labelOff_sys.2.2.1] at hr hcd
  have e : (sysFn {}).blocks[2]'(by simp [sysFn]) = ops [] ++ callRax 3 := rfl
  rw [e] at hr
  obtain ⟨T, x, hT, hx, rfl⟩ := res_opsCall hr
  rw [label_sys (by decide) hT, labelOff_sys.2.2.2.1] at hx
  exact ⟨x, by simpa using hx, hcd⟩

/-- Block 2: the call of the model function whose address is in `rax`, which enters it with the
return address `a₀ + 233` of block 3 at `rsp`, 8 below the frame. Only `r11`, `rsp` and the
16 bytes below the frame change. -/
theorem run_block2 {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 222)
    (hsp : u.regs.gpr .rsp = frameSp sp0) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 4 u' ∧ u'.regs.rip = u.regs.gpr .rax ∧
      u'.regs.gpr .rsp = frameSp sp0 - 8 ∧
      (∀ r, r ≠ .rsp → r ≠ .r11 → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      Sel.Region u'.mem lo N ∧
      Sel.bytesFrom u'.mem (frameSp sp0 - 8) 8 = natBytes 8 (a₀ + 233).toNat ∧
      Keeps u.mem u'.mem ((frameSp sp0).toNat - 16) (frameSp sp0).toNat := by
  obtain ⟨x, hx, hcd⟩ := hc.block2
  obtain ⟨hc₁, hc₂⟩ := code_split hcd
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have t8 := frameSp_sub (sp0 := sp0) (by omega) (d := 8) (by omega)
  have t16 := frameSp_sub (sp0 := sp0) (by omega) (d := 16) (by omega)
  obtain ⟨m1, hs1, hR1, -, hb1, ho1⟩ := store_at hR (a := frameSp sp0 - UInt64.ofNat 8)
    (by rw [t8]; omega) (by rw [t8]; omega) (a₀ + 233)
  obtain ⟨m2, hs2, hR2, -, hb2, ho2⟩ := store_at hR1 (a := frameSp sp0 - UInt64.ofNat 16)
    (by rw [t16]; omega) (by rw [t16]; omega) (u.regs.gpr .rax)
  rw [t8] at ho1; rw [t16] at ho2
  have st : ∀ {mm mm' : Memory} {a a' v v' : UInt64}, store64 mm a v = some mm' → a' = a → v' = v →
      store64 mm a' v' = some mm' := by intros; subst_vars; assumption
  have w : ∀ d : Nat, d ≤ 16 → (sp0 - (frameSp sp0 - UInt64.ofNat d)).toNat ≤ sysStack :=
    fun d hd => win_sub (by omega) hd
  have w0 : (sp0 - frameSp sp0).toNat ≤ sysStack := by simpa using w 0 (by omega)
  have hg : ∃ u', go oracle (inWin sp0) [Instr.lea .r11 (.rip x), .push .r11, .push .rax] u = some u' ∧
      u'.regs.gpr .rsp = frameSp sp0 - 16 ∧
      (∀ r, r ≠ .rsp → r ≠ .r11 → u'.regs.gpr r = u.regs.gpr r) ∧
      u'.world = u.world ∧ u'.mem = m2 := by
    refine go_ex hh rfl rfl (by simp [inWin, State.withRegs, hsp, w0]) ?_
    refine go_push hh (st hs1 (by simp [State.withRegs, hsp]) (by
      simp only [State.withRegs, Mem.addr, hp, Regs.set]
      rw [show (encode (Instr.lea .r11 (.rip x))).length = 7 from rfl]
      simp
      grind)) (by
      simp [inWin, State.withRegs, hsp]; exact w 8 (by omega)) ?_
    refine go_push hh (st hs2 (by simp [State.withRegs, hsp]; grind) (by
      simp [State.withRegs, Regs.set])) (by
      simp [inWin, State.withRegs, hsp, sub_sub_eq]; exact w 16 (by omega)) ?_
    refine ⟨_, rfl, by simp [State.withRegs, hsp]; grind, fun r h1 h2 => ?_, rfl, rfl⟩
    simp [State.withRegs, Regs.set, h1, h2]
  obtain ⟨u₁, hg, hsp₁, hr₁, hw₁, hm₁⟩ := hg
  obtain ⟨hR₁, hpc₁⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact hc₁)
    (by simp [inWin, hsp, w0]) hg
  have hld : load64 u₁.mem (u₁.regs.gpr .rsp) = some (u.regs.gpr .rax) := by
    rw [hm₁, hsp₁, show (frameSp sp0 - 16 : UInt64) = frameSp sp0 - UInt64.ofNat 16 from rfl]
    exact load_word hR2 (by rw [t16]; omega) (by rw [t16]; omega) hb2
  have hR₂ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .ret) (c + 3) hc.wx
    (hF.trans hR₁.2) (by rw [hw₁]; exact hh) (by rw [hpc₁, hp]; simpa using hc₂)
    (s' := u₁.withRegs { u₁.regs.set .rsp (u₁.regs.gpr .rsp + 8) with rip := u.regs.gpr .rax })
    (by simp [exec, hld]) hR₁.last
    (by simp [inWin, State.withRegs, hsp₁]; rw [show frameSp sp0 - 16 + 8 = frameSp sp0 - 8 by grind]
        exact w 8 (by omega))
  refine ⟨_, hR₁.trans hR₂, rfl, by simp [State.withRegs, hsp₁]; grind, fun r h1 h2 => ?_, hw₁,
    hm₁ ▸ hR2, ?_, ?_⟩
  · simp [State.withRegs, Regs.set, h1, hr₁ r h1 h2]
  · show Sel.bytesFrom u₁.mem _ 8 = _
    rw [hm₁, show (frameSp sp0 - 8 : UInt64) = frameSp sp0 - UInt64.ofNat 8 from rfl,
      ho2.bytesFrom (by rw [t8]; omega) (by have := hR.top; rw [t8]; omega)]; exact hb1
  · show Keeps u.mem u₁.mem _ _
    rw [hm₁]
    exact (ho1.mono (by omega) (by omega)).trans (ho2.mono (by omega) (by omega))

/-! ## The model code of `WriteFile` and `ReadFile` -/

/-- The guard of `WriteFile` and `ReadFile`: the fifth argument, at `rsp + 40`, compared with 0. -/
def fileGuard : List Instr := [.load .r10 (.base .rsp 40), .aluRI .cmp .r10 0]

/-- The arguments of the system call `nr` on descriptor `-10 - rcx` with the buffer `rdx` and the
low 32 bits of `r8`. -/
def filePre (nr : UInt64) : List Instr :=
  [.movRI .rdi (0 - 10), .aluRR .sub .rdi .rcx, .movRR .rsi .rdx, .movRR .rdx .r8, .movRI .rcx 32,
    .shiftCL .shl .rdx, .shiftCL .shr .rdx, .movRI .rax nr]

/-- The store of the count and the result 1. -/
def fileOk : List Instr := [.store (.base .r9 0) .rax, .movRI .rax 1]

/-- The store of 0 as the count and the result 0. -/
def fileBad : List Instr := [.storeI (.base .r9 0) 0, .movRI .rax 0]

/-- `WriteFile` or `ReadFile` from its system call: the test of the result, the store of the
count and the result, the clobbered registers and the return. -/
def fileRest : List Instr :=
  [.syscall, .aluRI .cmp .rax 0, jccOver .l (fileOk ++ [.jmp (UInt32.ofNat (len fileBad))])] ++
    fileOk ++ [.jmp (UInt32.ofNat (len fileBad))] ++ fileBad ++ clobber ++ [.ret]

/-- The tail of `WriteFile` or `ReadFile` after its guard. -/
def fileTail (nr : UInt64) : List Instr := filePre nr ++ fileRest

/-- The instructions of `WriteFile` or `ReadFile` are at `k32Addr k`. -/
theorem file_code {m : Memory} (h : m.CodeAt k32Base k32Page.bytes) {k : Nat} {nr : UInt64}
    (hk : k32Fns[k]? = some (fileIo nr)) :
    m.CodeAt (k32Addr k) ((checkIs (shadow ++ fileGuard ++ [jccOver .ne (fileTail nr)] ++ fileTail nr) ++
      shadow ++ (fileGuard ++ [jccOver .ne (fileTail nr)] ++ filePre nr) ++ fileRest).flatMap encode) := by
  have hc := k32_code h hk
  have e : fileIo nr = (checkIs (shadow ++ fileGuard ++ [jccOver .ne (fileTail nr)] ++ fileTail nr) ++
      shadow ++ (fileGuard ++ [jccOver .ne (fileTail nr)] ++ filePre nr) ++ fileRest).flatMap encode ++ stuck := by
    simp [fileIo, withChecks, checkIs, fileGuard, fileTail, fileRest, filePre, fileOk, fileBad]
  rw [e] at hc
  exact (Sel.codeAt_append _ _ _ _ hc).1

/-- A shift by `cl` in a stretch whose end satisfies `P`, when the count is not zero. -/
theorem go_shift {oracle : Oracle} {q : State → Bool} {P : State → Prop} {op : Shift} {d : Reg}
    {is : List Instr} {s : State} (hh : s.world.halted = false) (hc : s.regs.gpr .rcx &&& 63 ≠ 0)
    (hq : q (s.withRegs { s.regs.set d (op.eval (s.regs.gpr d) (s.regs.gpr .rcx &&& 63)).1 with
      flags := (op.eval (s.regs.gpr d) (s.regs.gpr .rcx &&& 63)).2,
      rip := s.regs.rip + UInt64.ofNat (encode (.shiftCL op d)).length }) = true)
    (h : ∃ u, go oracle q is (s.withRegs { s.regs.set d (op.eval (s.regs.gpr d) (s.regs.gpr .rcx &&& 63)).1 with
      flags := (op.eval (s.regs.gpr d) (s.regs.gpr .rcx &&& 63)).2,
      rip := s.regs.rip + UInt64.ofNat (encode (.shiftCL op d)).length }) = some u ∧ P u) :
    ∃ u, go oracle q (.shiftCL op d :: is) s = some u ∧ P u :=
  go_ex hh (by simp only [exec, hc, ↓reduceIte]) (by simp [State.withRegs]) hq h

/-- The registers that `WriteFile` or `ReadFile` writes before its system call. -/
def preRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r10]

/-- `WriteFile` or `ReadFile` up to its system call, entered with `rsp` 8 below the frame and a
zero fifth argument at `frameSp sp0 + 32`: the alignment test and the guard pass, and the 19
instructions leave the call number `nr` in `rax`, the descriptor `-10 - rcx` in `rdi`, the buffer
`rdx` in `rsi` and the low 32 bits of `r8` in `rdx`. -/
theorem run_filePre {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 nr : UInt64}
    {k lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hk : k32Fns[k]? = some (fileIo nr))
    (hF : Memory.Frame m u.mem) (hh : u.world.halted = false) (hp : u.regs.rip = k32Addr k)
    (hsp : u.regs.gpr .rsp = frameSp sp0 - 8) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (h32 : Sel.bytesFrom u.mem (frameSp sp0 + UInt64.ofNat 32) 8 = natBytes 8 0) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 19 u' ∧
      u'.regs.rip = k32Addr k + UInt64.ofNat ((checkIs (shadow ++ fileGuard ++
        [jccOver .ne (fileTail nr)] ++ fileTail nr) ++ shadow ++
        (fileGuard ++ [jccOver .ne (fileTail nr)] ++ filePre nr)).flatMap encode).length ∧
      u'.regs.gpr .rax = nr ∧ u'.regs.gpr .rdi = (0 - 10) - u.regs.gpr .rcx ∧
      u'.regs.gpr .rsi = u.regs.gpr .rdx ∧ u'.regs.gpr .rdx = (u.regs.gpr .r8 <<< 32) >>> 32 ∧
      (∀ r, r ∉ preRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      Sel.Region u'.mem lo N ∧ Keeps u.mem u'.mem (frameSp sp0).toNat ((frameSp sp0).toNat + 32) := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hT := hR.top
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have a32 : (frameSp sp0 + UInt64.ofNat 32).toNat = (frameSp sp0).toNat + 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ld : ∀ {mm : Memory} {a a' v : UInt64}, load64 mm a = some v → a' = a → load64 mm a' = some v := by
    intros; subst_vars; assumption
  have hg : ∃ u', go oracle (inWin sp0) (checkIs (shadow ++ fileGuard ++ [jccOver .ne (fileTail nr)] ++
        fileTail nr) ++ shadow ++ (fileGuard ++ [jccOver .ne (fileTail nr)] ++ filePre nr)) u = some u' ∧
      u'.regs.gpr .rax = nr ∧ u'.regs.gpr .rdi = (0 - 10) - u.regs.gpr .rcx ∧
      u'.regs.gpr .rsi = u.regs.gpr .rdx ∧ u'.regs.gpr .rdx = (u.regs.gpr .r8 <<< 32) >>> 32 ∧
      (∀ r, r ∉ preRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = u.world ∧
      Sel.Region u'.mem lo N ∧ Keeps u.mem u'.mem (frameSp sp0).toNat ((frameSp sp0).toNat + 32) := by
    refine go_checks hh hsp hR hlo htop fun s' hg _ hw hR' _ hK hq => ?_
    have hg' : ∀ r, s'.regs.gpr r = (u.regs.set .rax 8).gpr r := fun r => congrFun hg r
    have hs : s'.world.halted = false := by rw [hw]; exact hh
    have l32 := load_word (v := 0) hR' (by rw [a32]; omega) (by rw [a32]; omega)
      (by rw [hK.bytesFrom (by rw [a32]; omega) (by rw [a32]; omega)]; exact h32)
    simp only [fileGuard, filePre, List.cons_append, List.nil_append]
    refine go_load hs (v := 0) (ld l32 (by
      simp [Mem.addr, hg', Regs.set, hsp]; rw [show sext32 40 = 8 + 32 by decide]; grind))
      (by simpa [inWin, State.withRegs, Regs.set, Alu.writes] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, Regs.set, Alu.writes] using hq) ?_
    refine go_jccNot hs (by simp [State.withRegs, flagsOf, Cond.eval, Regs.set])
      (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine go_shift hs (by simp [State.withRegs, State.jump, Regs.set, Alu.writes]; decide) (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine go_shift hs (by simp [State.withRegs, State.jump, Regs.set, Alu.writes]; decide) (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine go_ex hs rfl rfl (by simpa [inWin, State.withRegs, State.jump, Regs.set, Alu.writes] using hq) ?_
    refine ⟨_, rfl, by simp [State.withRegs, State.jump, Regs.set],
      by simp [State.withRegs, State.jump, Regs.set, Alu.writes, hg'],
      by simp [State.withRegs, State.jump, Regs.set, Alu.writes, hg'],
      by simp [State.withRegs, State.jump, Regs.set, Alu.writes, Shift.eval, hg']; rw [show (32 : UInt64) &&& 63 = 32 by decide], fun r hr => ?_, hw, hR', hK⟩
    simp only [preRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [State.withRegs, State.jump, Regs.set, Alu.writes, hg', hr]
  obtain ⟨u', hg, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
  obtain ⟨hRun, hpc⟩ := run_go (q := inWin sp0) c hc.wx hF
    (by rw [hp]; exact (code_split (file_code hc.sys.1.1 hk)).1)
    (by simp only [inWin, hsp, decide_eq_true_eq]; exact win_sub (d := 8) (by omega) (by omega)) hg
  exact ⟨u', hRun, by rw [hpc, hp], h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `jl` after the comparison of a word with 0 jumps exactly when the word's top bit is set. -/
theorem l_cmp0 (v : UInt64) : Cond.eval (Alu.eval .cmp v (sext32 0)).2 .l = msb v := by
  rw [show sext32 0 = 0 by decide]
  simp [Alu.eval, flagsOf, Cond.eval, show msb 0 = false by decide]

/-- The bytes of `xs ++ ys` at `q`, with the length `k` of the bytes of `xs`. -/
theorem code_split' {m : Memory} {q : UInt64} {xs ys : List Instr} {k : Nat}
    (h : m.CodeAt q ((xs ++ ys).flatMap encode)) (hk : (xs.flatMap encode).length = k) :
    m.CodeAt q (xs.flatMap encode) ∧ m.CodeAt (q + UInt64.ofNat k) (ys.flatMap encode) := by
  rw [← hk]; exact code_split h

/-- The end of a model function, entered with `rsp` 8 below the frame and the return address `R`
there: the 6 instructions of `clobber` and the return to `R`. They keep memory, the world, `rax`
and every register outside `gshRegs`. -/
theorem run_clobberRet {oracle : Oracle} {m : Memory} {sp0 R : UInt64} {lo N : Nat} {t : State}
    (hwx : m.WxorX) (hF : Memory.Frame m t.mem) (hh : t.world.halted = false)
    (hcd : m.CodeAt t.regs.rip ((clobber ++ [Instr.ret]).flatMap encode))
    (hsp : t.regs.gpr .rsp = frameSp sp0 - 8) (hR : Sel.Region t.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (hret : Sel.bytesFrom t.mem (frameSp sp0 - 8) 8 = natBytes 8 R.toNat) (c : Nat) :
    ∃ t', Run oracle (fun x => inWin sp0 x = true) t c 7 t' ∧ t'.regs.rip = R ∧
      t'.regs.gpr .rsp = frameSp sp0 ∧ t'.regs.gpr .rax = t.regs.gpr .rax ∧
      (∀ r, r ∉ gshRegs → t'.regs.gpr r = t.regs.gpr r) ∧ t'.mem = t.mem ∧ t'.world = t.world := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have t8 := frameSp_sub (sp0 := sp0) (by omega) (d := 8) (by omega)
  have hq : inWin sp0 t = true := by
    simp only [inWin, hsp, decide_eq_true_eq]; exact win_sub (d := 8) (by omega) (by omega)
  obtain ⟨hc₁, hc₂⟩ := code_split hcd
  have hg : ∃ t₁, go oracle (inWin sp0) clobber t = some t₁ ∧ t₁.regs.gpr .rsp = frameSp sp0 - 8 ∧
      t₁.regs.gpr .rax = t.regs.gpr .rax ∧ (∀ r, r ∉ gshRegs → t₁.regs.gpr r = t.regs.gpr r) ∧
      t₁.mem = t.mem ∧ t₁.world = t.world := by
    simp only [clobber, List.map_cons, List.map_nil]
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine ⟨_, rfl, by simp [State.withRegs, Regs.set, hsp], by simp [State.withRegs, Regs.set],
      fun r hr => ?_, rfl, rfl⟩
    simp only [gshRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [State.withRegs, Regs.set, hr]
  obtain ⟨t₁, hg, hsp₁, hax₁, hr₁, hm₁, hw₁⟩ := hg
  obtain ⟨hRun, hpc⟩ := run_go (q := inWin sp0) c hwx hF hc₁ hq hg
  have hld : load64 t₁.mem (t₁.regs.gpr .rsp) = some R := by
    have t8' : (frameSp sp0 - 8).toNat = (frameSp sp0).toNat - 8 := t8
    rw [hsp₁, hm₁]
    exact load_word hR (by rw [t8']; omega) (by rw [t8']; omega) hret
  have hR₂ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .ret) (c + 6) hwx
    (hF.trans hRun.2) (by rw [hw₁]; exact hh) (by rw [hpc]; simpa using hc₂)
    (s' := t₁.withRegs { t₁.regs.set .rsp (t₁.regs.gpr .rsp + 8) with rip := R })
    (by simp [exec, hld]) hRun.last
    (by simp [inWin, State.withRegs, hsp₁, show frameSp sp0 - 8 + 8 = frameSp sp0 by grind]
        simpa using win_sub (sp0 := sp0) (d := 0) (by omega) (by omega))
  refine ⟨_, hRun.trans hR₂, rfl, by simp [State.withRegs, hsp₁], by simp [State.withRegs, Regs.set, hax₁],
    fun r hr => ?_, hm₁, hw₁⟩
  have : r ≠ .rsp := fun e => hr (by simp [e, gshRegs])
  simp [State.withRegs, Regs.set, this, hr₁ r hr]

/-- `WriteFile` or `ReadFile` from its system call, whose result is `V`: the count `V` and the
result 1 when `V` is non-negative as a signed word, else 0 for both; then the clobbered registers
and the return to the address `R` at `rsp`, in at most 13 steps. -/
theorem run_fileRest {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 R V : UInt64}
    {lo N : Nat} {u : State} {M : Memory} {W : World} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hcd : m.CodeAt u.regs.rip (fileRest.flatMap encode))
    (hsp : u.regs.gpr .rsp = frameSp sp0 - 8) (hr9 : u.regs.gpr .r9 = frameSp sp0 + UInt64.ofNat 40)
    (hR : Sel.Region u.mem lo N) (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (ht : linux.trap oracle u = some ⟨u.regs.set .rax V, M, W⟩) (hW : W.halted = false)
    (hret : Sel.bytesFrom M (frameSp sp0 - 8) 8 = natBytes 8 R.toNat) (c : Nat) :
    ∃ u' n, Run oracle (fun x => inWin sp0 x = true) u c n u' ∧ 0 < n ∧ n ≤ 13 ∧ u'.regs.rip = R ∧
      u'.regs.gpr .rsp = frameSp sp0 ∧ u'.regs.gpr .rax = (if msb V then 0 else 1) ∧
      (∀ r, r ∉ gshRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = W ∧ Sel.Region u'.mem lo N ∧
      Sel.bytesFrom u'.mem (frameSp sp0 + UInt64.ofNat 40) 8 =
        natBytes 8 (if msb V then 0 else V).toNat ∧
      Keeps M u'.mem ((frameSp sp0).toNat + 40) ((frameSp sp0).toNat + 48) := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hT := hR.top
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have hFM : Memory.Frame u.mem M := (linux.trap_respects oracle _ _ ht).1
  have hRM := Sel.region_frame hR hFM
  have a40 : (frameSp sp0 + UInt64.ofNat 40).toNat = (frameSp sp0).toNat + 40 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have t8 : (frameSp sp0 - 8).toNat = (frameSp sp0).toNat - 8 := frameSp_sub (by omega) (d := 8) (by omega)
  have w8 : inWin sp0 u = true := by
    simp only [inWin, hsp, decide_eq_true_eq]; exact win_sub (d := 8) (by omega) (by omega)
  have st : ∀ {mm mm' : Memory} {a a' v v' : UInt64}, store64 mm a v = some mm' → a' = a → v' = v →
      store64 mm a' v' = some mm' := by intros; subst_vars; assumption
  -- the code, cut at the jumps
  have e : fileRest = ([Instr.syscall, .aluRI .cmp .rax 0] ++
      [jccOver .l (fileOk ++ [.jmp (UInt32.ofNat (len fileBad))])]) ++ (fileOk ++
      ([Instr.jmp (UInt32.ofNat (len fileBad))] ++ (fileBad ++ (clobber ++ [Instr.ret])))) := by
    simp [fileRest]
  rw [e] at hcd
  obtain ⟨hcA, hcd⟩ := code_split' hcd (k := 15) rfl
  obtain ⟨hcS, hcJl⟩ := code_split' hcA (k := 9) rfl
  obtain ⟨hcOk, hcd⟩ := code_split' hcd (k := 17) rfl
  obtain ⟨hcJm, hcd⟩ := code_split' hcd (k := 5) rfl
  obtain ⟨hcBad, hcCl⟩ := code_split' hcd (k := 21) rfl
  simp only [ofNat_add3, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hcOk hcJm hcBad hcCl hcJl
  -- the system call and the test of its result
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : State, s₁ = State.withRegs (⟨u.regs.set .rax V, M, W⟩ : State)
    { ((u.regs.set .rax V).set .rcx (u.regs.rip + UInt64.ofNat (encode .syscall).length)).set .r11
      (u.regs.set .rax V).flags.image with rip := u.regs.rip + UInt64.ofNat (encode .syscall).length } :=
    ⟨_, rfl⟩
  have hq₁ : inWin sp0 s₁ = true := by simpa [hs₁, inWin, State.withRegs, Regs.set] using w8
  have hg₁ : ∃ s₂, go oracle (inWin sp0) [Instr.syscall, .aluRI .cmp .rax 0] u = some s₂ ∧
      s₂.regs.gpr = s₁.regs.gpr ∧ s₂.regs.flags = (Alu.eval .cmp V (sext32 0)).2 ∧
      s₂.mem = M ∧ s₂.world = W := by
    rw [go_cons hh (by rw [hs₁]; simp [exec, ht]) (by simp [hs₁, State.withRegs]) hq₁]
    rw [go_cons (by rw [hs₁]; exact hW) rfl rfl (by simpa [inWin, State.withRegs, Alu.writes] using hq₁)]
    exact ⟨_, rfl, by simp [State.withRegs, Alu.writes],
      by rw [hs₁]; simp [State.withRegs, Regs.set, Alu.writes, Alu.eval], by rw [hs₁]; rfl, by rw [hs₁]; rfl⟩
  obtain ⟨s₂, hg₁, hgpr₂, hfl₂, hm₂, hw₂⟩ := hg₁
  obtain ⟨hRun₁, hpc₁⟩ := run_go (q := inWin sp0) c hc.wx hF hcS w8 hg₁
  have hpc₁' : s₂.regs.rip = u.regs.rip + UInt64.ofNat 9 := hpc₁
  have hr₂ : ∀ r, r ∉ gshRegs → s₂.regs.gpr r = u.regs.gpr r := fun r hr => by
    simp only [gshRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hgpr₂, hs₁]; simp [State.withRegs, Regs.set, hr]
  have hsp₂ : s₂.regs.gpr .rsp = frameSp sp0 - 8 := by
    rw [hgpr₂, hs₁]; simp [State.withRegs, Regs.set, hsp]
  have hr9₂ : s₂.regs.gpr .r9 = frameSp sp0 + UInt64.ofNat 40 := by
    rw [hgpr₂, hs₁]; simp [State.withRegs, Regs.set, hr9]
  have hax₂ : s₂.regs.gpr .rax = V := by rw [hgpr₂, hs₁]; simp [State.withRegs, Regs.set]
  have hq₂ : inWin sp0 s₂ = true := hRun₁.last
  -- the jump on the sign of the result
  obtain ⟨s₃, hs₃⟩ : ∃ s₃ : State,
      s₃ = s₂.jump (if msb V then u.regs.rip + UInt64.ofNat 37 else u.regs.rip + UInt64.ofNat 15) := ⟨_, rfl⟩
  have hRun₂ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (c + 2) hc.wx (hF.trans hRun₁.2)
    (by rw [hw₂]; exact hW) (by rw [hpc₁']; exact hcJl) (s' := s₃)
    (by
      rw [hs₃]; simp only [exec, jccOver, hfl₂, l_cmp0, hpc₁']
      congr 2; split
      · rw [show sext32 (UInt32.ofNat (len (fileOk ++ [.jmp (UInt32.ofNat (len fileBad))]))) =
          UInt64.ofNat 22 by decide]
        simp only [ofNat_add3]; rfl
      · simp only [ofNat_add3]; rfl) hq₂
    (by simpa [hs₃, inWin, State.jump] using hq₂)
  have hRun₃ := hRun₁.trans hRun₂
  have hq₃ : inWin sp0 s₃ = true := hRun₂.last
  have hw₃ : s₃.world = W := by rw [hs₃, ← hw₂]; rfl
  have e0 : sext32 0 = 0 := by decide
  -- the clobbered registers and the return, from the address of `clobber`
  have fin : ∀ (t : State) (n : Nat) (w res : UInt64) (m1 : Memory),
      Run oracle (fun x => inWin sp0 x = true) u c n t → n ≤ 6 →
      t.regs.rip = u.regs.rip + UInt64.ofNat 58 → t.regs.gpr .rax = res →
      (∀ r, r ∉ gshRegs → t.regs.gpr r = u.regs.gpr r) → t.regs.gpr .rsp = frameSp sp0 - 8 →
      t.mem = m1 → t.world = W → Sel.Region m1 lo N →
      Sel.bytesFrom m1 (frameSp sp0 + UInt64.ofNat 40) 8 = natBytes 8 w.toNat →
      Keeps M m1 ((frameSp sp0 + UInt64.ofNat 40).toNat) ((frameSp sp0 + UInt64.ofNat 40).toNat + 8) →
      ∃ u' n, Run oracle (fun x => inWin sp0 x = true) u c n u' ∧ 0 < n ∧ n ≤ 13 ∧ u'.regs.rip = R ∧
        u'.regs.gpr .rsp = frameSp sp0 ∧ u'.regs.gpr .rax = res ∧
        (∀ r, r ∉ gshRegs → u'.regs.gpr r = u.regs.gpr r) ∧ u'.world = W ∧ Sel.Region u'.mem lo N ∧
        Sel.bytesFrom u'.mem (frameSp sp0 + UInt64.ofNat 40) 8 = natBytes 8 w.toNat ∧
        Keeps M u'.mem ((frameSp sp0).toNat + 40) ((frameSp sp0).toNat + 48) := by
    intro t n w res m1 hRun hn hpc hax hr hsp' hm hw hR1 hb1 hK1
    rw [a40] at hK1
    obtain ⟨t', hRun', hpc', hsp'', hax', hr', hm', hw'⟩ := run_clobberRet (R := R) (c := c + n) hc.wx
      (hF.trans hRun.2) (by rw [hw]; exact hW) (by rw [hpc]; exact hcCl) hsp' (by rw [hm]; exact hR1)
      hlo htop (by rw [hm, hK1.bytesFrom (by rw [t8]; omega) (by rw [t8]; omega)]; exact hret)
    refine ⟨t', n + 7, hRun.trans hRun', by omega, by omega, hpc', hsp'', by rw [hax', hax],
      fun r h => by rw [hr' r h, hr r h], by rw [hw', hw], by rw [hm', hm]; exact hR1,
      by rw [hm', hm]; exact hb1, by rw [hm', hm]; exact hK1.mono (by omega) (by omega)⟩
  cases hb : msb V
  · -- the count and the result 1, and the jump over `fileBad`
    have hpc₃ : s₃.regs.rip = u.regs.rip + UInt64.ofNat 15 := by rw [hs₃, hb]; rfl
    obtain ⟨m1, hst, hR1, -, hb1, hK1⟩ := store_at hRM (a := frameSp sp0 + UInt64.ofNat 40)
      (by rw [a40]; omega) (by rw [a40]; omega) V
    rw [← hm₂] at hst
    have hg : ∃ s₄, go oracle (inWin sp0) fileOk s₃ = some s₄ ∧ s₄.regs.gpr .rax = 1 ∧
        (∀ r, r ∉ gshRegs → s₄.regs.gpr r = u.regs.gpr r) ∧ s₄.regs.gpr .rsp = frameSp sp0 - 8 ∧
        s₄.mem = m1 ∧ s₄.world = W := by
      rw [hs₃]
      simp only [fileOk]
      refine go_store (by simp [State.jump, hw₂, hW])
        (st hst (by simp [Mem.addr, State.jump, hr9₂, e0]) (by simp [State.jump, hax₂]))
        (by simpa [inWin, State.jump] using hq₂) ?_
      refine go_ex (by simp [State.jump, hw₂, hW]) rfl rfl (by simpa [inWin, State.jump, State.withRegs, Regs.set] using hq₂) ?_
      refine ⟨_, rfl, by simp [State.withRegs, Regs.set], fun r hr => ?_,
        by simp [State.withRegs, State.jump, Regs.set, hsp₂], rfl, by simp [State.withRegs, State.jump, hw₂]⟩
      have : r ≠ .rax := fun e => hr (by simp [e, gshRegs])
      simp [State.withRegs, Regs.set, State.jump, this, hr₂ r hr]
    obtain ⟨s₄, hg, hax₄, hr₄, hsp₄, hm₄, hw₄⟩ := hg
    obtain ⟨hRun₄, hpc₄⟩ := run_go (q := inWin sp0) (c + 3) hc.wx (hF.trans hRun₃.2)
      (by rw [hpc₃]; exact hcOk) hq₃ hg
    have hpc₄' : s₄.regs.rip = u.regs.rip + UInt64.ofNat 32 := by rw [hpc₄, hpc₃, ofNat_add3]; rfl
    have hRun₅ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (c + 5) hc.wx
      (hF.trans (hRun₃.trans hRun₄).2) (by rw [hw₄]; exact hW) (by rw [hpc₄']; exact hcJm)
      (s' := s₄.jump (u.regs.rip + UInt64.ofNat 58))
      (by
        simp only [exec, hpc₄']
        rw [show sext32 (UInt32.ofNat (len fileBad)) = UInt64.ofNat 21 by decide]
        simp only [ofNat_add3]; rfl) hRun₄.last (show inWin sp0 (s₄.jump _) = true from hRun₄.last)
    simpa using fin _ 6 V 1 m1 ((hRun₃.trans hRun₄).trans hRun₅) (by omega) rfl hax₄ hr₄ hsp₄ hm₄
      hw₄ hR1 hb1 hK1
  · -- the count 0 and the result 0
    have hpc₃ : s₃.regs.rip = u.regs.rip + UInt64.ofNat 37 := by rw [hs₃, hb]; rfl
    obtain ⟨m1, hst, hR1, -, hb1, hK1⟩ := store_at hRM (a := frameSp sp0 + UInt64.ofNat 40)
      (by rw [a40]; omega) (by rw [a40]; omega) 0
    rw [← hm₂] at hst
    have hg : ∃ s₄, go oracle (inWin sp0) fileBad s₃ = some s₄ ∧ s₄.regs.gpr .rax = 0 ∧
        (∀ r, r ∉ gshRegs → s₄.regs.gpr r = u.regs.gpr r) ∧ s₄.regs.gpr .rsp = frameSp sp0 - 8 ∧
        s₄.mem = m1 ∧ s₄.world = W := by
      rw [hs₃]
      simp only [fileBad]
      refine go_storeI (by simp [State.jump, hw₂, hW])
        (st hst (by simp [Mem.addr, State.jump, hr9₂, e0]) e0)
        (by simpa [inWin, State.jump] using hq₂) ?_
      refine go_ex (by simp [State.jump, hw₂, hW]) rfl rfl (by simpa [inWin, State.jump, State.withRegs, Regs.set] using hq₂) ?_
      refine ⟨_, rfl, by simp [State.withRegs, Regs.set], fun r hr => ?_,
        by simp [State.withRegs, State.jump, Regs.set, hsp₂], rfl, by simp [State.withRegs, State.jump, hw₂]⟩
      have : r ≠ .rax := fun e => hr (by simp [e, gshRegs])
      simp [State.withRegs, Regs.set, State.jump, this, hr₂ r hr]
    obtain ⟨s₄, hg, hax₄, hr₄, hsp₄, hm₄, hw₄⟩ := hg
    obtain ⟨hRun₄, hpc₄⟩ := run_go (q := inWin sp0) (c + 3) hc.wx (hF.trans hRun₃.2)
      (by rw [hpc₃]; exact hcBad) hq₃ hg
    have hpc₄' : s₄.regs.rip = u.regs.rip + UInt64.ofNat 58 := by rw [hpc₄, hpc₃, ofNat_add3]; rfl
    simpa using fin _ 5 0 0 m1 (hRun₃.trans hRun₄) (by omega) hpc₄' hax₄ hr₄ hsp₄ hm₄
      hw₄ hR1 hb1 hK1

/-! ## The system call that the model code makes -/

/-- A Linux system call depends on `rax`, the arguments `rdi`, `rsi` and `rdx`, the world and, for
`write`, the bytes of the buffer. Made from a state `u` whose memory agrees with that of `t`
outside `S`, where the buffer lies outside `S`, it has the result, the world and, up to `S`, the
memory of the call made from `t`. -/
theorem trap_agree {oracle : Oracle} {S : UInt64 → Prop} {t u : State} {v : UInt64} {mem' : Memory}
    {w' : World} (h : linux.trap oracle t = some ⟨t.regs.set .rax v, mem', w'⟩) (hw : u.world = t.world)
    (hx : ∀ r : Reg, r = .rax ∨ r = .rdi ∨ r = .rsi ∨ r = .rdx → u.regs.gpr r = t.regs.gpr r)
    (hm : Sel.Agree S t.mem u.mem)
    (hbuf : ∀ i, i < (t.regs.gpr .rdx).toNat → ¬ S (t.regs.gpr .rsi + UInt64.ofNat i)) :
    ∃ mem'', linux.trap oracle u = some ⟨u.regs.set .rax v, mem'', w'⟩ ∧ Sel.Agree S mem' mem'' := by
  have e0 := hx .rax (by simp); have e1 := hx .rdi (by simp); have e2 := hx .rsi (by simp)
  have e3 := hx .rdx (by simp)
  have hrd := hm.read (t.regs.gpr .rdx).toNat (t.regs.gpr .rsi) hbuf
  have hc : linux.sysCall u = linux.sysCall t := by
    show (if u.regs.gpr .rax = 60 then _ else _) = (if t.regs.gpr .rax = 60 then _ else _)
    simp only [e0, e1, e2, e3, hrd]
  have ho : linux.sysOut u = linux.sysOut t := by
    show (if u.regs.gpr .rax = 0 then _ else _) = (if t.regs.gpr .rax = 0 then _ else _)
    simp only [e0, e2]
  obtain ⟨v', mem'', hr, h', hA⟩ := Sel.trap_agree linux h hc ho hw hm
  have : (t.regs.set .rax v).gpr .rax = (linux.sysRet v' t.regs).gpr .rax :=
    congrArg (fun r : Regs => r.gpr .rax) hr
  simp only [linux, Regs.set, ite_true] at this
  refine ⟨mem'', ?_, hA⟩
  rw [h', this]; rfl

/-! ## The result and the return -/

/-- Block 3 up to its `jne`: the low 32 bits of the model function's result tested for zero, and
the count word loaded. -/
def block3Is : List Instr :=
  [.movRI .rcx 32, .shiftCL .shl .rax, .aluRI .cmp .rax 0, .load .rax (fr 40)]

/-- Block 3 at `a₀ + 233`, whose `jne` jumps to block 4 at `a₀ + 277`. -/
theorem Ctx.block3 {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀) :
    ∃ x, a₀ + UInt64.ofNat 233 + UInt64.ofNat (block3Is.flatMap encode).length + 6 + sext32 x =
        a₀ + UInt64.ofNat 277 ∧
      m.CodeAt (a₀ + UInt64.ofNat 233)
        ((block3Is ++ [Instr.jcc .ne x] ++ [Instr.movRI .rax (0 - 1)]).flatMap encode) := by
  obtain ⟨is, hr, hcd⟩ := hc.blockCode 3 (by omega)
  rw [labelOff_sys.2.2.2.1] at hr hcd
  have e : (sysFn {}).blocks[3]'(by simp [sysFn]) =
      ops block3Is ++ [.jcc .ne (.label 4)] ++ ops [.movRI .rax (0 - 1)] := rfl
  rw [e] at hr
  obtain ⟨T, x, hT, hx, rfl⟩ := res_opsJcc hr
  rw [label_sys (by decide) hT, labelOff_sys.2.2.2.2.1] at hx
  exact ⟨x, hx, hcd⟩

/-- `jne` after a comparison jumps exactly when the operands differ. -/
theorem ne_cmp (v w : UInt64) : Cond.eval (Alu.eval .cmp v w).2 .ne = !decide (v = w) := by
  have := e_cmp v w
  simp only [Cond.eval] at this ⊢
  rw [this]

/-- Block 3: the routine's result is the count word at `rsp + 40` when the low 32 bits of the
model function's result in `rax` are not zero, and `2^64 - 1` otherwise. The run reaches block 4
at `a₀ + 277` in 5 or 6 steps and changes only `rax`, `rcx` and the flags. -/
theorem run_block3 {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 cnt : UInt64}
    {lo N : Nat} {u : State} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 233)
    (hsp : u.regs.gpr .rsp = frameSp sp0) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N)
    (hv : Sel.bytesFrom u.mem (frameSp sp0 + UInt64.ofNat 40) 8 = natBytes 8 cnt.toNat) (c : Nat) :
    ∃ u' n, Run oracle (fun x => inWin sp0 x = true) u c n u' ∧ 0 < n ∧ n ≤ 6 ∧
      u'.regs.rip = a₀ + UInt64.ofNat 277 ∧
      u'.regs.gpr .rax = (if u.regs.gpr .rax <<< 32 = 0 then 0 - 1 else cnt) ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → u'.regs.gpr r = u.regs.gpr r) ∧ u'.mem = u.mem ∧
      u'.world = u.world := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have hT := hR.top
  have hf := frameSp_toNat (sp0 := sp0) (by omega)
  have a40 : (frameSp sp0 + UInt64.ofNat 40).toNat = (frameSp sp0).toNat + 40 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hq : inWin sp0 u = true := by
    simp only [inWin, hsp, decide_eq_true_eq]; simpa using win_sub (sp0 := sp0) (d := 0) (by omega) (by omega)
  have l40 := load_word hR (by rw [a40]; omega) (by rw [a40]; omega) hv
  have ld : ∀ {mm : Memory} {a a' v : UInt64}, load64 mm a = some v → a' = a → load64 mm a' = some v := by
    intros; subst_vars; assumption
  obtain ⟨x, hx, hcd⟩ := hc.block3
  rw [List.append_assoc] at hcd
  obtain ⟨hcS, hc₂₃⟩ := code_split hcd
  have hsh : (Shift.eval .shl (u.regs.gpr .rax) ((32 : UInt64) &&& 63)).1 = u.regs.gpr .rax <<< 32 := by
    simp [Shift.eval]; rw [show (32 : UInt64) &&& 63 = 32 by decide]
  have hg : ∃ s, go oracle (inWin sp0) block3Is u = some s ∧ s.regs.gpr .rax = cnt ∧
      s.regs.flags = (Alu.eval .cmp (Shift.eval .shl (u.regs.gpr .rax) ((32 : UInt64) &&& 63)).1
        (sext32 0)).2 ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → s.regs.gpr r = u.regs.gpr r) ∧ s.mem = u.mem ∧
      s.world = u.world := by
    simp only [block3Is]
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_shift hh (by simp [State.withRegs, Regs.set]; decide)
      (by simpa [inWin, State.withRegs, Regs.set] using hq) ?_
    refine go_ex hh rfl rfl (by simpa [inWin, State.withRegs, Regs.set, Alu.writes] using hq) ?_
    refine go_load hh (ld l40 (by
      simp [Mem.addr, fr, State.withRegs, Regs.set, Alu.writes, hsp]; decide))
      (by simpa [inWin, State.withRegs, Regs.set, Alu.writes] using hq) ?_
    exact ⟨_, rfl, by simp [Regs.set], rfl, fun r h1 h2 => by
      simp [State.withRegs, Regs.set, Alu.writes, h1, h2], rfl, rfl⟩
  obtain ⟨s, hg, hax, hfl, hrs, hms, hws⟩ := hg
  obtain ⟨hRun₁, hpc₁⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact hcS) hq hg
  have hs : s.world.halted = false := by rw [hws]; exact hh
  have hj := ne_cmp (u.regs.gpr .rax <<< 32) (sext32 0)
  rw [show sext32 0 = 0 by decide] at hj hfl
  rw [hsh] at hfl
  by_cases h0 : u.regs.gpr .rax <<< 32 = 0
  · have hg' : ∃ s', go oracle (inWin sp0) [Instr.jcc .ne x, .movRI .rax (0 - 1)] s = some s' ∧
        s'.regs = { s.regs.set .rax (0 - 1) with
          rip := s.regs.rip + UInt64.ofNat ([Instr.jcc .ne x, .movRI .rax (0 - 1)].flatMap encode).length } ∧
        s'.world = s.world ∧ s'.mem = s.mem := by
      refine go_jccNot hs (by rw [hfl, hj]; simpa using h0) hRun₁.last ?_
      refine go_ex hs rfl rfl (by simpa [inWin, State.jump, State.withRegs, Regs.set] using hRun₁.last) ?_
      refine ⟨_, rfl, ?_, rfl, rfl⟩
      simp only [State.jump, State.withRegs, Regs.set, UInt64.add_assoc, ← UInt64.ofNat_add]
      rfl
    obtain ⟨s', hg', hr', hw', hm'⟩ := hg'
    obtain ⟨hRun₂, -⟩ := run_go (q := inWin sp0) (c + 4) hc.wx (hF.trans hRun₁.2)
      (by rw [hpc₁, hp]; simpa using hc₂₃) hRun₁.last hg'
    refine ⟨s', 4 + 2, hRun₁.trans hRun₂, by omega, by omega, ?_, by simp [hr', Regs.set, h0],
      fun r h1 h2 => by simp [hr', Regs.set, h1, hrs r h1 h2], by rw [hm', hms], by rw [hw', hws]⟩
    rw [hr', hpc₁, hp]
    simp only [UInt64.add_assoc, ← UInt64.ofNat_add]
    rfl
  · have hJ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .jcc .ne x) (c + 4) hc.wx
      (hF.trans hRun₁.2) hs (by rw [hpc₁, hp]; simpa using (code_split hc₂₃).1)
      (s' := s.jump (a₀ + UInt64.ofNat 277))
      (by simp only [exec, hfl, hj, h0, hpc₁, hp, decide_false, Bool.not_false, ite_true]; rw [← hx]; rfl)
      hRun₁.last hRun₁.last
    exact ⟨_, 4 + 1, hRun₁.trans hJ, by omega, by omega, rfl, by simp [State.jump, hax, h0],
      fun r h1 h2 => by simpa [State.jump] using hrs r h1 h2, hms, hws⟩


/-- Block 4: the restores of the saved registers and the return. -/
def block4Is : List Instr :=
  [.lea .rsp (.base .rbp (0 - 32)), .pop .r10, .pop .r9, .pop .r8, .pop .rbx, .pop .rbp]

/-- Block 4 is at `a₀ + 277`. -/
theorem Ctx.block4 {symTab : String → Option UInt64} {m : Memory} {a₀ : UInt64} (hc : Ctx symTab m a₀) :
    m.CodeAt (a₀ + UInt64.ofNat 277) ((block4Is ++ [Instr.ret]).flatMap encode) := by
  obtain ⟨is, hr, hcd⟩ := hc.blockCode 4 (by omega)
  rw [labelOff_sys.2.2.2.2.1] at hr hcd
  have e : (sysFn {}).blocks[4]'(by simp [sysFn]) = ops (block4Is ++ [Instr.ret]) := rfl
  rw [e] at hr
  cases resolveAt_ops_inv hr
  exact hcd

/-- A `pop` in a stretch whose end satisfies `P`. -/
theorem go_pop {oracle : Oracle} {q : State → Bool} {P : State → Prop} {d : Reg} {is : List Instr}
    {s : State} {v : UInt64} (hh : s.world.halted = false)
    (hl : load64 s.mem (s.regs.gpr .rsp) = some v)
    (hq : q (s.withRegs { (s.regs.set .rsp (s.regs.gpr .rsp + 8)).set d v with
      rip := s.regs.rip + UInt64.ofNat (encode (.pop d)).length }) = true)
    (h : ∃ u, go oracle q is (s.withRegs { (s.regs.set .rsp (s.regs.gpr .rsp + 8)).set d v with
      rip := s.regs.rip + UInt64.ofNat (encode (.pop d)).length }) = some u ∧ P u) :
    ∃ u, go oracle q (.pop d :: is) s = some u ∧ P u :=
  go_ex hh (by simp only [exec, hl, Option.bind_some]) rfl hq h

/-- The window holds a state whose `rsp` is at most `sysStack` bytes below `sp0`. -/
theorem inWin_of {sp0 : UInt64} {s : State} {d : Nat} (hs : s.regs.gpr .rsp = sp0 - UInt64.ofNat d)
    (hd : d ≤ sysStack) : inWin sp0 s = true := by
  simp only [inWin, hs, sub_sub_self, decide_eq_true_eq, UInt64.toNat_ofNat']
  simp [sysStack] at hd ⊢; omega

/-- Block 4, entered with `rbp` 16 below the caller's `rsp` `sp0`: the five saved registers are
restored and the routine returns to the address `R` at `sp0 - 8`, with `rsp` back at `sp0`, in 7
steps that change no memory. -/
theorem run_block4 {oracle : Oracle} {symTab : String → Option UInt64} {m : Memory} {a₀ sp0 R : UInt64}
    {lo N : Nat} {u : State} {r0 : Regs} (hc : Ctx symTab m a₀) (hF : Memory.Frame m u.mem)
    (hh : u.world.halted = false) (hp : u.regs.rip = a₀ + UInt64.ofNat 277)
    (hbp : u.regs.gpr .rbp = sp0 - 16) (hq : inWin sp0 u = true) (hS : Saved u.mem sp0 r0)
    (hret : Sel.bytesFrom u.mem (sp0 - 8) 8 = natBytes 8 R.toNat) (hR : Sel.Region u.mem lo N)
    (hlo : lo + sysStack ≤ sp0.toNat) (htop : sp0.toNat ≤ lo + 8 * N) (c : Nat) :
    ∃ u', Run oracle (fun x => inWin sp0 x = true) u c 7 u' ∧ u'.regs.rip = R ∧
      u'.regs.gpr .rsp = sp0 ∧ (∀ r ∈ savedRegs, u'.regs.gpr r = r0.gpr r) ∧
      (∀ r, r ∉ savedRegs → r ≠ .rsp → u'.regs.gpr r = u.regs.gpr r) ∧ u'.mem = u.mem ∧
      u'.world = u.world := by
  have hlo' : lo + 159 ≤ sp0.toNat := hlo
  have ldk : ∀ d : Nat, 8 ≤ d → d ≤ 48 → ∀ v : UInt64,
      Sel.bytesFrom u.mem (sp0 - UInt64.ofNat d) 8 = natBytes 8 v.toNat →
      load64 u.mem (sp0 - UInt64.ofNat d) = some v := fun d h1 h2 v hb => by
    have e : (sp0 - UInt64.ofNat d).toNat = sp0.toNat - d := by
      rw [toNat_sub' (by simp; omega)]; simp; omega
    exact load_word hR (by rw [e]; omega) (by rw [e]; omega) hb
  have ld : ∀ {mm : Memory} {a a' v : UInt64}, load64 mm a = some v → a' = a → load64 mm a' = some v := by
    intros; subst_vars; assumption
  have l48 := ldk 48 (by omega) (by omega) _ (hS 4 (by omega))
  have l40 := ldk 40 (by omega) (by omega) _ (hS 3 (by omega))
  have l32 := ldk 32 (by omega) (by omega) _ (hS 2 (by omega))
  have l24 := ldk 24 (by omega) (by omega) _ (hS 1 (by omega))
  have l16 := ldk 16 (by omega) (by omega) _ (hS 0 (by omega))
  have l8 := ldk 8 (by omega) (by omega) _ hret
  have e32 : sext32 (-32) = 0 - 32 := by decide
  have hg : ∃ u₁, go oracle (inWin sp0) block4Is u = some u₁ ∧ u₁.regs.gpr .rsp = sp0 - UInt64.ofNat 8 ∧
      (∀ r ∈ savedRegs, u₁.regs.gpr r = r0.gpr r) ∧
      (∀ r, r ∉ savedRegs → r ≠ .rsp → u₁.regs.gpr r = u.regs.gpr r) ∧ u₁.mem = u.mem ∧
      u₁.world = u.world := by
    simp only [block4Is]
    refine go_ex hh rfl rfl (inWin_of (d := 48) (by
      simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind) (by decide)) ?_
    refine go_pop hh (ld l48 (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind))
      (inWin_of (d := 40) (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind) (by decide)) ?_
    refine go_pop hh (ld l40 (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind))
      (inWin_of (d := 32) (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind) (by decide)) ?_
    refine go_pop hh (ld l32 (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind))
      (inWin_of (d := 24) (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind) (by decide)) ?_
    refine go_pop hh (ld l24 (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind))
      (inWin_of (d := 16) (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind) (by decide)) ?_
    refine go_pop hh (ld l16 (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind))
      (inWin_of (d := 8) (by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind) (by decide)) ?_
    refine ⟨_, rfl, by simp [State.withRegs, Regs.set, Mem.addr, hbp, e32]; grind, fun r hr => ?_,
      fun r h1 h2 => ?_, rfl, rfl⟩
    · simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [State.withRegs, Regs.set, savedRegs]
    · simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
      simp [State.withRegs, Regs.set, h1, h2]
  obtain ⟨u₁, hg, hsp₁, hs₁, hk₁, hm₁, hw₁⟩ := hg
  have hcd := hc.block4
  obtain ⟨hRun, hpc⟩ := run_go (q := inWin sp0) c hc.wx hF (by rw [hp]; exact (code_split hcd).1) hq hg
  have hR₂ := run_one' (oracle := oracle) (Q := fun x => inWin sp0 x = true) (i := .ret) (c + 6) hc.wx
    (hF.trans hRun.2) (by rw [hw₁]; exact hh) (by rw [hpc, hp]; simpa using (code_split hcd).2)
    (s' := u₁.withRegs { u₁.regs.set .rsp (u₁.regs.gpr .rsp + 8) with rip := R })
    (by simp [exec, hsp₁, hm₁]; exact ⟨R, l8, rfl⟩) hRun.last
    (inWin_of (d := 0) (by simp [State.withRegs, Regs.set, hsp₁]) (by decide))
  refine ⟨_, hRun.trans hR₂, rfl, by simp [State.withRegs, Regs.set, hsp₁], fun r hr => ?_,
    fun r h1 h2 => ?_, hm₁, hw₁⟩
  · have : r ≠ .rsp := by
      simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    simp [State.withRegs, Regs.set, this, hs₁ r hr]
  · simp [State.withRegs, Regs.set, h2, hk₁ r h1 h2]

end Millipede.X64.Win
