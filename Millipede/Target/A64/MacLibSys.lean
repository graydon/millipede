module

public import Millipede.Target.A64.MacLibRun
public import Millipede.RegAlloc.A64RegProof

@[expose] public section

/-!
# The pieces of the macOS system-call routine

The routine's code is resolved into its instructions block by block, and the stretches of its
entry run as `go` executes them: the stores into `mp_mac_save`, the address of the GOT and the
choice of the GOT slot. The module also proves which bytes the model's system calls write and
where the model functions' code lies, so that a run of `bl mp_mac_sys` can be composed from these
stretches.
-/

namespace Millipede.A64.MacLib

open Sel (wa word Region)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa W

/-! ## Resolved code -/

theorem encodeAll_inv : ∀ {is : List Instr} {code : List UInt8}, Asm.encodeAll isa is = some code →
    (∀ i ∈ is, i.valid = true) ∧ code = is.flatMap bytes
  | [], _, h => by cases h; simp
  | _ :: _, _, h => by
    obtain ⟨e, es, he, hes, rfl⟩ := Asm.encodeAll_cons_inv h
    obtain ⟨hv, rfl⟩ := isa_encode he
    obtain ⟨hv', rfl⟩ := encodeAll_inv hes
    exact ⟨fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ hv) (hv' i), rfl⟩

/-- Code that resolves and is in memory: its instructions are valid and their bytes are at `a`. -/
theorem code_of_seq {m : Memory} {ρ : Asm.Ref → Option UInt64} {a : UInt64} {sis : List SI}
    (h : Sel.SeqAt (A := arch) m ρ a sis) :
    ∃ is, Asm.resolveAt arch ρ a sis = some is ∧ (∀ i ∈ is, i.valid = true) ∧
      m.CodeAt a (is.flatMap bytes) := by
  obtain ⟨is, code, hr, he, hc⟩ := h
  obtain ⟨hv, rfl⟩ := encodeAll_inv he
  exact ⟨is, hr, hv, hc⟩

theorem resolveAt_ops {ρ : Asm.Ref → Option UInt64} : ∀ (xs : List Instr) (rest : List SI)
    (a : UInt64) (is : List Instr), Asm.resolveAt arch ρ a (ops xs ++ rest) = some is →
    ∃ is', is = xs ++ is' ∧ Asm.resolveAt arch ρ (a + UInt64.ofNat (4 * xs.length)) rest = some is'
  | [], rest, a, is, h => ⟨is, rfl, by simpa [ops] using h⟩
  | x :: xs, rest, a, is, h => by
    obtain ⟨i', is₁, h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv h
    cases h₁
    obtain ⟨is', rfl, h'⟩ := resolveAt_ops xs rest _ is₁ h₂
    refine ⟨is', rfl, ?_⟩
    rw [show a + UInt64.ofNat (4 * (x :: xs).length) = a + UInt64.ofNat 4 + UInt64.ofNat (4 * xs.length) by
      rw [UInt64.add_assoc, ← UInt64.ofNat_add]; congr 2; simp; omega]
    exact h'

/-- A resolved `adr` of `r` computes `r`'s address. -/
theorem resolve_adr {d : Reg} {i' : Instr} {ρ : Asm.Ref → Option UInt64} {a : UInt64}
    {r : Asm.Ref} (h : Asm.WSI.resolve W ρ a (.fix .adr21 (.adr false d 0) r) = some i') :
    ∃ t imm, ρ r = some t ∧ i' = .adr false d imm ∧ a + sext imm = t := by
  obtain ⟨t, v, ht, hv, -, hd⟩ := resolve_fix h
  rw [insert_adr, ofWord_encode rfl] at hd
  cases hd
  exact ⟨t, _, ht, rfl, field21_reach hv rfl⟩

/-- Address arithmetic of constant offsets. -/
theorem add_add (a : UInt64) (x y : Nat) :
    a + UInt64.ofNat x + UInt64.ofNat y = a + UInt64.ofNat (x + y) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

/-- The entry of the routine at `a` resolves to the address of `mp_mac_save` in `x9`, the stores,
the address of the GOT in `x16`, the test of `exit`, the choice of the slot and the call. -/
theorem res_entry {ρ : Asm.Ref → Option UInt64} {a : UInt64} {is : List Instr}
    (h : Asm.resolveAt arch ρ a (sysFn {}).entry = some is) :
    ∃ b e imm₁ lo₁ imm₂ lo₂ c₃ c₄ T₂ T₀, ρ (.sym saveSym) = some b ∧ SymReach a imm₁ lo₁ b ∧
      ρ (.sym endSym) = some e ∧ SymReach (a + UInt64.ofNat 52) imm₂ lo₂ e ∧
      ρ (.label 2) = some T₂ ∧ a + UInt64.ofNat 80 + (sext c₃ <<< 2) = T₂ ∧
      ρ (.label 0) = some T₀ ∧ a + UInt64.ofNat 104 + sext c₄ = T₀ ∧
      is = [.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
        gotTail ++ [.addImm true true true 31 8 93 false, .bcond .eq c₃] ++ pickIs {} ++
        [.adr false 30 c₄, .ret 16] := by
  simp only [sysFn, gotBase, callX16, List.append_assoc] at h
  obtain ⟨b, imm₁, lo₁, is₁, hb, hR₁, rfl, h₁⟩ := resolve_symAddr h
  obtain ⟨is₂, rfl, h₂⟩ := resolveAt_ops (saveIs {}) _ _ _ h₁
  obtain ⟨e, imm₂, lo₂, is₃, he, hR₂, rfl, h₃⟩ := resolve_symAddr h₂
  obtain ⟨is₄, rfl, h₄⟩ := resolveAt_ops gotTail _ _ _ h₃
  obtain ⟨is₅, rfl, h₅⟩ := resolveAt_ops [.addImm true true true 31 8 93 false] _ _ _ h₄
  obtain ⟨i₆, is₆, h₆, h₆', rfl⟩ := Asm.resolveAt_cons_inv h₅
  obtain ⟨T₂, c₃, hT₂, rfl, hc₃⟩ := resolve_bcond h₆
  obtain ⟨is₇, rfl, h₇⟩ := resolveAt_ops (pickIs {}) _ _ _ h₆'
  obtain ⟨i₈, is₈, h₈, h₈', rfl⟩ := Asm.resolveAt_cons_inv h₇
  obtain ⟨T₀, c₄, hT₀, rfl, hc₄⟩ := resolve_adr h₈
  obtain ⟨i₉, is₉, h₉, h₉', rfl⟩ := Asm.resolveAt_cons_inv h₈'
  cases h₉; cases h₉'
  have l₁ : (saveIs {}).length = 11 := rfl
  have l₂ : gotTail.length = 4 := rfl
  have l₃ : (pickIs {}).length = 5 := rfl
  have l₄ : ∀ x : SI, arch.size x = 4 := fun _ => rfl
  rw [l₁, add_add] at hR₂
  rw [l₁, l₂, List.length_singleton] at hc₃; simp only [add_add] at hc₃
  rw [l₁, l₂, l₃, l₄, List.length_singleton] at hc₄; simp only [add_add] at hc₄
  refine ⟨b, e, imm₁, lo₁, imm₂, lo₂, c₃, c₄, T₂, T₀, hb, hR₁, he, hR₂, hT₂, hc₃, hT₀, hc₄, ?_⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl

/-- Block 0 of the routine at `q`, where `write` or `read` returns, resolves to the store of the
result, the address of the GOT in `x16`, the load of slot 3 and the call of `__error`. -/
theorem res_block0 {ρ : Asm.Ref → Option UInt64} {q : UInt64} {is : List Instr}
    (h : Asm.resolveAt arch ρ q ((sysFn {}).blocks[0]'(by decide)) = some is) :
    ∃ b e imm₁ lo₁ imm₂ lo₂ c T, ρ (.sym saveSym) = some b ∧ SymReach q imm₁ lo₁ b ∧
      ρ (.sym endSym) = some e ∧ SymReach (q + UInt64.ofNat 12) imm₂ lo₂ e ∧
      ρ (.label 1) = some T ∧ q + UInt64.ofNat 40 + sext c = T ∧
      is = [.adr true 9 imm₁, lo12I 9 lo₁, .str .x 0 (saveAt 11), .adr true 16 imm₂, lo12I 16 lo₂] ++
        gotTail ++ [slot {} 3, .adr false 30 c, .ret 16] := by
  simp only [sysFn, gotBase, callX16, List.append_assoc] at h
  obtain ⟨b, imm₁, lo₁, is₁, hb, hR₁, rfl, h₁⟩ := resolve_symAddr h
  obtain ⟨is₂, rfl, h₂⟩ := resolveAt_ops [.str .x 0 (saveAt 11)] _ _ _ h₁
  obtain ⟨e, imm₂, lo₂, is₃, he, hR₂, rfl, h₃⟩ := resolve_symAddr h₂
  obtain ⟨is₄, rfl, h₄⟩ := resolveAt_ops gotTail _ _ _ h₃
  obtain ⟨is₅, rfl, h₅⟩ := resolveAt_ops [slot {} 3] _ _ _ h₄
  obtain ⟨i₈, is₈, h₈, h₈', rfl⟩ := Asm.resolveAt_cons_inv h₅
  obtain ⟨T, c, hT, rfl, hc⟩ := resolve_adr h₈
  obtain ⟨i₉, is₉, h₉, h₉', rfl⟩ := Asm.resolveAt_cons_inv h₈'
  cases h₉; cases h₉'
  have l₂ : gotTail.length = 4 := rfl
  rw [List.length_singleton, add_add] at hR₂
  rw [l₂, List.length_singleton] at hc; simp only [add_add] at hc
  exact ⟨b, e, imm₁, lo₁, imm₂, lo₂, c, T, hb, hR₁, he, hR₂, hT, hc, rfl⟩

/-- Block 1 of the routine at `q`, where `__error` returns, resolves to the load of `errno`, the
address of `mp_mac_save` in `x9` and the restores. -/
theorem res_block1 {ρ : Asm.Ref → Option UInt64} {q : UInt64} {is : List Instr}
    (h : Asm.resolveAt arch ρ q ((sysFn {}).blocks[1]'(by decide)) = some is) :
    ∃ b imm lo, ρ (.sym saveSym) = some b ∧ SymReach (q + UInt64.ofNat 8) imm lo b ∧
      is = errnoIs {} ++ [.adr true 9 imm, lo12I 9 lo] ++ restoreIs {} := by
  simp only [sysFn, List.append_assoc] at h
  obtain ⟨is₁, rfl, h₁⟩ := resolveAt_ops (errnoIs {}) _ _ _ h
  obtain ⟨b, imm, lo, is₂, hb, hR, rfl, h₂⟩ := resolve_symAddr h₁
  obtain ⟨is₃, rfl, h₃⟩ := resolveAt_ops (restoreIs {}) [] _ _ (by simpa using h₂)
  cases h₃
  rw [show (errnoIs {}).length = 2 from rfl] at hR
  exact ⟨b, imm, lo, hb, hR, by simp; exact List.append_nil _⟩

/-- Block 2 of the routine at `q` resolves to the load of slot 2 and the call of `_exit`. -/
theorem res_block2 {ρ : Asm.Ref → Option UInt64} {q : UInt64} {is : List Instr}
    (h : Asm.resolveAt arch ρ q ((sysFn {}).blocks[2]'(by decide)) = some is) :
    ∃ c T, ρ (.label 3) = some T ∧ q + UInt64.ofNat 4 + sext c = T ∧
      is = [slot {} 2, .adr false 30 c, .ret 16] := by
  simp only [sysFn, callX16] at h
  obtain ⟨is₅, rfl, h₅⟩ := resolveAt_ops [slot {} 2] _ _ _ h
  obtain ⟨i₈, is₈, h₈, h₈', rfl⟩ := Asm.resolveAt_cons_inv h₅
  obtain ⟨T, c, hT, rfl, hc⟩ := resolve_adr h₈
  obtain ⟨i₉, is₉, h₉, h₉', rfl⟩ := Asm.resolveAt_cons_inv h₈'
  cases h₉; cases h₉'
  exact ⟨c, T, hT, by simpa using hc, rfl⟩

/-! ## `mp_mac_save` -/

/-- The word `k` of the save region at `b`. -/
def sv (m : Memory) (b : UInt64) (k : Nat) : UInt64 :=
  decodeLE (Sel.bytesFrom m (b + UInt64.ofNat (8 * k)) 8)

theorem ea_save (r : Regs) {k : Nat} (hk : k < 12) :
    (saveAt k).ea r .x = r.x 9 + UInt64.ofNat (8 * k) := by
  simp only [saveAt, Addr.ea, Size.bytes]
  congr 1
  apply UInt64.toNat_inj.mp
  simp [BitVec.toNat_ofNat, Nat.toUInt64_eq]; omega

/-- Bytes of the save region at different offsets are at different addresses. -/
theorem save_ne {b : UInt64} (hb : b.toNat + saveSize < 2 ^ 64) {j j' : Nat} (hj : j < saveSize)
    (hj' : j' < saveSize) (h : j ≠ j') : b + UInt64.ofNat j ≠ b + UInt64.ofNat j' := by
  intro e
  have := congrArg UInt64.toNat e
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at this
  simp only [saveSize] at hb hj hj'
  omega

/-- The bytes of `errno` are not in a save region above 4 GiB. -/
theorem errno_ne {b : UInt64} (hb : 2 ^ 32 ≤ b.toNat) (hb' : b.toNat + saveSize < 2 ^ 64) {i j : Nat}
    (hi : i < 4) (hj : j < saveSize) : errnoAddr + UInt64.ofNat i ≠ b + UInt64.ofNat j := by
  intro e
  have := congrArg UInt64.toNat e
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show errnoAddr.toNat = 0xffffc000 from rfl] at this
  simp only [saveSize] at hb' hj
  omega

theorem saveAt_frame {m m' : Memory} {b : UInt64} (h : SaveAt m b) (hF : Memory.Frame m m') :
    SaveAt m' b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i hi => ?_⟩
  simp only [Memory.writable, Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]
  exact h3 i hi

theorem add_8k (b : UInt64) (k i : Nat) :
    b + UInt64.ofNat (8 * k) + UInt64.ofNat i = b + UInt64.ofNat (8 * k + i) := add_add b _ _

/-- Word `k` of the save region reads as `sv`. -/
theorem readWord_save {m : Memory} {b : UInt64} (hS : SaveAt m b) {k : Nat} (hk : k < 12) :
    m.readWord (b + UInt64.ofNat (8 * k)) 8 = some (sv m b k) := by
  rw [Memory.readWord, Sel.read_eq m 8 (b + UInt64.ofNat (8 * k)) fun i hi => by
    rw [add_8k]; exact (hS.2.2 _ (by simp only [saveSize]; omega)).1]
  rfl

/-- `sv` depends only on the bytes of its word. -/
theorem sv_congr {m m' : Memory} {b : UInt64} {k : Nat}
    (h : ∀ i < 8, m'.bytes (b + UInt64.ofNat (8 * k + i)) = m.bytes (b + UInt64.ofNat (8 * k + i))) :
    sv m' b k = sv m b k := by
  unfold sv; rw [Sel.bytesFrom_congr m m' 8 _ fun i hi => by rw [add_8k]; exact h i hi]

/-- A store of word `k` sets word `k` and keeps every other byte. -/
theorem write_save {m m' : Memory} {b : UInt64} (_hS : SaveAt m b) {k : Nat} (_hk : k < 12) {v : UInt64}
    (h : m.writeWord (b + UInt64.ofNat (8 * k)) 8 v = some m') :
    sv m' b k = v ∧ (∀ y, (∀ i < 8, y ≠ b + UInt64.ofNat (8 * k + i)) → m'.bytes y = m.bytes y) := by
  refine ⟨?_, fun y hy => Sel.write_bytes_out _ _ _ _ _ h fun i hi => ?_⟩
  · unfold sv
    have := Sel.write_bytes_in _ _ _ _ (by simp [natBytes_length]) h
    rw [natBytes_length] at this
    rw [this, decodeLE_natBytes8]
  · rw [natBytes_length] at hi; rw [add_8k]; exact (hy i hi).symm

/-- Stores of registers into distinct words of the save region, whose address is in `x9`. -/
theorem go_saves {ω : Oracle} {b : UInt64} : ∀ (ps : List (Reg × Nat)) (s : State),
    s.world.halted = false → s.regs.pc % 4 = 0 → s.regs.x 9 = b → SaveAt s.mem b →
    (∀ p ∈ ps, p.2 < 12) → (ps.map Prod.snd).Nodup →
    ∃ s', go ω (ps.map fun p => .str .x p.1 (saveAt p.2)) s = some s' ∧
      s'.regs = { s.regs with pc := s.regs.pc + UInt64.ofNat (4 * ps.length) } ∧
      s'.world = s.world ∧ Memory.Frame s.mem s'.mem ∧
      (∀ y, (∀ i < saveSize, y ≠ b + UInt64.ofNat i) → s'.mem.bytes y = s.mem.bytes y) ∧
      (∀ k < 12, k ∉ ps.map Prod.snd → sv s'.mem b k = sv s.mem b k) ∧
      ∀ p ∈ ps, sv s'.mem b p.2 = s.regs.getZ p.1
  | [], s, _, _, _, _, _, _ => ⟨s, rfl, by simp, rfl, Memory.Frame.refl _, fun _ _ => rfl,
      fun _ _ _ => rfl, by simp⟩
  | (r, k) :: ps, s, hh, hp, h9, hS, hk, hnd => by
    have hk0 : k < 12 := hk _ List.mem_cons_self
    obtain ⟨m₁, hm₁⟩ := Sel.write_some (natBytes 8 (s.regs.getZ r).toNat) s.mem
      (b + UInt64.ofNat (8 * k)) fun i hi => by
        rw [natBytes_length] at hi; rw [add_8k]; exact (hS.2.2 _ (by simp only [saveSize]; omega)).2
    have hw : s.mem.writeWord (b + UInt64.ofNat (8 * k)) 8 (s.regs.getZ r) = some m₁ := hm₁
    have hF₁ := Memory.writeWord_frame hw
    obtain ⟨hsv, hout⟩ := write_save hS hk0 hw
    let s₁ : State := { s.goto s.regs (s.regs.pc + 4) with mem := m₁ }
    have hx : exec (macos.trap ω) (.str .x r (saveAt k)) 4 s = some s₁ := by
      rw [exec_strA (by simp [saveAt, Addr.base]) hp, ea_save _ hk0, h9]
      show Option.map _ (s.mem.writeWord _ 8 (s.regs.getZ r)) = _
      rw [hw]; rfl
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
    rw [go_cons hh hx (by simp [s₁, State.goto]) (by simp [s₁, State.goto])]
    obtain ⟨s', hg, hr, hw', hF, hb, hsv', hps⟩ := go_saves ps s₁ hh
      (by simpa [s₁, State.goto] using aligned_add4 hp) (by simpa [s₁, State.goto] using h9)
      (saveAt_frame hS hF₁) (fun p hp => hk p (List.mem_cons_of_mem _ hp)) hnd.2
    have hkk : ∀ k' < 12, k' ≠ k → sv m₁ b k' = sv s.mem b k' := fun k' hk' hne =>
      sv_congr fun i hi => hout _ fun i' hi' => save_ne hS.2.1 (by simp only [saveSize]; omega)
        (by simp only [saveSize]; omega) (by omega)
    refine ⟨s', hg, ?_, hw', hF₁.trans hF, fun y hy => ?_, fun k' hk' hn => ?_, ?_⟩
    · rw [hr]; simp only [s₁, State.goto, List.length_cons]
      rw [UInt64.add_assoc, show (4 : UInt64) = UInt64.ofNat 4 from rfl, ← UInt64.ofNat_add]
      congr 3; omega
    · rw [hb y hy]; exact hout y fun i hi => hy _ (by simp only [saveSize]; omega)
    · simp only [List.mem_cons, not_or] at hn
      rw [hsv' k' hk' fun h => hn.2 (by simpa using h), hkk k' hk' hn.1]
    · intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · rw [hsv' _ hk0 fun h => hnd.1 (by simpa using h), hsv]
      · rw [hps p hp']; simp [s₁, State.goto]

/-- Loads of distinct registers other than `x9` from words of the save region, whose address is
in `x9`. -/
theorem go_loads {ω : Oracle} {b : UInt64} : ∀ (ps : List (Reg × Nat)) (s : State),
    s.world.halted = false → s.regs.pc % 4 = 0 → s.regs.x 9 = b → SaveAt s.mem b →
    (∀ p ∈ ps, p.2 < 12 ∧ p.1 ≠ 9 ∧ p.1 ≠ 31) → (ps.map Prod.fst).Nodup →
    ∃ s', go ω (ps.map fun p => .ldr .x p.1 (saveAt p.2)) s = some s' ∧
      s'.mem = s.mem ∧ s'.world = s.world ∧ s'.regs.pc = s.regs.pc + UInt64.ofNat (4 * ps.length) ∧
      (∀ p ∈ ps, s'.regs.x p.1 = sv s.mem b p.2) ∧
      ∀ x, x ∉ ps.map Prod.fst → s'.regs.x x = s.regs.x x
  | [], s, _, _, _, _, _, _ => ⟨s, rfl, rfl, rfl, by simp, by simp, fun _ _ => rfl⟩
  | (r, k) :: ps, s, hh, hp, h9, hS, hk, hnd => by
    obtain ⟨hk0, hr9, hr31⟩ : k < 12 ∧ r ≠ 9 ∧ r ≠ 31 := hk _ List.mem_cons_self
    have hr31' : ¬ r = 31#5 := hr31
    have hr31'' : ¬ 31#5 = r := fun h => hr31 h.symm
    have hr9' : ¬ 9#5 = r := fun h => hr9 h.symm
    let s₁ : State := s.goto (s.regs.set r (sv s.mem b k)) (s.regs.pc + 4)
    have hx : exec (macos.trap ω) (.ldr .x r (saveAt k)) 4 s = some s₁ := by
      rw [exec_ldrA (by simp [saveAt, Addr.base]) hp, ea_save _ hk0, h9]
      show Option.bind (s.mem.readWord _ 8) _ = _
      rw [readWord_save hS hk0]; simp [s₁, Regs.setZ, hr31']
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
    rw [go_cons hh hx (by simp [s₁, State.goto]) (by simp [s₁, State.goto, hr31''])]
    obtain ⟨s', hg, hm, hw, hpc, hps, hx'⟩ := go_loads ps s₁ hh
      (by simpa [s₁, State.goto] using aligned_add4 hp) (by simp [s₁, State.goto, hr9']; exact h9)
      hS (fun p hp => hk p (List.mem_cons_of_mem _ hp)) hnd.2
    refine ⟨s', hg, hm, hw, ?_, fun p hp' => ?_, fun x hx'' => ?_⟩
    · rw [hpc]; simp only [s₁, State.goto, List.length_cons]
      rw [UInt64.add_assoc, show (4 : UInt64) = UInt64.ofNat 4 from rfl, ← UInt64.ofNat_add]
      congr 2; omega
    · rcases List.mem_cons.mp hp' with rfl | hp'
      · rw [hx' _ fun h => hnd.1 (by simpa using h)]; simp [s₁, State.goto]
      · exact hps p hp'
    · simp only [List.mem_cons, not_or] at hx''
      rw [hx' x fun h => hx''.2 (by simpa using h)]
      simp [s₁, State.goto, hx''.1]

/-- `adrp` and `add :lo12:` leave the symbol's address in `d`. -/
theorem go_symAddr {ω : Oracle} {s : State} {d : Reg} (hd : d ≠ 31) {imm : BitVec 21} {lo : BitVec 12}
    {D : UInt64} (hh : s.world.halted = false) (hp : s.regs.pc % 4 = 0)
    (hR : SymReach s.regs.pc imm lo D) (rest : List Instr) :
    go ω (.adr true d imm :: lo12I d lo :: rest) s =
      go ω rest (s.goto (s.regs.set d D) (s.regs.pc + 8)) := by
  have hd' : ¬ d = 31#5 := hd
  have hd'' : ¬ 31#5 = d := fun h => hd h.symm
  unfold SymReach at hR; subst hR
  simp [go, hh, hp, aligned_add4, lo12I, addSub_add, exec, hd', hd'', Regs.setZ, Nat.toUInt64_eq,
    UInt64.add_assoc, State.goto, Regs.set]
  congr 3
  funext k; split <;> rfl

/-! ## The GOT -/

/-- `lsr #14` then `lsl #14`, as two `ubfm`s, clears the low 14 bits. -/
theorem clear14 (y : UInt64) :
    bin true (fun w x _ => bfmVal false w x 50 49) (bin true (fun w x _ => bfmVal false w x 14 63) y 0) 0 =
      y >>> 14 <<< 14 := by
  apply UInt64.toNat_inj.mp
  have := y.toNat_lt
  simp [bin, bfmVal, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- `gotTail` rounds the address in `x16` up to the GOT. -/
theorem go_gotTail {ω : Oracle} {s : State} (hh : s.world.halted = false) (hp : s.regs.pc % 4 = 0) :
    go ω gotTail s = some (s.goto (s.regs.set 16 (gotAt (s.regs.x 16))) (s.regs.pc + 16)) := by
  simp [gotTail, go, exec, hh, hp, pc_add, State.goto, Regs.setZ, UInt64.add_assoc, addSub_add,
    clear14, gotAt, endSize]
  rw [show (4 : UInt64) <<< 12 + 15 = 16399 from rfl]; funext k; simp only [Regs.set]; split <;> rfl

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
theorem gotBytes_slot : ∀ n < 4, ∀ i < 8,
    gotBytes.getD (8 * n + i) 0 = (natBytes 8 (libAddr n).toNat).getD i 0 := by decide

/-- Slot `n` of the GOT holds the address of model function `n`. -/
theorem readWord_got {m : Memory} {G : UInt64} (hG : Fixed m G gotBytes) {n : Nat} (hn : n < 4) :
    m.readWord (G + UInt64.ofNat (8 * n)) 8 = some (libAddr n) := by
  have hl : gotBytes.length = 32 := rfl
  rw [Memory.readWord, Sel.read_eq m 8 _ fun i hi => by
    rw [add_add]; exact (hG _ (by omega)).1]
  have e := bytesFrom_eq m (natBytes 8 (libAddr n).toNat) (G + UInt64.ofNat (8 * n)) fun i hi => by
    rw [natBytes_length] at hi
    rw [add_add, (hG _ (by omega)).2.2, gotBytes_slot n hn i hi]
  rw [natBytes_length] at e
  rw [e]; simp [decodeLE_natBytes8]

/-! ## The system calls of the model code -/

/-- A store of the output bytes into one buffer of capacity `c` at `a` keeps every byte outside
the first `c` bytes from `a`. -/
theorem writeAll_one_out {m m' : Memory} {a y : UInt64} {c : Nat} {bss : List (List UInt8)}
    (h : m.writeAll [a] (fitOut [c] bss) = some m') (hy : ∀ i < c, a + UInt64.ofNat i ≠ y) :
    m'.bytes y = m.bytes y := by
  have hle := fitOut_one_le c bss
  cases e : fitOut [c] bss with
  | nil => rw [e] at h; cases h; rfl
  | cons bs rest =>
    rw [e] at h hle
    simp only [Memory.writeAll] at h
    obtain ⟨m₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    cases h₂
    exact Sel.write_bytes_out _ _ _ _ _ h₁ fun i hi => hy i (by simp at hle; omega)

/-- A system call of the model writes only into its buffer, the bytes from argument 1 on that
argument 2 counts. -/
theorem trap_bytes {ω : Oracle} {u u' : State} (h : macos.trap ω u = some u') {y : UInt64}
    (hy : ∀ i < (u.regs.x 2).toNat, u.regs.x 1 + UInt64.ofNat i ≠ y) : u'.mem.bytes y = u.mem.bytes y := by
  unfold Abi.trap at h
  split at h
  · rename_i c nr hc
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    show m.bytes y = _
    by_cases h8 : u.regs.x 8#5 = 63
    · have e : macos.sysCall u = some (⟨"read", [u.regs.x 0], [], [(u.regs.x 2).toNat]⟩, false) := by
        show (if u.regs.x 8 = 93 then _ else _) = _
        simp [h8, LinuxNums.a64]
      rw [e] at hc; cases hc
      have e' : macos.sysOut u = [u.regs.x 1] := by
        show (if u.regs.x 8 = 63 then _ else _) = _
        simp [h8]
      rw [e'] at hm
      exact writeAll_one_out hm hy
    · have e' : macos.sysOut u = [] := by
        show (if u.regs.x 8 = 63 then _ else _) = _
        simp [h8]
      rw [e'] at hm; cases hm; rfl
  · cases h

/-- `exit` returns `0`, keeps memory and halts the world after its event. -/
theorem trap_exit {ω : Oracle} {u : State} (h8 : u.regs.x 8#5 = 93) :
    macos.trap ω u = some ⟨u.regs.set 0 0, u.mem,
      (u.world.ask ω ⟨"exit", [u.regs.x 0], [], []⟩ true).2⟩ := by
  have e : macos.sysCall u = some (⟨"exit", [u.regs.x 0], [], []⟩, true) := by
    show (if u.regs.x 8 = 93 then _ else _) = _
    simp [h8]
  have e' : macos.sysOut u = [] := by
    show (if u.regs.x 8 = 63 then _ else _) = _
    simp [h8]
  unfold Abi.trap
  rw [e, e']
  simp only [Memory.writeAll, Option.map_some]
  congr 2
  show u.regs.set 0 _ = _
  unfold World.ask; split <;> rfl

/-- A system call of the model that does not halt the world is `write` or `read`. -/
theorem trap_live {ω : Oracle} {t : State} {r : Regs} {mem' : Memory} {w' : World}
    (hh : t.world.halted = false) (h : macos.trap ω t = some ⟨r, mem', w'⟩) (hw : w'.halted = false) :
    t.regs.x 8 = 64 ∨ t.regs.x 8 = 63 := by
  by_cases h93 : t.regs.x 8#5 = 93
  · rw [trap_exit h93] at h; cases h; simp [World.ask, hh] at hw
  · unfold Abi.trap at h
    split at h
    · rename_i c nr hc
      have : (if t.regs.x 8 = 93 then _ else _) = some (c, nr) := hc
      by_cases h64 : t.regs.x 8#5 = 64
      · exact Or.inl h64
      · by_cases h63 : t.regs.x 8#5 = 63
        · exact Or.inr h63
        · simp [h64, h63, LinuxNums.a64] at this; exact absurd this.1 h93
    · cases h

/-! ## Stretches of the routine -/

/-- The registers the routine saves, with their words in `mp_mac_save`. -/
def savePs : List (Reg × Nat) :=
  [(3, 0), (4, 1), (5, 2), (6, 3), (7, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (30, 10)]

theorem saveIs_eq : saveIs {} = savePs.map fun p => .str .x p.1 (saveAt p.2) := rfl

theorem restoreIs_eq : restoreIs {} = [.ldr .x 0 (saveAt 11), .addImm true false true 31 0 1 false,
    .csel .csel true 0 1 0 .eq] ++ (savePs.map fun p => .ldr .x p.1 (saveAt p.2)) ++ [.ret 30] := rfl

theorem savePs_ok : ∀ p ∈ savePs, p.2 < 12 ∧ p.1 ≠ 9 ∧ p.1 ≠ 31 := by decide

theorem savePs_nodup : (savePs.map Prod.snd).Nodup ∧ (savePs.map Prod.fst).Nodup := by decide

/-- `subs xzr, xn, #imm` sets the flags. -/
theorem go_cmp {ω : Oracle} {u : State} (hh : u.world.halted = false) (hp : u.regs.pc % 4 = 0)
    (n : Reg) (imm : BitVec 12) :
    go ω [.addImm true true true 31 n imm false] u =
      some (u.goto { u.regs with flags := (addSub true true (u.regs.x n) imm.toNat.toUInt64).2 }
        (u.regs.pc + 4)) := by
  simp [go, exec, hh, hp, Regs.setZ, State.goto]

/-- The entry up to the test of `exit`: `x9` holds the address `b` of `mp_mac_save`, the saved
registers are in its words, `x16` holds the GOT's address and the flags compare `x8` with 93. -/
theorem go_entry {ω : Oracle} {s : State} {b e : UInt64} {imm₁ imm₂ : BitVec 21} {lo₁ lo₂ : BitVec 12}
    (hh : s.world.halted = false) (hp : s.regs.pc % 4 = 0) (hR₁ : SymReach s.regs.pc imm₁ lo₁ b)
    (hR₂ : SymReach (s.regs.pc + UInt64.ofNat 52) imm₂ lo₂ e) (hS : SaveAt s.mem b) :
    ∃ s', go ω ([.adr true 9 imm₁, lo12I 9 lo₁] ++ saveIs {} ++ [.adr true 16 imm₂, lo12I 16 lo₂] ++
        gotTail ++ [.addImm true true true 31 8 93 false]) s = some s' ∧
      s'.regs.pc = s.regs.pc + 80 ∧ s'.regs.flags = (addSub true true (s.regs.x 8) 93).2 ∧
      (∀ k, s'.regs.x k = if k = 9 then b else if k = 16 then gotAt e else s.regs.x k) ∧
      s'.world = s.world ∧ Memory.Frame s.mem s'.mem ∧
      (∀ y, (∀ i < saveSize, y ≠ b + UInt64.ofNat i) → s'.mem.bytes y = s.mem.bytes y) ∧
      ∀ p ∈ savePs, sv s'.mem b p.2 = s.regs.x p.1 := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [go_symAddr (by decide) hh hp hR₁, go_append]
  let s₁ := s.goto (s.regs.set 9 b) (s.regs.pc + 8)
  obtain ⟨s₂, hg₂, hr₂, hw₂, hF₂, hb₂, -, hsv₂⟩ := go_saves (ω := ω) savePs s₁ hh
    (by simpa [s₁, State.goto] using pc_add _ _ hp (by decide)) (by simp [s₁, State.goto])
    hS (fun p hp => (savePs_ok p hp).1) savePs_nodup.1
  rw [saveIs_eq, hg₂, Option.bind_some]
  have hp₂ : s₂.regs.pc = s.regs.pc + 52 := by rw [hr₂]; simp [s₁, State.goto, UInt64.add_assoc]; rfl
  have hh₂ : s₂.world.halted = false := by rw [hw₂]; simpa [s₁, State.goto] using hh
  rw [go_symAddr (by decide) hh₂ (by rw [hp₂]; exact pc_add _ _ hp (by decide))
    (by rw [hp₂]; exact hR₂), go_append, go_gotTail (by simpa [State.goto] using hh₂)
    (by simp [State.goto, hp₂]; exact pc_add _ _ (pc_add _ _ hp (by decide)) (by decide)),
    Option.bind_some, go_cmp (by simpa [State.goto] using hh₂)
      (by simp [State.goto, hp₂]; exact pc_add _ _ (pc_add _ _ (pc_add _ _ hp (by decide)) (by decide)) (by decide))]
  have hx₂ : ∀ k, s₂.regs.x k = if k = 9 then b else s.regs.x k := fun k => by
    rw [hr₂]; simp [s₁, State.goto]
  refine ⟨_, rfl, ?_, ?_, fun k => ?_, ?_, ?_, fun y hy => ?_, fun p hp => ?_⟩
  · simp [State.goto, hp₂, UInt64.add_assoc]
  · simp [State.goto, hr₂, s₁]
  · simp only [State.goto, Regs.set_x, hx₂]; split <;> simp_all
  · simp [State.goto, hw₂, s₁]
  · exact hF₂
  · exact hb₂ y hy
  · show sv s₂.mem b p.2 = _
    rw [hsv₂ p hp]
    obtain ⟨-, h9, h31⟩ := savePs_ok p hp
    have h9' : ¬ p.1 = 9#5 := h9
    have h31' : ¬ p.1 = 31#5 := h31
    simp [s₁, State.goto, h9', h31']

/-- `pickIs` and `adr x30`: with `x8` the number of `write` or `read`, `x16` gets the address of
the model function from its GOT slot and `x30` the return address. -/
theorem go_pick {ω : Oracle} {u : State} {G T₀ : UInt64} {c : BitVec 21} (hh : u.world.halted = false)
    (hp : u.regs.pc % 4 = 0) (h16 : u.regs.x 16 = G) (hG : Fixed u.mem G gotBytes) {n : Nat}
    (hn : (n = 0 ∧ u.regs.x 8 = 64) ∨ (n = 1 ∧ u.regs.x 8 = 63)) (hT : u.regs.pc + 20 + sext c = T₀) :
    ∃ u', go ω (pickIs {} ++ [.adr false 30 c]) u = some u' ∧ u'.mem = u.mem ∧ u'.world = u.world ∧
      u'.regs.pc = u.regs.pc + 24 ∧ u'.regs.x 16 = libAddr n ∧ u'.regs.x 30 = T₀ ∧
      ∀ k, k ≠ 15 → k ≠ 16 → k ≠ 17 → k ≠ 30 → u'.regs.x k = u.regs.x k := by
  rcases hn with ⟨rfl, h8⟩ | ⟨rfl, h8⟩
  · have h8' : u.regs.x 8#5 = 64 := h8
    have hrd : u.mem.readWord G Size.x.bytes = some (libAddr 0) := by
      have := readWord_got hG (n := 0) (by omega); simp at this; exact this
    have h16' : u.regs.x 16#5 = G := h16
    simp [pickIs, go, exec, hh, hp, h8', pc_add, State.goto, Regs.setZ, UInt64.add_assoc, subs_z,
      Cond.holds, bin, Addr.ea, Addr.aligned, Addr.base, h16', hrd]
    exact ⟨by rw [← hT, UInt64.add_assoc], fun k a b c d => by simp [a, b, c, d]⟩
  · have h8' : u.regs.x 8#5 = 63 := h8
    have hrd : u.mem.readWord (G + 8) Size.x.bytes = some (libAddr 1) := by
      have := readWord_got hG (n := 1) (by omega); simp at this; exact this
    have h16' : u.regs.x 16#5 = G := h16
    simp [pickIs, go, exec, hh, hp, h8', pc_add, State.goto, Regs.setZ, UInt64.add_assoc, subs_z,
      Cond.holds, bin, Addr.ea, Addr.aligned, Addr.base, h16', hrd, CselOp.eval]
    exact ⟨by rw [← hT, UInt64.add_assoc], fun k a b c d => by simp [a, b, c, d]⟩

/-! ## The model code -/

/-- Code made of 512-byte chunks, each a function padded with zeros, holds function `n` at
`512 n`. -/
theorem codeAt_chunks {m : Memory} : ∀ (L : List (List UInt8)) (a : UInt64),
    (∀ f ∈ L, f.length ≤ 512) → m.CodeAt a (L.map fun f => f ++ List.replicate (512 - f.length) 0).flatten →
    ∀ n f, L[n]? = some f → m.CodeAt (a + UInt64.ofNat (512 * n)) f
  | [], _, _, _, _, _, h => by simp at h
  | f₀ :: L, a, hl, hc, n, f, hf => by
    rw [List.map_cons, List.flatten_cons] at hc
    obtain ⟨h₁, h₂⟩ := Sel.codeAt_append _ _ _ _ hc
    have hlen : (f₀ ++ List.replicate (512 - f₀.length) 0).length = 512 := by
      have := hl f₀ List.mem_cons_self; simp; omega
    cases n with
    | zero =>
      cases hf
      simpa using (Sel.codeAt_append _ _ _ _ h₁).1
    | succ n =>
      rw [hlen] at h₂
      have := codeAt_chunks L _ (fun g hg => hl g (List.mem_cons_of_mem _ hg)) h₂ n f (by simpa using hf)
      rwa [add_add, show 512 + 512 * n = 512 * (n + 1) by omega] at this

theorem lib_code {m : Memory} (h : m.CodeAt libBase libPage.bytes) {n : Nat} {f : List UInt8}
    (hf : libFns[n]? = some f) : m.CodeAt (libAddr n) f :=
  codeAt_chunks libFns libBase (fun g hg => by
    have := List.all_eq_true.mp libFns_fit g hg; simpa using this) h n f hf

/-- The instructions of `write` or `read` are at `libAddr n`. -/
theorem fileIo_code {m : Memory} (h : m.CodeAt libBase libPage.bytes) {n : Nat} {nr : BitVec 16}
    (hn : (n = 0 ∧ nr = 64) ∨ (n = 1 ∧ nr = 63)) :
    m.CodeAt (libAddr n) ((alignPre ((fileIoBody n nr).length + 2) ++ fileIoBody n nr ++ [Instr.ret 30]).flatMap bytes) := by
  have hc := lib_code h (n := n) (f := fileIo n nr) (by rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  have e : fileIo n nr = (alignPre ((fileIoBody n nr).length + 2) ++ fileIoBody n nr ++ [Instr.ret 30]).flatMap bytes ++
      stuck := by simp [fileIo, aligned, alignedIs]
  rw [e] at hc
  exact (Sel.codeAt_append _ _ _ _ hc).1

/-- The instructions of `_exit` are at `libAddr 2`. -/
theorem exit_code {m : Memory} (h : m.CodeAt libBase libPage.bytes) :
    m.CodeAt (libAddr 2) ((alignedIs [.mov .z true 8 93 0, .svc 0]).flatMap bytes) :=
  (Sel.codeAt_append _ _ _ _ (lib_code h (n := 2) (f := exitFn) rfl)).1

/-- The instructions of `__error` are at `libAddr 3`. -/
theorem error_code {m : Memory} (h : m.CodeAt libBase libPage.bytes) :
    m.CodeAt (libAddr 3) ((errorBody ++ [Instr.ret 30]).flatMap bytes) :=
  lib_code h (n := 3) (f := errorFn) rfl

end Millipede.A64.MacLib
