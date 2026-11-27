module

public import Millipede.Target.RV64.OpsLaws
public import Millipede.Target.SelCall

@[expose] public section

/-!
# RV64's call operations

The selector builds its call and return blocks from RV64's call operations `calls k c`, and this
module proves their laws, `calls_laws`, so the shared proofs of `call` and `ret` hold of the
selected code. A callee's frame is addressed through `t3`, which holds `sp - fsize W` before the
call, the call is `jal ra`, the callee's entry moves `sp` down by `fsize W`, saves `ra` in word `W` of
its frame and, with the option `memBase`, puts the data region's address into `gp`, and a return
reloads `ra`, moves `sp` back up and jumps through `ra`.
-/

namespace Millipede.RV64.Select

open Flat (Operand)
open Millipede.RegAlloc

/-! ## Frame arithmetic -/

theorem fsize_eq (W : Nat) : fsize W = 8 * fw W := by unfold fw fsize; omega

theorem fw_gt (W : Nat) : W < fw W := by unfold fw fsize; omega

theorem fw_even (W : Nat) : fw W % 2 = 0 := by unfold fw fsize; omega

/-- A 12-bit field `4096 - f` is `-f` sign-extended. -/
theorem sext_neg {f : Nat} (h0 : 0 < f) (h : f ≤ 2048) :
    sext (BitVec.ofNat 12 (4096 - f)) = 0 - UInt64.ofNat f := by
  apply UInt64.toNat_inj.mp
  rw [sext12 _ (by omega)]
  grind

/-- A stack word of an even index above a 16-aligned base is 16-aligned. -/
theorem wa16 {lo j : Nat} (hlo : lo % 16 = 0) (hj : j % 2 = 0) :
    Sel.wa lo j % 16 = 0 := by
  apply UInt64.toNat_inj.mp; simp [Sel.wa, UInt64.toNat_mod]; omega

/-! ## Pieces of the runs -/

@[simp] theorem plain_frameI (sub : Bool) (d s : Reg) (W : Nat) :
    Plain (frameI sub d s W) ↔ Wr d := plain_addi ..

theorem get_x {r : Regs} {q : Reg} (hq : q ≠ 0) : r.get q = r.x q := by
  unfold Regs.get; split <;> simp_all

@[simp] theorem goto_x (t : State) (r : Regs) (a : UInt64) (q : Reg) :
    (t.goto r a).regs.x q = r.x q := rfl
@[simp] theorem goto_pc (t : State) (r : Regs) (a : UInt64) : (t.goto r a).regs.pc = a := rfl
@[simp] theorem goto_mem (t : State) (r : Regs) (a : UInt64) : (t.goto r a).mem = t.mem := rfl
@[simp] theorem goto_world (t : State) (r : Regs) (a : UInt64) : (t.goto r a).world = t.world := rfl

/-- `addi d, s, -fsize W` moves `s` down by the bytes of a frame of `W` words. -/
theorem exec_frameSub {trap : State → Option State} {n : Nat} {d s : Reg} {W : Nat} {t : State}
    (hW : W < maxFrame) (ha : t.regs.pc % 4 = 0) :
    exec trap (frameI true d s W) n t =
      some (t.goto (t.regs.set d (t.regs.get s - UInt64.ofNat (fsize W))) (t.regs.pc + 4)) := by
  have h1 : 0 < fsize W := by unfold fsize; omega
  have h2 : fsize W < 2048 := by unfold fsize maxFrame at *; omega
  rw [frameI, addi, exec_alu rfl n ha]
  simp [ImmOp.alu, AluOp.eval, sext_neg h1 (by omega), UInt64.sub_eq_add_neg]

/-- `addi d, s, fsize W` moves `s` up by the bytes of a frame of `W` words. -/
theorem exec_frameAdd {trap : State → Option State} {n : Nat} {d s : Reg} {W : Nat} {t : State}
    (hW : W < maxFrame) (ha : t.regs.pc % 4 = 0) :
    exec trap (frameI false d s W) n t =
      some (t.goto (t.regs.set d (t.regs.get s + UInt64.ofNat (fsize W))) (t.regs.pc + 4)) := by
  have h2 : fsize W < 2048 := by unfold fsize maxFrame at *; omega
  rw [frameI, addi, exec_alu rfl n ha]
  simp [ImmOp.alu, AluOp.eval, sext_small h2]

/-- `addi t3, sp, -fsize W` addresses the callee frame of `W` words below `sp`. -/
theorem run_preT {ω : Oracle} {lo j' W : Nat} {t : State} (hW : W < maxFrame)
    (hsp : t.regs.x Reg.sp = Sel.wa lo (j' + fw W)) (htop : lo + 8 * (j' + fw W) < 2 ^ 64)
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0) :
    ∃ t', Sel.runIs (A := arch) linux ω [frameI true t3 Reg.sp W] t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.x Reg.sp = t.regs.x Reg.sp ∧ t'.regs.pc % 4 = 0 ∧
      t'.regs.x t3 = Sel.wa lo j' ∧ ∀ q, q ≠ t3 → t'.regs.get q = t.regs.get q := by
  refine ⟨_, runIs_one hh fun n => exec_frameSub hW ha, rfl, rfl, ?_, pc4 ha, ?_,
    fun q hq => get_set_ne hq⟩
  · simp [Regs.set_x, t3, Reg.sp]
  · simp only [goto_x, Regs.set_x, ← x_sp, hsp, fsize_eq]
    rw [Sel.wa_sub_words (by omega) htop, Nat.add_sub_cancel]; simp [t3]

/-- `jalr` clears bit 0 of its target, which keeps a multiple of 4. -/
theorem and_not_one {v : UInt64} (h : v % 4 = 0) : v &&& ~~~1 = v := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_one, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_one]
  rcases i with _ | i
  · have := congrArg UInt64.toNat h
    simp [UInt64.toNat_mod, BitVec.getLsbD, Nat.testBit] at this ⊢; omega
  · simp [hi]

/-- An instruction whose bytes are at `pc` and that runs from `t` to `t'` is one step of the
machine. -/
theorem leg_one {ω : Oracle} {Q : State → Prop} {i : Instr} {t t' : State} {cy : Nat}
    (hh : t.world.halted = false) (hv : i.valid = true) (hc : t.mem.CodeAt t.regs.pc (bytes i))
    (hx : exec (linux.trap ω) i 4 t = some t') (hQ : Q t) (hQ' : Q t') :
    Sel.Leg (A := arch) linux ω Q t cy 1 t' :=
  Sel.Leg.one (Sel.step_exec (A := arch) (i := i) linux laws hh
    (show isa.encode i = _ by simp [isa, hv])
    hc (by rw [bytes_length]; exact hx)) hQ hQ'

/-- The first instruction of encoded code at `a`, and the rest four bytes on. -/
theorem codeAt_cons {m : Memory} {a : UInt64} {i : Instr} {is : List Instr} {code : List UInt8}
    (he : Asm.encodeAll isa (i :: is) = some code) (hc : m.CodeAt a code) :
    ∃ rest, i.valid = true ∧ m.CodeAt a (bytes i) ∧ Asm.encodeAll isa is = some rest ∧
      m.CodeAt (a + 4) rest := by
  obtain ⟨e, es, he1, hes, rfl⟩ := Asm.encodeAll_cons_inv he
  obtain ⟨hv, rfl⟩ := isa_encode he1
  obtain ⟨h1, h2⟩ := Sel.codeAt_append _ _ _ _ hc
  exact ⟨es, hv, h1, hes, by simpa using h2⟩

/-- The code of a memory argument's operand is plain. -/
theorem plain_srcZ (k c : Nat) (o : Operand) : ∀ i ∈ (srcZ k c o).1, Plain i := by
  unfold srcZ; split
  · simp
  · cases o with
    | imm w => exact plain_li (by decide) w
    | slot y => simp only [src]; split <;> simp [ldIs, Wr]

theorem resR_toNat {i : Nat} (hi : i < 8) : (BitVec.ofNat 5 (10 + i) : Reg).toNat = 10 + i := by
  simp only [BitVec.toNat_ofNat]; omega

theorem resR_ne_of {i : Nat} (hi : i < 8) {r : Reg} (hr : r.toNat < 10 ∨ 18 ≤ r.toNat) :
    (BitVec.ofNat 5 (10 + i) : Reg) ≠ r := fun h => by
  have := congrArg BitVec.toNat h; rw [resR_toNat hi] at this; omega

/-- A plain instruction alone is straight-line code of the convention. -/
theorem straight1 {k c : Nat} {ω : Oracle} {i : Instr} (h : Plain i) :
    ∀ i' ∈ [i], Sel.StraightC (conv k c mb) linux ω i' := fun _ hi => by
  rw [List.mem_singleton.1 hi]; exact straightC h

section Laws
variable {k c : Nat}

/-- The operand of a memory argument in some register: `x0` for a zero, the register of a register
location, or `t0` loaded with an immediate or a frame slot. -/
theorem run_srcZ {ω : Oracle} {P : Lin.Prog} {AP : Asm.Prog arch} {σ : String → Option UInt64}
    {lo N : Nat} {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    {t : State} {o : Operand} (hM : Sel.MatchAt (conv k c mb) P AP σ lo N s m fn f a j)
    (hsm : fn.frame < maxFrame) (ho : Lin.OpsBelow [o] fn.frame) (hR : Sel.Region t.mem lo N)
    (hw : ∀ i, j ≤ i → i < N → Sel.word t.mem lo i = Sel.word m.mem lo i)
    (hsp : t.regs.x Reg.sp = m.regs.x Reg.sp) (hh : t.world.halted = false)
    (ha : t.regs.pc % 4 = 0)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.get (loc k y) = m.regs.get (loc k y)) :
    ∃ t', Sel.runIs (A := arch) linux ω (srcZ k c o).1 t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.x Reg.sp = t.regs.x Reg.sp ∧ t'.regs.pc % 4 = 0 ∧
      t'.regs.get (srcZ k c o).2 = o.eval s.frame ∧
      ∀ r', r' ≠ t0 → t'.regs.get r' = t.regs.get r' := by
  unfold srcZ; split
  · exact ⟨t, rfl, rfl, rfl, rfl, ha, by simp [Operand.eval], fun _ _ => rfl⟩
  · cases o with
    | imm w =>
      obtain ⟨t', e, hm, hw', hp, hd, hq⟩ := run_li (ω := ω) (d := t0) (by decide) w hh ha
      exact ⟨t', e, hm, hw', hq Reg.sp (by decide), hp, hd, hq⟩
    | slot y =>
      have hy : y < fn.frame := ho y List.mem_cons_self
      by_cases hyk : y < k + c
      · simp only [src, hyk, ite_true]
        exact ⟨t, rfl, rfl, rfl, rfl, ha, reg_of_keep hM hy hyk (hK y rfl hyk), fun _ _ => rfl⟩
      · simp only [src, hyk, ite_false, ldIs]
        have hv := hM.locs y hy
        simp only [conv_k, conv_c, hyk, ite_false] at hv
        have hroom := hM.room
        have := Sel.slot_lt_frameW hy (Nat.le_of_not_lt hyk)
        simp only [conv_k, conv_c] at hroom
        obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_ldw (ω := ω) (r := t0) (b := Reg.sp) (x := y - c)
          (v := s.frame y) (by decide) (by unfold maxFrame at hsm; omega) hh ha (by
            rw [← x_sp, hsp, show m.regs.x Reg.sp = Sel.wa lo j from hM.sp, wa_off,
              Sel.readWord_wa hR (by omega), hw _ (by omega) (by omega),
              show j + (y - c) = j + y - c by omega, hv])
        exact ⟨t', h1, h2, h3, h6 Reg.sp (by decide), h4, h5, h6⟩

/-- `ld ra, 8W(sp); addi sp, sp, fsize W; jalr x0, 0(ra)` returns to the saved address when it is a
multiple of 4, and frees the frame. -/
theorem run_tailA {ω : Oracle} {lo N j cy W : Nat} {ra : UInt64} {code : List UInt8} {t : State}
    (hW : W < maxFrame) (hsp : t.regs.x Reg.sp = Sel.wa lo j) (hjN : j + fw W ≤ N)
    (hra : Sel.word t.mem lo (j + W) = ra) (hal : ra % 4 = 0)
    (he : Asm.encodeAll isa ((calls k c mb).tail W) = some code) (hc : t.mem.CodeAt t.regs.pc code)
    (hR : Sel.Region t.mem lo N) (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0) :
    ∃ t', Sel.Leg (A := arch) linux ω (Sel.SpFrom (A := arch) lo N j) t cy 3 t' ∧
      t'.regs.pc = ra ∧ t'.regs.x Reg.sp = Sel.wa lo (j + fw W) ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ ∀ q, q ≠ Reg.ra → q ≠ Reg.sp → t'.regs.get q = t.regs.get q := by
  have htop := hR.top
  have hfw := fw_gt W
  obtain ⟨c₂, hv₁, hc₁, he₂, hc₂⟩ := codeAt_cons he hc
  obtain ⟨c₃, hv₂, hc₂', he₃, hc₃⟩ := codeAt_cons he₂ hc₂
  obtain ⟨-, hv₃, hc₃', -, -⟩ := codeAt_cons he₃ hc₃
  have x₁ := exec_ldw (trap := linux.trap ω) (n := 4) (r := Reg.ra) (b := Reg.sp) (x := W)
    (by unfold maxFrame at hW; omega) ha
    (by rw [← x_sp, hsp, wa_off, Sel.readWord_wa hR (by omega), hra])
  generalize ht₁ : t.goto (t.regs.set Reg.ra ra) (t.regs.pc + 4) = t₁ at x₁
  have ha₁ : t₁.regs.pc % 4 = 0 := by rw [← ht₁]; exact pc4 ha
  have hsp₁ : t₁.regs.get Reg.sp = Sel.wa lo j := by
    rw [← ht₁, goto_get, get_set_ne (by decide)]; exact hsp
  have x₂ := exec_frameAdd (trap := linux.trap ω) (n := 4) (d := Reg.sp) (s := Reg.sp) (t := t₁)
    hW ha₁
  rw [hsp₁, fsize_eq, Sel.wa_add_words] at x₂
  generalize ht₂ : t₁.goto (t₁.regs.set Reg.sp (Sel.wa lo (j + fw W))) (t₁.regs.pc + 4) = t₂ at x₂
  have ha₂ : t₂.regs.pc % 4 = 0 := by rw [← ht₂]; exact pc4 ha₁
  have hsp₂ : t₂.regs.x Reg.sp = Sel.wa lo (j + fw W) := by rw [← ht₂]; simp [Regs.set_x, Reg.sp]
  have hra₂ : t₂.regs.get Reg.ra = ra := by
    rw [← ht₂, goto_get, get_set_ne (by decide), ← ht₁, goto_get, get_set_eq (by decide) rfl]
  have x₃ : exec (linux.trap ω) (.jalr 0 Reg.ra 0) 4 t₂ = some (t₂.goto t₂.regs ra) := by
    have hs : sext (0 : BitVec 12) = 0 := rfl
    simp only [exec, ha₂, hra₂, hs, State.jump]
    simp [and_not_one hal, hal, Regs.set]
  have hm₁ : t₁.mem = t.mem := by rw [← ht₁]; rfl
  have hm₂ : t₂.mem = t.mem := by rw [← ht₂, goto_mem, hm₁]
  have hw₁ : t₁.world = t.world := by rw [← ht₁]; rfl
  have hw₂ : t₂.world = t.world := by rw [← ht₂, goto_world, hw₁]
  have hpc₁ : t₁.regs.pc = t.regs.pc + 4 := by rw [← ht₁]; rfl
  have hpc₂ : t₂.regs.pc = t.regs.pc + 4 + 4 := by rw [← ht₂, goto_pc, hpc₁]
  have hQ : Sel.SpFrom (A := arch) lo N j t := ⟨j, Nat.le_refl _, by omega, hsp⟩
  have hQ₂ : Sel.SpFrom (A := arch) lo N j t₂ := ⟨j + fw W, by omega, hjN, hsp₂⟩
  refine ⟨_, ((leg_one hh hv₁ hc₁ x₁ hQ ⟨j, Nat.le_refl _, by omega, hsp₁⟩).trans
      (leg_one (by rw [hw₁]; exact hh) hv₂ (by rw [hm₁, hpc₁]; exact hc₂') x₂
        ⟨j, Nat.le_refl _, by omega, hsp₁⟩ hQ₂)).trans
      (leg_one (by rw [hw₂]; exact hh) hv₃ (by rw [hm₂, hpc₂]; exact hc₃') x₃ hQ₂ hQ₂),
    rfl, hsp₂, hm₂, hw₂, fun q h1 h2 => ?_⟩
  rw [goto_get, ← ht₂, goto_get, get_set_ne h2, ← ht₁, goto_get, get_set_ne h1]

/-- `jal ra, g` resolved to the address `ag` of `g` jumps there and leaves the return address in
`ra`. -/
theorem run_xferT {ω : Oracle} {lo N j' W cy g : Nat} {ag p : UInt64}
    {ρ : Asm.Ref → Option UInt64} {t : State} (hsp : t.regs.x Reg.sp = Sel.wa lo (j' + fw W))
    (hc : Sel.SeqAt (A := arch) t.mem ρ p [(calls k c mb).xfer g])
    (hag : ρ (.sym (Sel.fnSym g)) = some ag) (hpc : t.regs.pc = p) (hjN : j' + fw W ≤ N)
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0) :
    ∃ t', Sel.Leg (A := arch) linux ω (Sel.SpFrom (A := arch) lo N j') t cy 1 t' ∧
      t'.regs.pc = ag ∧ t'.regs.x Reg.ra = p + 4 ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      ∀ q, q ≠ Reg.ra → t'.regs.get q = t.regs.get q := by
  obtain ⟨ins, code, hr, he, hcode⟩ := hc
  obtain ⟨i', is', h₁, -, rfl⟩ := Asm.resolveAt_cons_inv hr
  obtain ⟨T, v, hT, hv, rfl⟩ := resolve_jal (d := Reg.ra) h₁
  rw [hag] at hT; cases hT
  obtain ⟨-, hv₁, hc₁, -, -⟩ := codeAt_cons he hcode
  have hal : ag % 4 = 0 := halves_aligned hv rfl (hpc ▸ ha)
  have x₁ : exec (linux.trap ω) (.jal Reg.ra (BitVec.ofNat 20 v)) 4 t =
      some (t.goto (t.regs.set Reg.ra (t.regs.pc + 4)) ag) := by
    simp only [exec, ha, State.jump]; rw [hpc, halves_reach (by omega) hv rfl]; simp [hal]
  have hsp' : (t.goto (t.regs.set Reg.ra (t.regs.pc + 4)) ag).regs.x Reg.sp =
      Sel.wa lo (j' + fw W) := by
    simpa [Regs.set_x, Reg.sp, Reg.ra] using hsp
  exact ⟨_, leg_one hh hv₁ (by rw [hpc]; exact hc₁) x₁ ⟨_, by omega, hjN, hsp⟩
      ⟨_, by omega, hjN, hsp'⟩, rfl, by simp [Regs.set_x, Reg.ra, hpc], rfl, rfl,
    fun q hq => get_set_ne hq⟩

/-- The entry `addi sp, sp, -fsize W; sd ra, 8W(sp)` sets up a frame of `W` words and saves `ra`
in its word `W`. -/
theorem run_entryT {ω : Oracle} {lo N j' W cy : Nat} {ra p : UInt64}
    {ρ : Asm.Ref → Option UInt64} {t : State} (hra : t.regs.x Reg.ra = ra)
    (hsp : t.regs.x Reg.sp = Sel.wa lo (j' + fw W)) (hW : W < maxFrame)
    (hc : Sel.SeqAt (A := arch) t.mem ρ p (ops (entryIs W))) (hpc : t.regs.pc = p) (hp : p % 4 = 0)
    (hjN : j' + fw W ≤ N) (hR : Sel.Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', Sel.Leg (A := arch) linux ω (Sel.SpFrom (A := arch) lo N j') t cy 2 t' ∧
      t'.regs.pc = p + 8 ∧ t'.regs.x Reg.sp = Sel.wa lo j' ∧ Sel.word t'.mem lo (j' + W) = ra ∧
      t'.world = t.world ∧ Memory.Frame t.mem t'.mem ∧ Sel.LowSame lo t.mem t'.mem ∧
      Sel.Region t'.mem lo N ∧
      (∀ q, q < N → q ≠ j' + W → Sel.word t'.mem lo q = Sel.word t.mem lo q) ∧
      ∀ q, q ≠ Reg.sp → t'.regs.get q = t.regs.get q := by
  obtain ⟨ie, code, hr, he, hcode⟩ := hc
  obtain rfl := resolveAt_ops_inv hr
  have htop := hR.top
  have hfw := fw_gt W
  have ha : t.regs.pc % 4 = 0 := hpc ▸ hp
  obtain ⟨c₂, hv₁, hc₁, he₂, hc₂⟩ := codeAt_cons he hcode
  obtain ⟨-, hv₂, hc₂', -, -⟩ := codeAt_cons he₂ hc₂
  have x₁ := exec_frameSub (trap := linux.trap ω) (n := 4) (d := Reg.sp) (s := Reg.sp) hW ha
  rw [← x_sp, hsp, fsize_eq, Sel.wa_sub_words (by omega) (by omega), Nat.add_sub_cancel] at x₁
  generalize ht₁ : t.goto (t.regs.set Reg.sp (Sel.wa lo j')) (t.regs.pc + 4) = t₁ at x₁
  have hsp₁ : t₁.regs.x Reg.sp = Sel.wa lo j' := by rw [← ht₁]; simp [Regs.set_x, Reg.sp]
  have hra₁ : t₁.regs.get Reg.ra = ra := by rw [← ht₁, goto_get, get_set_ne (by decide)]; exact hra
  have hm₁ : t₁.mem = t.mem := by rw [← ht₁]; rfl
  have hw₁ : t₁.world = t.world := by rw [← ht₁]; rfl
  have hpc₁ : t₁.regs.pc = t.regs.pc + 4 := by rw [← ht₁]; rfl
  obtain ⟨mem', hw, hR', hF', hv, hrest⟩ := Sel.writeWord_wa hR (show j' + W < N by omega) ra
  have x₂ := exec_sdw (trap := linux.trap ω) (n := 4) (t := t₁) (r := Reg.ra) (b := Reg.sp) (x := W)
    (mem' := mem') (by unfold maxFrame at hW; omega) (by rw [hpc₁]; exact pc4 ha)
    (by rw [← x_sp, hsp₁, wa_off, hra₁, hm₁]; exact hw)
  have hQ₁ : Sel.SpFrom (A := arch) lo N j' t₁ := ⟨j', Nat.le_refl _, by omega, hsp₁⟩
  refine ⟨_, (leg_one hh hv₁ (by rw [hpc]; exact hc₁) x₁ ⟨_, by omega, hjN, hsp⟩ hQ₁).trans
      (leg_one (by rw [hw₁]; exact hh) hv₂ (by rw [hm₁, hpc₁, hpc]; exact hc₂') x₂ hQ₁ hQ₁),
    by simp only [goto_pc]; rw [hpc₁, hpc, UInt64.add_assoc]; rfl, hsp₁, hv, hw₁, hF',
    Sel.writeWord_wa_low hR (by omega) hw, hR', hrest, fun q hq => ?_⟩
  show Regs.get (t₁.goto t₁.regs _).regs q = _
  rw [goto_get, ← ht₁, goto_get, get_set_ne hq]

/-- `auipc r, s; addi r, r, s` at `q` puts the address of symbol `s` into `r` in two steps that
keep `sp`, memory and every other register. -/
theorem leg_symAddr {ω : Oracle} {lo N j' cy : Nat} {q D : UInt64} {r : Reg} {s : String}
    {ρ : Asm.Ref → Option UInt64} {t : State} (hr : r ≠ 0) (hrs : r ≠ Reg.sp)
    (hc : Sel.SeqAt (A := arch) t.mem ρ q (symAddr r s)) (hD : ρ (.sym s) = some D)
    (hpc : t.regs.pc = q) (hQ : Sel.SpFrom (A := arch) lo N j' t) (hwx : t.mem.WxorX)
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0) :
    ∃ t', Sel.Leg (A := arch) linux ω (Sel.SpFrom (A := arch) lo N j') t cy 2 t' ∧
      t'.regs.pc = q + 8 ∧ t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.get r = D ∧
      ∀ q', q' ≠ r → t'.regs.get q' = t.regs.get q' := by
  obtain ⟨ins, code, hres, he, hcode⟩ := hc
  obtain ⟨pre, rfl, hlen, ⟨u, v, rfl⟩, hrun⟩ := ops_run_sym (ω := ω) (xs := []) (ys := []) hr hD
    (by rw [show ops ([] : List Instr) ++ symAddr r s ++ ops [] = symAddr r s by simp [ops]]
        exact hres)
  obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := hrun [] t rfl (by simp [hpc]) hh ha
  simp only [List.nil_append, List.append_nil] at he hcode h1 hlen
  obtain ⟨hM, -, -, hpc', hall⟩ := Sel.run_straight (A := arch) (abi := linux) laws cy hwx he
    (by show t.mem.CodeAt t.regs.pc code; rw [hpc]; exact hcode)
    (fun i hi => by
      have hb : ∀ i' : Instr, i' = .auipc r u ∨ i' = .opImm .addi r r v →
          Sel.Straight (A := arch) linux ω i' := by
        rintro i' (rfl | rfl) <;>
          exact straight_basic (by simp [Instr.valid]) rfl rfl (by simpa [Instr.writes, sp_zw] using hrs)
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hb _ (Or.inl rfl)
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hb _ (Or.inr rfl)
      exact absurd hi List.not_mem_nil) h1
  have hpc'' : t'.regs.pc = t.regs.pc + UInt64.ofNat code.length := hpc'
  obtain ⟨i, hi1, hi2, hi3⟩ := hQ
  refine ⟨t', ⟨by rw [← hlen]; exact hM, by
      rw [← hlen]; exact hall.mono fun x hx => ⟨i, hi1, hi2, hx.trans hi3⟩⟩, ?_, h2, h3, h5, h6⟩
  rw [hpc'', encodeAll_length he, hlen, hpc]; rfl

/-- The entry of a frame of `W` words, which also puts the data region's address into `gp` with
the option `mb`. -/
theorem run_entryM {ω : Oracle} {mb : Bool} {lo N j' W cy : Nat} {ra p : UInt64}
    {ρ : Asm.Ref → Option UInt64} {t : State} (hra : t.regs.x Reg.ra = ra)
    (hsp : t.regs.x Reg.sp = Sel.wa lo (j' + fw W)) (hW : W < maxFrame)
    (hc : Sel.SeqAt (A := arch) t.mem ρ p ((calls k c mb).entry W)) (hpc : t.regs.pc = p)
    (hp : p % 4 = 0) (hjN : j' + fw W ≤ N) (hR : Sel.Region t.mem lo N) (hwx : t.mem.WxorX)
    (hh : t.world.halted = false) :
    ∃ t', Sel.Leg (A := arch) linux ω (Sel.SpFrom (A := arch) lo N j') t cy
        ((calls k c mb).entry W).length t' ∧
      t'.regs.pc = p + UInt64.ofNat (4 * ((calls k c mb).entry W).length) ∧
      t'.regs.x Reg.sp = Sel.wa lo j' ∧ Sel.word t'.mem lo (j' + W) = ra ∧
      t'.world = t.world ∧ Memory.Frame t.mem t'.mem ∧ Sel.LowSame lo t.mem t'.mem ∧
      Sel.Region t'.mem lo N ∧
      (∀ q, q < N → q ≠ j' + W → Sel.word t'.mem lo q = Sel.word t.mem lo q) ∧
      (∀ q, q ≠ Reg.sp → q ≠ gp → t'.regs.get q = t.regs.get q) ∧
      (mb = true → ∀ D, ρ (.sym Sel.memSym) = some D → t'.regs.get gp = D) := by
  cases mb with
  | false =>
    have e : (calls k c false).entry W = ops (entryIs W) := by simp [calls] <;> rfl
    rw [e] at hc ⊢
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      run_entryT (ω := ω) (cy := cy) hra hsp hW hc hpc hp hjN hR hh
    exact ⟨t', h1, by rw [h2]; rfl, h3, h4, h5, h6, h7, h8, h9, fun q hq _ => h10 q hq, nofun⟩
  | true =>
    have e : (calls k c true).entry W = ops (entryIs W) ++ symAddr gp Sel.memSym := by
      simp [calls] <;> rfl
    rw [e] at hc ⊢
    obtain ⟨hc₁, hc₂⟩ := Sel.seqAt_append asm_laws hc
    have h8 : Asm.seqSize arch (ops (entryIs W)) = 8 := (seqSize_eq (ops (entryIs W))).trans rfl
    rw [h8] at hc₂
    obtain ⟨ie, code, hr2, -, -⟩ := id hc₂
    obtain ⟨i₁, -, h₁, -, -⟩ := Asm.resolveAt_cons_inv hr2
    obtain ⟨D, -, hD, -, -⟩ := resolve_auipc h₁
    obtain ⟨t₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      run_entryT (ω := ω) (cy := cy) hra hsp hW hc₁ hpc hp hjN hR hh
    have hgt := fw_gt W
    have hc₂' : Sel.SeqAt (A := arch) t₁.mem ρ (p + 8) (symAddr gp Sel.memSym) := by
      obtain ⟨ins, cd, hr, he, hcd⟩ := hc₂
      exact ⟨ins, cd, hr, he, Sel.codeAt_frame hwx h6 _ _ hcd⟩
    obtain ⟨t₂, l2, hp2, hm2, hw2, hg2, ho2⟩ := leg_symAddr (ω := ω) (cy := cy + 2)
      (t := t₁) (by decide) (by decide) hc₂' hD h2
      (⟨j', Nat.le_refl _, by omega, h3⟩ : Sel.SpFrom (A := arch) lo N j' t₁) (h6.wxorx hwx)
      (by rw [h5]; exact hh) (by rw [h2]; exact aligned_add (k := 8) hp rfl)
    refine ⟨t₂, by show Sel.Leg (A := arch) linux ω _ t cy (2 + 2) t₂; exact h1.trans l2, ?_, ?_,
      by rw [hm2]; exact h4,
      hw2.trans h5, by rw [hm2]; exact h6, by rw [hm2]; exact h7, by rw [hm2]; exact h8,
      fun q hq hq' => by rw [hm2]; exact h9 q hq hq', fun q h1 h2 => (ho2 q h2).trans (h10 q h1),
      fun _ D' hD' => by rw [hg2]; rw [hD'] at hD; exact (Option.some.inj hD).symm⟩
    · rw [hp2, UInt64.add_assoc]; rfl
    · exact (get_x (r := t₂.regs) (q := Reg.sp) (by decide)).symm.trans
        ((ho2 _ (by decide)).trans ((get_x (by decide)).trans h3))

variable {mb : Sel.Flags} {P : Lin.Prog}

/-- RV64's call operations satisfy the call laws for `k ≤ 12` and `c ≤ 10`. -/
theorem calls_laws (hk : k ≤ 12 ∧ c ≤ 10) :
    (calls k c mb).Laws linux (conv k c mb) (selector k c mb (Live.of P) (farOf k c P mb)) P
      ((counts k c mb (Live.of P) (farOf k c P mb)).ins P) where
  sel_call _ _ _ _ _ _ := rfl
  sel_ret _ _ _ := rfl
  sel_entry _ := rfl
  cnt_call i pc fn g args d gf hgf := by
    simp only [counts, instrs, conv_k, conv_c, Sel.calleeFrame_eq hgf]
    simp only [Sel.CallOps.callIs, List.length_append, List.length_map, entryLen]
    have he : ∀ W, ((calls k c mb).entry W).length = 2 + (if mb.memBase then 2 else 0) := by
      intro W; rcases mb with ⟨_ | _, _⟩ <;> rfl
    rw [he, List.length_singleton]; omega
  cnt_ret i pc fn rl d hrl := by
    simp only [conv_k, conv_c] at hrl ⊢
    simp only [counts, instrs, Sel.CallOps.retBlock, hrl]
    simp [calls]
  retOff _ _ _ _ _ := by simp [conv, seqSize_eq, Sel.CallOps.callIs]
  phi_next _ := by simp [conv, φ, fsize_eq, FrameModel.words]
  ok_call h hag hle := ⟨hag, h.2.1, by
    have := h.2.2; have := fw_even (Sel.frameW k c ‹Nat›); simp only [conv] at hle ⊢; omega⟩
  ok_ret h haddr := ⟨haddr, h.2.1, by
    have := h.2.2; have := fw_even (Sel.frameW k c ‹Nat›); simp only [conv]; omega⟩
  ok_pc {t addr fc l b} haddr hpc := by
    show t.regs.pc % 4 = 0
    rw [show t.regs.pc = _ from hpc]
    exact aligned_add haddr (by rw [seqSize_eq]; have := labelOff_4 fc l; omega)
  kill_call g args d x h1 h2 := by
    simp only [conv_k, conv_c] at h1 h2
    simp [conv, Alloc.Classes.across, cls]; omega
  fnOk_ret fn h := (fnOk_iff.1 h).1.2
  tmpA_ld := show t4 ≠ 0 ∧ Wr t4 ∧ t4 ≠ t2 by decide
  tmpA_ne x hx := loc_ne hk hx (show Free t4 by decide)
  tmpR_ld := show t0 ≠ 0 ∧ Wr t0 ∧ t0 ≠ t2 by decide
  tmpR_st := trivial
  tmpR_ne x hx := loc_ne hk hx (show Free t0 by decide)
  resR_ld i hi := ⟨resR_ne_of hi (by decide), ⟨resR_ne_of hi (by decide), resR_ne_of hi (by decide)⟩,
    resR_ne_of hi (by decide)⟩
  resR_st _ _ := trivial
  resR_inj i i' hi hi' h := by
    have := congrArg BitVec.toNat
      (show (BitVec.ofNat 5 (10 + i) : Reg) = BitVec.ofNat 5 (10 + i') from h)
    rwa [resR_toNat hi, resR_toNat hi', Nat.add_left_cancel_iff] at this
  resR_tmp i hi := resR_ne_of (r := t0) hi (by decide)
  resR_ne i x hi hx := by
    simp only [conv_k] at hx
    refine resR_ne_of (r := loc k x) hi ?_
    rw [loc_toNat hk (by omega), ite_eq_left hx]
    split <;> (try split) <;> omega
  preg_st _ _ := trivial
  srcA_st _ := trivial
  cb_preg x hx := by
    show loc k x ∉ [t3]
    simpa using loc_ne hk hx (show Free t3 by decide)
  cb_r0 := show t0 ∉ [t3] by decide
  cb_tmpA := show t4 ∉ [t3] by decide
  straight_pre _ _ := straight1 ((plain_frameI ..).2 (by decide))
  straight_stC _ _ _ _ _ := straight1 (plain_sdw ..)
  straight_ldC _ _ _ _ hr := straight1 ((plain_ldw ..).2 hr.2.1)
  straight_ldF _ _ _ hr := straight1 ((plain_ldw ..).2 hr.2.1)
  straight_srcA _ o := straightC_all (plain_srcZ k c o)
  straight_resPre _ _ := by simp [calls]
  straight_stR _ _ _ _ _ := straight1 (plain_sdw ..)
  len_mv _ _ := Nat.le_refl _
  len_stR _ _ _ := Nat.le_refl _
  run_pre {ω lo N j' gf t} hok hsp hjN hR hh ha := by
    have hW : Sel.frameW k c gf.frame < maxFrame :=
      Nat.lt_of_le_of_lt (Sel.frameW_le k c gf.frame) (fnOk_iff.1 hok).1.1
    have htop := hR.top
    simp only [conv] at hsp hjN ⊢
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_preT (ω := ω) hW hsp (by omega) hh ha
    exact ⟨t', h1, h2, h3, h4, h5, ⟨h6, h4.trans hsp, hW⟩,
      fun y hy => h7 _ (loc_ne hk hy (show Free t3 by decide))⟩
  cbase_keep {lo j' W t t'} h hsp hkeep := by
    have e : Regs.get t' t3 = Regs.get t t3 := hkeep t3 (List.mem_singleton.2 rfl)
    exact ⟨((get_x (r := t') (by decide)).symm.trans (e.trans (get_x (by decide)))).trans h.1,
      hsp.trans h.2.1, h.2.2⟩
  rbase_keep {lo jc d t t'} h hsp _ := by
    show t'.x Reg.sp % 16 = 0; rw [show t'.x Reg.sp = t.x Reg.sp from hsp]; exact h
  run_stC {ω lo N j' W x r t} hB hx hjN hR hh ha _ := by
    obtain ⟨mem', hw, hR', hF', hv, hrest⟩ := Sel.writeWord_wa hR (show j' + x < N by omega)
      (t.regs.get r)
    obtain ⟨t', h1, hm, hw', hpc, hg⟩ := run_sdw (ω := ω) (r := r) (b := t3) (x := x)
      (by have := hB.2.2; unfold maxFrame at this; omega) hh ha
      (by rw [get_x (by decide), hB.1, wa_off]; exact hw)
    refine ⟨t', h1, hw', hm ▸ hF', hm ▸ Sel.writeWord_wa_low hR (by omega) hw, hm ▸ hR',
      fun q hq => ?_, hg Reg.sp, hpc, ⟨?_, (hg Reg.sp).trans hB.2.1, hB.2.2⟩, fun y _ => hg _⟩
    · rw [hm]
      split
      · subst q; exact hv
      · exact hrest q hq ‹_›
    · exact (get_x (r := t'.regs) (q := t3) (by decide)).symm.trans
        ((hg t3).trans ((get_x (by decide)).trans hB.1))
  run_ldC {ω lo N j' W x r t} hB hx hjN hR hh ha hr := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_ldw (ω := ω) (r := r) (b := t3) (x := x) hr.1
      (by have := hB.2.2; unfold maxFrame at this; omega) hh ha
      (by rw [get_x (by decide), hB.1, wa_off]; exact Sel.readWord_wa hR (by omega))
    exact ⟨t', h1, h2, h3, h6 _ (Ne.symm hr.2.1.1), h4, h5, h6⟩
  run_ldF {ω lo N j x r a fn t} hok hx hsp _ hjN hR hh ha hr := by
    have hsm := (fnOk_iff.1 hok).1.1
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_ldw (ω := ω) (r := r) (b := Reg.sp) (x := x) hr.1
      (by unfold maxFrame at hsm; omega) hh ha
      (by rw [← x_sp, show t.regs.x Reg.sp = _ from hsp, wa_off]; exact Sel.readWord_wa hR hjN)
    exact ⟨t', h1, h2, h3, h6 _ (Ne.symm hr.2.1.1), h4, h5, h6⟩
  run_ldI {ω r w t} hr hh ha := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_li (ω := ω) hr.1 w hh ha
    exact ⟨t', h1, h2, h3, h6 _ (Ne.symm hr.2.1.1), h4, h5, h6⟩
  run_srcA {ω AP σ lo N s m fn f a j t o} hM hok ho hR hw hsp hh ha hK :=
    run_srcZ hM (fnOk_iff.1 hok).1.1 ho hR hw hsp hh ha hK
  run_resPre {ω lo N jc d a fa t} _ _ hsp hokc hN hR _ ha := by
    have htop := hR.top
    simp only [conv_k, conv_c] at hN
    have := Sel.frameW_le k c fa.frame
    refine ⟨t, rfl, rfl, rfl, rfl, ha, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    show t.regs.x Reg.sp % 16 = 0
    rw [show t.regs.x Reg.sp = _ from hsp]; exact wa16 hokc.2.1 hokc.2.2
  run_stR {ω lo N jc d x r fa t} _ hok hB hsp hkx _ _ hx hN hR hh ha _ := by
    simp only [conv_k, conv_c] at hkx hN
    have hsm := (fnOk_iff.1 hok).1.1
    have hxW := Sel.slot_lt_frameW (k := k) (c := c) hx hkx
    obtain ⟨mem', hw, hR', hF', hv, hrest⟩ := Sel.writeWord_wa hR (show jc + x - c < N by omega)
      (t.regs.get r)
    obtain ⟨t', h1, hm, hw', hpc, hg⟩ := run_sdw (ω := ω) (r := r) (b := Reg.sp) (x := x - c)
      (by unfold maxFrame at hsm; omega) hh ha
      (by rw [← x_sp, show t.regs.x Reg.sp = _ from hsp, wa_off,
        show jc + (x - c) = jc + x - c by omega]; exact hw)
    refine ⟨t', h1, hw', hm ▸ hF', hm ▸ Sel.writeWord_wa_low hR (by omega) hw, hm ▸ hR',
      fun q hq => ?_, hg Reg.sp, hpc, ?_, hg⟩
    · rw [hm]
      split
      · subst q; exact hv
      · exact hrest q hq ‹_›
    · exact (congrArg (· % 16) (hg Reg.sp)).trans hB
  run_xfer {ω lo N j' W F g cy ag p ρ t} hB hc hag hpc hFW hjN hR _ hh ha := by
    simp only [conv_k, conv_c] at hFW
    simp only [conv, hFW] at hjN
    obtain ⟨t', L, h1, h2, h3, h4, h5⟩ := run_xferT (k := k) (c := c) (ω := ω) (cy := cy) hB.2.1 hc
      hag hpc hjN hh ha
    refine ⟨t', L, h1, ⟨by rw [h2, seqSize_eq]; rfl, (h5 Reg.sp (by decide)).trans hB.2.1, hB.2.2⟩,
      h4, by rw [h3]; exact Memory.Frame.refl _, Sel.LowSame.of_eq h3, h3 ▸ hR,
      fun q _ _ => by rw [h3], fun y hy => h5 _ (loc_ne hk hy (show Free Reg.ra by decide)),
      fun _ hB => regOk_of_gp (h5 gp (by decide)) hB⟩
  run_entry {ω lo N j' W F cy σ ra p ρ t} hra hc hρ hpc hfa _ hFW hjN hR hwx hh := by
    simp only [conv_k, conv_c] at hFW
    simp only [conv, hFW] at hjN
    obtain ⟨t', L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := run_entryM (ω := ω) (cy := cy)
      hra.1 hra.2.1 hra.2.2 hc hpc hfa hjN hR hwx hh
    exact ⟨t', L, by show t'.regs.pc = _; rw [h1, seqSize_eq], h2, h3, h4, h5, h6, h7, h8,
      fun y hy => h9 _ (loc_nesp hk hy) (loc_ne hk hy (by decide)),
      fun hm D hD => h10 hm D (by rw [hρ]; exact hD)⟩
  tail_ne _ := by simp [calls]
  run_tail {ω lo N j cy ra fn code t a} hok hsp _ hjN hra he hc _ hR hh ha hraOk := by
    have hal : ra % 4 = 0 := hraOk { t with regs := { t.regs with pc := ra } } rfl
    have hW : Sel.frameW k c fn.frame < maxFrame :=
      Nat.lt_of_le_of_lt (Sel.frameW_le k c fn.frame) (fnOk_iff.1 hok).1.1
    simp only [conv] at hjN hra he ⊢
    obtain ⟨t', L, h1, h2, h3, h4, h5⟩ := run_tailA (k := k) (c := c) (ω := ω) (cy := cy) hW hsp
      hjN hra hal he hc hR hh ha
    refine ⟨t', L, h1, h2, h3, h4, fun i hi => h5 _ (resR_ne_of hi (by decide))
      (resR_ne_of hi (by decide)), fun y hy => h5 _ (loc_ne hk (by omega) (by decide))
      (loc_ne hk (by omega) (by decide)), fun _ hB hm D hD => (h5 gp (by decide) (by decide)).trans (hB hm D hD)⟩

end Laws

end Millipede.RV64.Select
