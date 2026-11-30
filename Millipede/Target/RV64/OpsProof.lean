module

public import Millipede.Target.RV64.Reach
public import Millipede.Target.SelBr

@[expose] public section

/-!
# The RV64 selector's operations are lawful

This module gives the frame convention `conv k c mb` of the RV64 selector `selector k c mb` and
proves that the selector's operations `selOps k c mb` satisfy the shared laws of the frame-local blocks,
`Sel.Ops.Laws`, and of the `load` and `store` blocks, `Sel.Ops.MemLaws`. Location `x < k + c` is
the register `loc k x` and every other location is its frame word, read and written through
`sp` with a 12-bit offset. The frame of a function with `W` words takes `fw W` words, its caller's
frame starts `fw W` words above it, code addresses are multiples of 4 and `sp` is 16-aligned. Lin's
data region is at the address of `mp_mem` (`absData`).

Every instruction the operations emit, other than a branch, is plain: it is encodable, falls
through, is no `ecall` and writes neither `sp` nor `gp`, which the ABI reserves. `Plain` collects these conditions, and its
`@[simp]` lemmas for each instruction discharge the side conditions of a block by `simp`.
-/

namespace Millipede.RV64.Select

open Flat (Operand BinOp)
open Millipede.RegAlloc

/-- The RV64 frame convention with `k` preserved and `c` caller-saved register locations. -/
def conv (k c : Nat) (mb : Sel.Flags) : Sel.Conv arch where
  frameModel := frameModel.words k c
  next fn := fw (Sel.frameW k c fn.frame)
  last fn := fw (Sel.frameW k c fn.frame)
  retOff P i pc g args d :=
    if mb.abi then
      match P.funs[g]?, (abiOps k c mb).argLd k c 0 (Live.liveIn (Live.of P) g 0) (args.drop k) with
      | some gf, some al => 4 * (((abiOps k c mb).callOps c d gf.ret.length al).length + 1)
      | _, _ => 0
    else
    4 * ((calls k c mb).callIs k c g (Sel.calleeFrame P g) args (Live.callKeep (Live.of P) P i pc g d args)
      (Live.liveIn (Live.of P) g 0)).length
  dtop := 0
  ok a lo j := a % 4 = 0 ∧ lo % 16 = 0 ∧ j % 2 = 0
  fnAddr b := b % 4 = 0
  k := k
  reg := fun (r : Regs) x => r.get (loc k x)
  c := c
  kill := (cls k c).across
  lra := leafRa
  lra_call fn _ _ _ h := by simp [leafRa, Sel.hasCall_of_mem h]
  ra r := r.get Reg.ra
  absData := true
  next_ge _ := by unfold fw fsize; omega
  next_gt _ _ := by unfold fw fsize; omega
  last_ge _ := by unfold fw fsize; omega
  next_le _ := by simp only [FrameModel.words, frameModel, fw]; omega
  last_le _ := by simp only [FrameModel.words, frameModel, fw]; omega
  saves P g x := if mb.abi then Sel.abiSaves k P g x else decide (x < min k (Sel.calleeFrame P g))
  saves_lt P g x h := by
    split at h
    · exact Sel.abiSaves_lt h
    · exact of_decide_eq_true h
  save_lt P g x h := Sel.save_lt_of (by
    split at h
    · exact Sel.abiSaves_lt h
    · exact of_decide_eq_true h)

/-- Without the standard convention a call saves every register location below the callee's
frame size. -/
theorem conv_full {k c : Nat} {mb : Sel.Flags} (ha : mb.abi = false) : (conv k c mb).Full :=
  fun _ _ _ h1 h2 => by
    simp only [conv, ha, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    exact decide_eq_true (Nat.lt_min.2 ⟨h1, h2⟩)

@[simp] theorem conv_k (k c : Nat) (mb : Sel.Flags) : (conv k c mb).k = k := rfl
@[simp] theorem conv_c (k c : Nat) (mb : Sel.Flags) : (conv k c mb).c = c := rfl
@[simp] theorem conv_lra (k c : Nat) (mb : Sel.Flags) (fn : Lin.Fn) :
    (conv k c mb).lra fn = leafRa fn := rfl

@[simp] theorem conv_fw {k c : Nat} {mb : Sel.Flags} (fn : Lin.Fn) : (conv k c mb).fw fn = Sel.frameW k c fn.frame := rfl

@[simp] theorem conv_raW {k c : Nat} {mb : Sel.Flags} (fn : Lin.Fn) : (conv k c mb).raW fn = Sel.frameW k c fn.frame := rfl

@[simp] theorem conv_next {k c : Nat} {mb : Sel.Flags} (fn : Lin.Fn) : (conv k c mb).next fn = fw (Sel.frameW k c fn.frame) := rfl

/-! ## The registers of the locations -/

theorem loc_toNat {k c x : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (hx : x < k + c) :
    (loc k x).toNat = if x < k then (if x < 1 then 9 else if x < 11 then 17 + x else 8)
      else if x - k < 2 then 30 + (x - k) else if x - k < 6 then 12 + (x - k) else 4 + (x - k) := by
  unfold loc preg creg
  split <;> simp only [BitVec.toNat_ofNat] <;> split <;> (try split) <;> omega

/-- The registers that are no location's: `x0` to `x7`, `t3` and `t4`. -/
abbrev Free (r : Reg) : Prop := r.toNat < 8 ∨ r.toNat = 28 ∨ r.toNat = 29

theorem loc_ne {k c x : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (hx : x < k + c) {r : Reg} (hr : Free r) :
    loc k x ≠ r := fun h => by
  have := congrArg BitVec.toNat h; rw [loc_toNat hk hx] at this
  split at this <;> (try split at this) <;> (try split at this) <;> omega

theorem loc_inj {k c x y : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (hx : x < k + c) (hy : y < k + c)
    (h : loc k x = loc k y) : x = y := by
  have := congrArg BitVec.toNat h; rw [loc_toNat hk hx, loc_toNat hk hy] at this
  split at this <;> split at this <;> (try split at this) <;> (try split at this) <;>
    (try split at this) <;> (try split at this) <;> omega

theorem loc_ne0 {k c x : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (hx : x < k + c) : loc k x ≠ 0 :=
  loc_ne hk hx (by decide)

theorem loc_nesp {k c x : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (hx : x < k + c) : loc k x ≠ Reg.sp :=
  loc_ne hk hx (by decide)

/-! ## Plain instructions -/

/-- A register that plain code may write: neither `sp`, `gp` nor the return-address register
`ra`. -/
abbrev Wr (d : Reg) : Prop := d ≠ Reg.sp ∧ d ≠ gp ∧ d ≠ Reg.ra

/-- An instruction that is encodable, falls through, is no `ecall` and writes neither `sp`, `gp`
nor `ra`. -/
def Plain (i : Instr) : Prop :=
  i.valid = true ∧ i.branches = false ∧ i.isTrap = false ∧ Reg.sp ∉ i.writes ∧ gp ∉ i.writes ∧
    Reg.ra ∉ i.writes

theorem loc_wr {k c x : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (hx : x < k + c) : Wr (loc k x) :=
  ⟨loc_nesp hk hx, loc_ne hk hx (by decide), loc_ne hk hx (by decide)⟩

theorem sp_zw {d : Reg} : Reg.sp ∉ zw d ↔ d ≠ Reg.sp := by
  unfold zw; split
  · rename_i h; subst h; decide
  · simp only [List.mem_singleton]; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

theorem gp_zw {d : Reg} : gp ∉ zw d ↔ d ≠ gp := by
  unfold zw; split
  · rename_i h; subst h; decide
  · simp only [List.mem_singleton]; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

theorem ra_zw {d : Reg} : Reg.ra ∉ zw d ↔ d ≠ Reg.ra := by
  unfold zw; split
  · rename_i h; subst h; decide
  · simp only [List.mem_singleton]; exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

@[simp] theorem plain_opImm (o : ImmOp) (d s : Reg) (imm : BitVec 12) :
    Plain (.opImm o d s imm) ↔ Wr d := by
  simp [Plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, sp_zw, gp_zw, ra_zw]
@[simp] theorem plain_shImm (o : ShOp) (d s : Reg) (sh : BitVec 6) :
    Plain (.shImm o d s sh) ↔ Wr d := by
  simp [Plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, sp_zw, gp_zw, ra_zw]
@[simp] theorem plain_op (o : AluOp) (d s t : Reg) : Plain (.op o d s t) ↔ Wr d := by
  simp [Plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, sp_zw, gp_zw, ra_zw]
@[simp] theorem plain_mop (o : MulOp) (d s t : Reg) : Plain (.mop o d s t) ↔ Wr d := by
  simp [Plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, sp_zw, gp_zw, ra_zw]
@[simp] theorem plain_auipc (d : Reg) (imm : BitVec 20) : Plain (.auipc d imm) ↔ Wr d := by
  simp [Plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, sp_zw, gp_zw, ra_zw]
@[simp] theorem plain_load (w : Flat.Width) (d s : Reg) (imm : BitVec 12) :
    Plain (.load (width w) (unsig w) d s imm) ↔ Wr d := by
  cases w <;> simp [Plain, width, unsig, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, sp_zw, gp_zw, ra_zw]
@[simp] theorem plain_ld (d s : Reg) (imm : BitVec 12) : Plain (.load .d false d s imm) ↔ Wr d := by
  simp [Plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, sp_zw, gp_zw, ra_zw]
@[simp] theorem plain_store (wd : Width) (t s : Reg) (imm : BitVec 12) : Plain (.store wd t s imm) := by
  simp [Plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes]

@[simp] theorem plain_addi (d s : Reg) (imm : BitVec 12) : Plain (addi d s imm) ↔ Wr d :=
  plain_opImm ..
@[simp] theorem plain_mv (d s : Reg) : Plain (mv d s) ↔ Wr d := plain_opImm ..
@[simp] theorem plain_ldw (r b : Reg) (x : Nat) : Plain (ldw r b x) ↔ Wr r := plain_ld ..
@[simp] theorem plain_sdw (r b : Reg) (x : Nat) : Plain (sdw r b x) := plain_store ..

@[simp] theorem t0_ne_sp : t0 ≠ Reg.sp := by decide
@[simp] theorem t1_ne_sp : t1 ≠ Reg.sp := by decide
@[simp] theorem t2_ne_sp : t2 ≠ Reg.sp := by decide
@[simp] theorem t3_ne_sp : t3 ≠ Reg.sp := by decide
@[simp] theorem ra_ne_sp : Reg.ra ≠ Reg.sp := by decide
@[simp] theorem t0_ne_gp : t0 ≠ gp := by decide
@[simp] theorem t1_ne_gp : t1 ≠ gp := by decide
@[simp] theorem t2_ne_gp : t2 ≠ gp := by decide
@[simp] theorem t3_ne_gp : t3 ≠ gp := by decide
@[simp] theorem t4_ne_gp : t4 ≠ gp := by decide
@[simp] theorem ra_ne_gp : Reg.ra ≠ gp := by decide
@[simp] theorem t0_ne_ra : t0 ≠ Reg.ra := by decide
@[simp] theorem t1_ne_ra : t1 ≠ Reg.ra := by decide
@[simp] theorem t2_ne_ra : t2 ≠ Reg.ra := by decide
@[simp] theorem t3_ne_ra : t3 ≠ Reg.ra := by decide
@[simp] theorem t4_ne_ra : t4 ≠ Reg.ra := by decide
@[simp] theorem sp_ne_gp : Reg.sp ≠ gp := by decide
@[simp] theorem gp_ne_zero : gp ≠ 0 := by decide

theorem plain_liRounds {d : Reg} (hd : Wr d) (w : UInt64) :
    ∀ n, ∀ i ∈ liRounds d w n, Plain i
  | 0 => by simp [liRounds]
  | n + 1 => by
    simp only [liRounds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro i (hi | rfl | rfl)
    · exact plain_liRounds hd w n i hi
    · simpa using hd
    · simpa using hd

theorem plain_li {d : Reg} (hd : Wr d) (w : UInt64) : ∀ i ∈ li d w, Plain i := by
  unfold li; split
  · simpa using hd
  · simp only [List.mem_cons]
    rintro i (rfl | hi)
    · simpa using hd
    · exact plain_liRounds hd w 5 i hi

theorem plain_binR {d : Reg} (hd : Wr d) (n m : Reg) (op : BinOp) :
    ∀ i ∈ binR d n m op, Plain i := by
  cases op <;> simp [binR, Wr, hd.1, hd.2.1, hd.2.2]

theorem ilen_valid {i : Instr} (hv : i.valid = true) : Sel.ilen (A := arch) i = 4 := by
  simp [Sel.ilen, arch, Asm.wordArch, W, isa, hv, bytes_length]

/-- An encodable instruction that falls through, is no `ecall` and does not write `sp` is
straight. -/
theorem straight_basic {oracle : Oracle} {i : Instr} (hv : i.valid = true) (hb : i.branches = false)
    (ht : i.isTrap = false) (hs : Reg.sp ∉ i.writes) : Sel.Straight (A := arch) linux oracle i := fun s s' h => by
  rw [ilen_valid hv] at h ⊢
  exact ⟨exec_pc (n := 4) hb h, exec_x (n := 4) ht h Reg.sp hs⟩

/-- A plain instruction is straight, which is all the convention asks of it. -/
theorem straightC {k c : Nat} {mb : Sel.Flags} {oracle : Oracle} {i : Instr} (hp : Plain i) :
    Sel.StraightC (conv k c mb) linux oracle i :=
  ⟨straight_basic hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1, fun _ _ _ _ _ => trivial, fun s s' h => by
    rw [ilen_valid hp.1] at h
    show s'.regs.get Reg.ra = s.regs.get Reg.ra
    simp only [Regs.get]; rw [exec_x (n := 4) hp.2.2.1 h _ hp.2.2.2.2.2]⟩

theorem straightC_all {k c : Nat} {mb : Sel.Flags} {oracle : Oracle} {is : List Instr}
    (h : ∀ i ∈ is, Plain i) : ∀ i ∈ is, Sel.StraightC (conv k c mb) linux oracle i :=
  fun i hi => straightC (h i hi)

/-! ## Runs of straight code -/

section Run
variable {oracle : Oracle}

theorem x_sp (r : Regs) : r.x Reg.sp = r.get Reg.sp := rfl

theorem goto_get (t : State) (r : Regs) (a : UInt64) (q : Reg) : (t.goto r a).regs.get q = r.get q := rfl

theorem runIs_one {i : Instr} {t t' : State} (hh : t.world.halted = false)
    (he : ∀ n, exec (linux.trap oracle) i n t = some t') : Sel.runIs (A := arch) linux oracle [i] t = some t' := by
  rw [Sel.runIs_cons (A := arch) linux hh (he (Sel.ilen (A := arch) i))]; rfl

/-- Code that only computes into registers runs to the registers of `aluRun`, keeps memory, the
world and every register `aluRun` keeps, and ends aligned. -/
theorem run_alu {is : List Instr} {t : State} {r' : Regs} (h : aluRun is t.regs = some r')
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0) :
    ∃ t', Sel.runIs (A := arch) linux oracle is t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.pc % 4 = 0 ∧ ∀ q, t'.regs.get q = r'.get q :=
  ⟨_, runIs_aluRun h hh ha, rfl, rfl, by
    simpa [State.goto] using aligned_add (k := 4 * is.length) ha (by omega), fun _ => rfl⟩

/-- `li d w` loads `w` into `d`. -/
theorem run_li {d : Reg} (hd : d ≠ 0) (w : UInt64) {t : State} (hh : t.world.halted = false)
    (ha : t.regs.pc % 4 = 0) :
    ∃ t', Sel.runIs (A := arch) linux oracle (li d w) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.pc % 4 = 0 ∧ t'.regs.get d = w ∧ ∀ q, q ≠ d → t'.regs.get q = t.regs.get q := by
  obtain ⟨r', h1, h2, h3⟩ := li_val hd w t.regs
  obtain ⟨t', e, hm, hw, hp, hg⟩ := run_alu (oracle := oracle) h1 hh ha
  exact ⟨t', e, hm, hw, hp, (hg d).trans h2, fun q hq => (hg q).trans (h3 q hq)⟩

/-- `mv d s` copies `s` into `d`. -/
theorem run_mv {d s : Reg} (hd : d ≠ 0) {t : State} (hh : t.world.halted = false)
    (ha : t.regs.pc % 4 = 0) :
    ∃ t', Sel.runIs (A := arch) linux oracle [mv d s] t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.pc % 4 = 0 ∧ t'.regs.get d = t.regs.get s ∧ ∀ q, q ≠ d → t'.regs.get q = t.regs.get q := by
  obtain ⟨t', e, hm, hw, hp, hg⟩ := run_alu (oracle := oracle) (is := [mv d s]) (r' := t.regs.set d (t.regs.get s))
    (by simp [aluRun, mv, addi, Instr.alu, ImmOp.alu, AluOp.eval, sext_small (v := 0) (by decide)]) hh ha
  exact ⟨t', e, hm, hw, hp, by rw [hg]; exact get_set_eq hd rfl, fun q hq => by rw [hg]; exact get_set_ne hq⟩

theorem sext_wo {x : Nat} (hx : x < 256) : sext (wo x) = UInt64.ofNat (8 * x) := sext_small (by omega)

/-- `ld r, 8x(b)`. -/
theorem exec_ldw {trap : State → Option State} {n : Nat} {t : State} {r b : Reg} {x : Nat}
    {v : UInt64} (hx : x < 256) (ha : t.regs.pc % 4 = 0)
    (hrd : t.mem.readWord (t.regs.get b + UInt64.ofNat (8 * x)) 8 = some v) :
    exec trap (ldw r b x) n t = some (t.goto (t.regs.set r v) (t.regs.pc + 4)) := by
  simp only [exec, ldw, ha, sext_wo hx, Width.bytes, hrd]; rfl

/-- `sd r, 8x(b)`. -/
theorem exec_sdw {trap : State → Option State} {n : Nat} {t : State} {r b : Reg} {x : Nat}
    {mem' : Memory} (hx : x < 256) (ha : t.regs.pc % 4 = 0)
    (hw : t.mem.writeWord (t.regs.get b + UInt64.ofNat (8 * x)) 8 (t.regs.get r) = some mem') :
    exec trap (sdw r b x) n t = some { t.goto t.regs (t.regs.pc + 4) with mem := mem' } := by
  simp only [exec, sdw, ha, sext_wo hx, Width.bytes, hw]; rfl

theorem pc4 {t : State} (ha : t.regs.pc % 4 = 0) : (t.regs.pc + 4) % 4 = 0 := aligned_add (k := 4) ha rfl

/-- Loading the word at `b + 8x` into `r`. -/
theorem run_ldw {t : State} {r b : Reg} {x : Nat} {v : UInt64} (hr : r ≠ 0) (hx : x < 256)
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0)
    (hrd : t.mem.readWord (t.regs.get b + UInt64.ofNat (8 * x)) 8 = some v) :
    ∃ t', Sel.runIs (A := arch) linux oracle [ldw r b x] t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.pc % 4 = 0 ∧ t'.regs.get r = v ∧ ∀ q, q ≠ r → t'.regs.get q = t.regs.get q :=
  ⟨_, runIs_one hh fun _ => exec_ldw hx ha hrd, rfl, rfl, by simpa [State.goto] using pc4 ha,
    get_set_eq hr rfl, fun _ hq => get_set_ne hq⟩

/-- Storing `r` to the word at `b + 8x`. -/
theorem run_sdw {t : State} {r b : Reg} {x : Nat} {mem' : Memory} (hx : x < 256)
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0)
    (hw : t.mem.writeWord (t.regs.get b + UInt64.ofNat (8 * x)) 8 (t.regs.get r) = some mem') :
    ∃ t', Sel.runIs (A := arch) linux oracle [sdw r b x] t = some t' ∧ t'.mem = mem' ∧
      t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧ ∀ q, t'.regs.get q = t.regs.get q :=
  ⟨_, runIs_one hh fun _ => exec_sdw hx ha hw, rfl, rfl, by simpa [State.goto] using pc4 ha,
    fun _ => rfl⟩

end Run

end Millipede.RV64.Select
