module

public import Millipede.Target.RV64.OpsProof

@[expose] public section

/-!
# The laws of the RV64 selector's operations

`selOps_laws` proves `Sel.Ops.Laws` and `selOps_memLaws` proves `Sel.Ops.MemLaws` for the RV64
selector at the convention `conv k c mb`, for `k ≤ 12` preserved and `c ≤ 10` caller-saved
register locations. An operand in a register location is used in place, an operand in a frame slot
is loaded from `sp` with a 12-bit offset, and an immediate is built by `li`. The address of a
symbol is `auipc` and `addi`, which `ops_run_sym` runs. A data access of `a + off` uses the
shared index code at `ixOff off` and adds the rest of `off` as its displacement.
-/

namespace Millipede.RV64.Select

open Flat (Operand BinOp)
open Millipede.RegAlloc

/-! ## Symbolic code -/

theorem seqSize_eq : ∀ (xs : List arch.SInstr), Asm.seqSize arch xs = 4 * xs.length
  | [] => rfl
  | _ :: xs => by simp only [Asm.seqSize, seqSize_eq xs, List.length_cons]; show 4 + _ = _; omega

theorem blocksOff_4 : ∀ (bs : List (List arch.SInstr)) (l : Nat), Asm.blocksOff arch bs l % 4 = 0
  | _, 0 => by simp [Asm.blocksOff]
  | [], _ + 1 => by simp [Asm.blocksOff]
  | b :: bs, l + 1 => by simp only [Asm.blocksOff, seqSize_eq]; have := blocksOff_4 bs l; omega

theorem labelOff_4 (f : Asm.Fn arch) (l : Nat) : f.labelOff l % 4 = 0 := by
  simp only [Asm.Fn.labelOff, seqSize_eq]; have := blocksOff_4 f.blocks l; omega

theorem resolveAt_ops {refAddr : Asm.Ref → Option UInt64} :
    ∀ (is : List Instr) (a : UInt64), Asm.resolveAt arch refAddr a (ops is) = some is :=
  Sel.resolveAt_map (A := arch) (op := .op) fun _ _ => rfl

theorem resolveAt_ops_inv {refAddr : Asm.Ref → Option UInt64} {is ins : List Instr} {a : UInt64}
    (h : Asm.resolveAt arch refAddr a (ops is) = some ins) : ins = is := by
  rw [resolveAt_ops] at h; exact (Option.some.inj h).symm

/-- A block that starts with plain instructions resolves to them, then the rest. -/
theorem resolveAt_ops_append {refAddr : Asm.Ref → Option UInt64} {L : List Instr} {rest : List SI}
    {p : UInt64} {is : List Instr} (h : Asm.resolveAt arch refAddr p (ops L ++ rest) = some is) :
    ∃ is', is = L ++ is' ∧ Asm.resolveAt arch refAddr (p + UInt64.ofNat (4 * L.length)) rest = some is' := by
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ := Sel.resolveAt_append _ _ _ _ h
  obtain rfl := resolveAt_ops_inv h₁
  refine ⟨i₂, rfl, ?_⟩
  rwa [show Asm.seqSize arch (ops i₁) = 4 * i₁.length from (seqSize_eq _).trans (congrArg (4 * ·) (List.length_map ..))] at h₂

theorem encodeAll_length : ∀ {is : List Instr} {code : List UInt8},
    Asm.encodeAll isa is = some code → code.length = 4 * is.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    obtain ⟨e, es, he, hes, rfl⟩ := Asm.encodeAll_cons_inv h
    obtain ⟨-, rfl⟩ := isa_encode he
    rw [List.length_append, bytes_length, encodeAll_length hes, List.length_cons]; omega

section Run
variable {oracle : Oracle}

/-- `auipc r, hi; addi r, r, lo` puts `pc + upper hi + lo` into `r`. -/
theorem run_auipc_addi {r : Reg} (hr : r ≠ 0) (hi : BitVec 20) (lo : BitVec 12) {t : State}
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0) :
    ∃ t', Sel.runIs (A := arch) linux oracle [.auipc r hi, .opImm .addi r r lo] t = some t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧
      t'.regs.get r = t.regs.pc + upper hi + sext lo ∧ ∀ q, q ≠ r → t'.regs.get q = t.regs.get q := by
  have e1 : ∀ n, exec (linux.trap oracle) (.auipc r hi) n t =
      some (t.goto (t.regs.set r (t.regs.pc + upper hi)) (t.regs.pc + 4)) := fun n => by
    simp only [exec, ha]; rfl
  have ha1 : (t.regs.pc + 4) % 4 = 0 := pc4 ha
  let t₁ := t.goto (t.regs.set r (t.regs.pc + upper hi)) (t.regs.pc + 4)
  refine ⟨t₁.goto (t₁.regs.set r (t₁.regs.get r + sext lo)) (t₁.regs.pc + 4), ?_, rfl, rfl, ?_, ?_,
    fun q hq => ?_⟩
  · rw [Sel.runIs_cons (A := arch) linux (i := (Instr.auipc r hi : Instr)) hh (e1 (Sel.ilen (A := arch) (Instr.auipc r hi)))]
    exact runIs_one hh fun n => by simp only [exec, State.goto, Regs.set_pc, ha1]; rfl
  · simp only [State.goto, Regs.set_pc]; exact aligned_add (k := 4) ha1 rfl
  · simp only [t₁, goto_get]; rw [get_set_eq hr rfl, get_set_eq hr rfl]
  · simp only [t₁, goto_get]; rw [get_set_ne hq, goto_get, get_set_ne hq]

/-- `auipc d, hi; addi d, d, lo` of a symbol, resolved after the plain instructions `xs`, puts the
symbol's address into `d`. -/
theorem ops_run_sym {refAddr : Asm.Ref → Option UInt64} {p Dd : UInt64} {ds : String} {r : Reg}
    {xs ys is : List Instr} (hr : r ≠ 0) (hD : refAddr (.sym ds) = some Dd)
    (h : Asm.resolveAt arch refAddr p (ops xs ++ symAddr r ds ++ ops ys) = some is) :
    ∃ pre, is = xs ++ pre ++ ys ∧ pre.length = 2 ∧
      (∃ hi lo, pre = [.auipc r hi, .opImm .addi r r lo]) ∧
      ∀ (cx : List UInt8) (t : State), Asm.encodeAll isa xs = some cx →
        t.regs.pc = p + UInt64.ofNat cx.length → t.world.halted = false → t.regs.pc % 4 = 0 →
        ∃ t', Sel.runIs (A := arch) linux oracle pre t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
          t'.regs.pc % 4 = 0 ∧ t'.regs.get r = Dd ∧ ∀ q, q ≠ r → t'.regs.get q = t.regs.get q := by
  rw [List.append_assoc] at h
  obtain ⟨is₁, rfl, h₁⟩ := resolveAt_ops_append h
  obtain ⟨i₁, is₂, h₂, h₃, rfl⟩ := Asm.resolveAt_cons_inv h₁
  obtain ⟨i₂, is₃, h₄, h₅, rfl⟩ := Asm.resolveAt_cons_inv h₃
  obtain ⟨T, v, hT, hv, e1⟩ := resolve_auipc h₂
  obtain ⟨T', hT', e2⟩ := resolve_addi h₄
  rw [hD] at hT hT'; cases hT; cases hT'
  obtain rfl := resolveAt_ops_inv h₅
  refine ⟨[(i₁ : Instr), (i₂ : Instr)], ?_, rfl, ?_, fun cx t hcx hpc hh ha => ?_⟩
  · exact (List.append_assoc xs [i₁, i₂] is₃).symm
  · subst e1 e2; exact ⟨_, _, rfl⟩
  subst e1 e2
  rw [encodeAll_length hcx] at hpc
  obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_auipc_addi (oracle := oracle) hr (BitVec.ofNat 20 v)
    (BitVec.ofNat 12 (((Dd.toNat : Int) - (p + UInt64.ofNat (4 * xs.length) + 4).toNat + 4) % 4096).toNat) hh ha
  exact ⟨t', h1, h2, h3, h4, by rw [h5, hpc]; exact hiLo_reach hv, h6⟩

end Run

/-! ## The relation at `conv k c` -/

section Match
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}
  {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}

theorem match_pc4 (hM : Sel.MatchAt (conv k c mb) P AP symTab lo N s m fn f a j) : m.regs.pc % 4 = 0 := by
  have h : m.regs.pc = _ := hM.rip
  rw [h]; exact aligned_add hM.ok.1 (labelOff_4 f s.pc)

theorem wa_off (lo j x : Nat) : Sel.wa lo j + UInt64.ofNat (8 * x) = Sel.wa lo (j + x) := by
  rw [Sel.wa_add]; unfold Sel.wa; congr 1; omega

/-- A slot of the running frame, read through `sp` in a state with the memory and `sp` of a related
state. -/
theorem read_slot (hM : Sel.MatchAt (conv k c mb) P AP symTab lo N s m fn f a j) {t : State}
    (htm : t.mem = m.mem) (hsp : t.regs.get Reg.sp = m.regs.get Reg.sp) {y : Nat}
    (hy : y < fn.frame) (hky : k + c ≤ y) :
    t.mem.readWord (t.regs.get Reg.sp + UInt64.ofNat (8 * (y - c))) 8 = some (s.frame y) := by
  have hv := hM.locs y hy
  simp only [conv_k, conv_c, show ¬ y < k + c by omega, ite_false] at hv
  have hroom := hM.room
  have := Sel.slot_lt_frameW hy hky
  rw [hsp, ← x_sp, show m.regs.x Reg.sp = Sel.wa lo j from hM.sp, wa_off, htm,
    Sel.readWord_wa hM.region (by simp only [conv_k, conv_c, conv_fw] at hroom; omega),
    show j + (y - c) = j + y - c by omega, hv]

end Match

/-! ## Operands -/

theorem fnOk_iff {k c : Nat} {mb : Sel.Flags} {lvo : Option LiveSets} {far : Bool} {Ps : Lin.Prog} {fn : Lin.Fn} :
    (selector k c mb lvo far Ps).fnOk fn = true ↔
      (fn.frame < maxFrame ∧ fn.ret.length ≤ 8) ∧ (k ≤ 12 ∧ c ≤ 10) ∧ (c = 0 ∨ fn.ret.length ≤ 4) := by
  simp [selector, fnOk, and_assoc]

section Operands
variable {oracle : Oracle} {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {AP : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : State} {fn : Lin.Fn}
  {f : Asm.Fn arch} {a : UInt64} {j : Nat}

/-- What an operand fetch needs of a state `t` inside the block of a related state `m`. -/
structure Fetch (m t : State) : Prop where
  mem : t.mem = m.mem
  sp : t.regs.get Reg.sp = m.regs.get Reg.sp
  halted : t.world.halted = false
  pc : t.regs.pc % 4 = 0

theorem reg_of_keep (hM : Sel.MatchAt (conv k c mb) P AP symTab lo N s m fn f a j)
    {t : State} {y : Nat} (hy : y < fn.frame) (hyk : y < k + c)
    (h : t.regs.get (loc k y) = m.regs.get (loc k y)) : t.regs.get (loc k y) = s.frame y := by
  rw [h]
  have := hM.locs y hy; simp only [conv_k, conv_c, hyk, ite_true] at this; exact this

/-- Loading a slot that is not a register location, or an immediate. -/
theorem run_ldIs (hM : Sel.MatchAt (conv k c mb) P AP symTab lo N s m fn f a j) (hsm : fn.frame < maxFrame)
    {t : State} (hF : Fetch m t) {r : Reg} (hr : r ≠ 0) {o : Operand}
    (ho : Lin.OpsBelow [o] fn.frame) (hslot : ∀ y, o = .slot y → k + c ≤ y) :
    ∃ t', Sel.runIs (A := arch) linux oracle (ldIs c r o) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.get r = o.eval s.frame ∧
      ∀ q, q ≠ r → t'.regs.get q = t.regs.get q := by
  cases o with
  | imm w => exact run_li hr w hF.halted hF.pc
  | slot y =>
    have hy : y < fn.frame := ho y List.mem_cons_self
    exact run_ldw hr (by unfold maxFrame at hsm; omega) hF.halted hF.pc
      (read_slot hM hF.mem hF.sp hy (hslot y rfl))

/-- `ldTo` loads an operand into `r`, by a copy or nothing for a register location. -/
theorem run_ldTo (hM : Sel.MatchAt (conv k c mb) P AP symTab lo N s m fn f a j)
    (hsm : fn.frame < maxFrame) {t : State} (hF : Fetch m t) {r : Reg} (hr : r ≠ 0)
    {o : Operand} (ho : Lin.OpsBelow [o] fn.frame)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.get (loc k y) = m.regs.get (loc k y)) :
    ∃ t', Sel.runIs (A := arch) linux oracle (ldTo k c r o) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.get r = o.eval s.frame ∧
      ∀ q, q ≠ r → t'.regs.get q = t.regs.get q := by
  by_cases hreg : ∃ y, o = .slot y ∧ y < k + c
  · obtain ⟨y, rfl, hyk⟩ := hreg
    have hy : y < fn.frame := ho y List.mem_cons_self
    by_cases he : loc k y = r
    · have e : ldTo k c r (.slot y) = [] := by simp [ldTo, hyk, he]
      rw [e]
      exact ⟨t, rfl, rfl, rfl, hF.pc, by rw [← he, reg_of_keep hM hy hyk (hK y rfl hyk)]; rfl,
        fun _ _ => rfl⟩
    · have e : ldTo k c r (.slot y) = [mv r (loc k y)] := by simp [ldTo, hyk, he]
      rw [e]
      obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_mv (oracle := oracle) (s := loc k y) hr hF.halted hF.pc
      exact ⟨t', h1, h2, h3, h4, by rw [h5, reg_of_keep hM hy hyk (hK y rfl hyk)]; rfl, h6⟩
  · have e : ldTo k c r o = ldIs c r o := by
      cases o with
      | imm w => rfl
      | slot y => simp only [ldTo]; rw [ite_eq_right fun h => hreg ⟨y, rfl, h⟩]
    rw [e]
    exact run_ldIs hM hsm hF hr ho fun y hy => by
      subst hy; exact Nat.le_of_not_lt fun h => hreg ⟨y, rfl, h⟩

/-- `src` puts an operand into some register, with no code for a register location. -/
theorem run_src (hM : Sel.MatchAt (conv k c mb) P AP symTab lo N s m fn f a j)
    (hsm : fn.frame < maxFrame) {t : State} (hF : Fetch m t) {r : Reg} (hr : r ≠ 0)
    {o : Operand} (ho : Lin.OpsBelow [o] fn.frame)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.get (loc k y) = m.regs.get (loc k y)) :
    ∃ t', Sel.runIs (A := arch) linux oracle (src k c r o).1 t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.get (src k c r o).2 = o.eval s.frame ∧
      ∀ q, q ≠ r → t'.regs.get q = t.regs.get q := by
  by_cases hreg : ∃ y, o = .slot y ∧ y < k + c
  · obtain ⟨y, rfl, hyk⟩ := hreg
    have e : src k c r (.slot y) = ([], loc k y) := by simp [src, hyk]
    rw [e]
    exact ⟨t, rfl, rfl, rfl, hF.pc, reg_of_keep hM (ho y List.mem_cons_self) hyk (hK y rfl hyk),
      fun _ _ => rfl⟩
  · have e : src k c r o = (ldIs c r o, r) := by
      cases o with
      | imm w => rfl
      | slot y => simp only [src]; rw [ite_eq_right fun h => hreg ⟨y, rfl, h⟩]
    rw [e]
    exact run_ldIs hM hsm hF hr ho fun y hy => by
      subst hy; exact Nat.le_of_not_lt fun h => hreg ⟨y, rfl, h⟩

end Operands

/-! ## The blocks as `Sel.Ops` blocks -/

section Blocks
variable {mb : Sel.Flags} {lvo : Option LiveSets} {far : Bool} {Ps : Lin.Prog}

theorem binOps_eq (k c : Nat) (op : BinOp) (d n : Reg) (o : Operand) :
    (selOps k c mb).binOps op d n o = binOps k c op d n o := by
  cases o <;> rfl

theorem sel_mov (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (x : Nat) (o : Operand) :
    (selector k c mb lvo far Ps).instr P i pc fn (.mov x o) =
      .ok (((selOps k c mb).movIs (k + c) x o).map (selOps k c mb).op, []) := by
  show selInstr k c mb lvo far P i pc fn (.mov x o) = Except.ok (ops ((selOps k c mb).movIs (k + c) x o), [])
  by_cases hx : x < k + c <;> by_cases ho : o = .slot x <;>
    simp [selInstr, Sel.Ops.movIs, selOps, hx, ho, ops] <;>
    first | rfl | exact (List.map_append ..).symm

theorem sel_bin (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (op : BinOp) (x : Nat)
    (a b : Operand) : (selector k c mb lvo far Ps).instr P i pc fn (.bin op x a b) =
      .ok (((selOps k c mb).binIs (k + c) op x a b).map (selOps k c mb).op, []) := by
  simp only [Sel.Ops.binIs, binOps_eq]
  show selInstr k c mb lvo far P i pc fn (.bin op x a b) = Except.ok (ops ((src k c t0 a).1 ++
    binOps k c op (dreg k c x t0) (src k c t0 a).2 b ++
    (if x < k + c then [] else stTo k c x (dreg k c x t0))), [])
  simp only [selInstr]
  cases src k c t0 a
  by_cases hx : x < k + c <;> simp [hx, fin, dreg]

theorem memAt_eq (k c : Nat) (mb : Bool) (a : Operand) (off : UInt64) :
    (selOps k c mb).memAt true a off = memAddr k c a off := by
  simp only [Sel.Ops.memAt, ite_true, Sel.Ops.memPre]; rfl

theorem memX_eq (k c : Nat) (a : Operand) (off : UInt64) :
    (selOps k c false).memX a off = (selOps k c false).memAt true a off := by
  rw [memAt_eq]; rfl

theorem memAt_length (k c : Nat) (a : Operand) (off : UInt64) :
    ((selOps k c mb).memAt true a off).length = (selOps k c mb).memLenAt true a off := by
  simp [Sel.Ops.memAt, Sel.Ops.memLenAt]

theorem sel_load (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (w : Flat.Width) (x : Nat)
    (a : Operand) (off : UInt64) : (selector k c mb lvo far Ps).instr P i pc fn (.load w x a off) =
      .ok ((selOps k c mb).memX a off ++ ((selOps k c mb).loadIs (k + c) w x a off).map (selOps k c mb).op, []) := by
  show selInstr k c mb lvo far P i pc fn (.load w x a off) = Except.ok (memX k c mb a off ++
    ops ([.load (width w) (unsig w) (dreg k c x t0) (memB k c mb a off) (memD k c mb a off)] ++
      (if x < k + c then [] else stTo k c x (dreg k c x t0))), [])
  by_cases hx : x < k + c <;> simp [selInstr, hx, dreg, fin, ops]

theorem sel_store (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (w : Flat.Width)
    (a : Operand) (off : UInt64) (b : Operand) : (selector k c mb lvo far Ps).instr P i pc fn (.store w a off b) =
      .ok ((selOps k c mb).memX a off ++ ((selOps k c mb).storeIs w a off b).map (selOps k c mb).op, []) := by
  have e : (selOps k c mb).storeIs w a off b = storeOps k c mb w a off b := by cases b <;> rfl
  rw [e]; rfl

theorem cnt_mov (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (x : Nat) (o : Operand) :
    instrs k c mb lvo far P 0 0 fn (.mov x o) = ((selOps k c mb).movIs (k + c) x o).length := by
  have h := sel_mov (lvo := none) (far := far) (mb := mb) (Ps := default) k c P 0 0 fn x o
  simp only [selector] at h
  simp only [instrs, h]; exact List.length_map ..

theorem sel_base (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (x : Nat) :
    (selector k c mb lvo far Ps).instr P i pc fn (.base x) =
      .ok ((selOps k c mb).baseAbs (k + c) x, []) := by
  show selInstr k c mb lvo far P i pc fn (.base x) = _
  by_cases hx : x < k + c <;>
    simp [selInstr, Sel.Ops.baseAbs, Sel.Ops.dst, Sel.Ops.fin, selOps, hx, ops, dreg, fin, stTo] <;> rfl

theorem cnt_base (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (x : Nat) :
    instrs k c mb lvo far P 0 0 fn (.base x) = (selOps k c mb).symLen +
      ((selOps k c mb).fin (k + c) x ((selOps k c mb).dst (k + c) x)).length := by
  have h := sel_base (lvo := none) (far := far) (mb := mb) (Ps := default) k c P 0 0 fn x
  simp only [selector] at h
  simp only [instrs, h, Sel.Ops.baseAbs]; erw [List.length_append, List.length_map]; rfl

theorem cnt_bin (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (op : BinOp) (x : Nat) (a b : Operand) :
    instrs k c mb lvo far P 0 0 fn (.bin op x a b) = ((selOps k c mb).binIs (k + c) op x a b).length := by
  have h := sel_bin (lvo := none) (far := far) (mb := mb) (Ps := default) k c P 0 0 fn op x a b
  simp only [selector] at h
  simp only [instrs, h]; exact List.length_map ..

theorem cnt_load (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (w : Flat.Width) (x : Nat) (a : Operand)
    (off : UInt64) : instrs k c mb lvo far P 0 0 fn (.load w x a off) =
      (selOps k c mb).memXLen a off + ((selOps k c mb).loadIs (k + c) w x a off).length := by
  have h := sel_load (lvo := none) (far := far) (mb := mb) (Ps := default) k c P 0 0 fn w x a off
  simp only [selector] at h
  simp only [instrs, h]
  exact (List.length_append (as := (selOps k c mb).memX a off)).trans (by rw [List.length_map]; rfl)

theorem cnt_store (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (w : Flat.Width) (a : Operand)
    (off : UInt64) (b : Operand) : instrs k c mb lvo far P 0 0 fn (.store w a off b) =
      (selOps k c mb).memXLen a off + ((selOps k c mb).storeIs w a off b).length := by
  have h := sel_store (lvo := none) (far := far) (mb := mb) (Ps := default) k c P 0 0 fn w a off b
  simp only [selector] at h
  simp only [instrs, h]
  exact (List.length_append (as := (selOps k c mb).memX a off)).trans (by rw [List.length_map]; rfl)

end Blocks

/-! ## Plain blocks -/

section Plain
variable {k c : Nat}

theorem plain_ldIs {r : Reg} (hr : Wr r) (o : Operand) : ∀ i ∈ ldIs c r o, Plain i := by
  cases o with
  | imm w => exact plain_li hr w
  | slot y => simpa [ldIs] using hr

theorem plain_ldTo {r : Reg} (hr : Wr r) (o : Operand) : ∀ i ∈ ldTo k c r o, Plain i := by
  cases o with
  | imm w => exact plain_ldIs (c := c) hr (.imm w)
  | slot y =>
    simp only [ldTo]; split
    · split
      · simp
      · simpa using hr
    · exact plain_ldIs (c := c) hr (.slot y)

theorem plain_src {r : Reg} (hr : Wr r) (o : Operand) : ∀ i ∈ (src k c r o).1, Plain i := by
  cases o with
  | imm w => exact plain_ldIs (c := c) hr (.imm w)
  | slot y =>
    simp only [src]; split
    · simp
    · exact plain_ldIs (c := c) hr (.slot y)

theorem plain_stTo (hk : k ≤ 12 ∧ c ≤ 10) (x : Nat) (r : Reg) : ∀ i ∈ stTo k c x r, Plain i := by
  simp only [stTo]; split
  · split
    · simp
    · simpa using loc_wr hk ‹_›
  · simp

theorem plain_binImm {op : BinOp} {d n : Reg} {w : UInt64} {cs : List Instr} (hd : Wr d)
    (h : binImm op d n w = some cs) : ∀ i ∈ cs, Plain i := by
  unfold binImm at h; split at h
  · cases op <;> cases h <;> simpa using hd
  · cases h

theorem src_ne {r q : Reg} (hk : k ≤ 12 ∧ c ≤ 10) (hr : r ≠ q) (hq : Free q) (o : Operand) :
    (src k c r o).2 ≠ q := by
  cases o with
  | imm w => exact hr
  | slot y => simp only [src]; split
              · exact loc_ne hk ‹_› hq
              · exact hr

end Plain

/-! ## Runs of the access instructions -/

section Access
variable {oracle : Oracle}

theorem sext_zero : sext (0 : BitVec 12) = 0 := rfl

theorem width_bytes (w : Flat.Width) : (width w).bytes = w.bytes := by cases w <;> rfl

theorem load_val (w : Flat.Width) (v : UInt64) : (if unsig w then v else (width w).sext v) = v := by
  cases w <;> rfl

/-- A load of width `w` from the address `b + imm`. -/
theorem run_load (w : Flat.Width) {t : State} {d b : Reg} {imm : BitVec 12} {v : UInt64}
    (hd : d ≠ 0) (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0)
    (hrd : t.mem.readWord (t.regs.get b + sext imm) w.bytes = some v) :
    ∃ t', Sel.runIs (A := arch) linux oracle [.load (width w) (unsig w) d b imm] t = some t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.get d = v ∧
      ∀ q, q ≠ d → t'.regs.get q = t.regs.get q :=
  ⟨t.goto (t.regs.set d v) (t.regs.pc + 4), runIs_one hh fun n => by
      simp only [exec, ha, width_bytes, hrd, load_val]; rfl,
    rfl, rfl, by simpa [State.goto] using pc4 ha, get_set_eq hd rfl, fun _ hq => get_set_ne hq⟩

/-- A store of width `w` of register `r` to the address `b + imm`. -/
theorem run_store (w : Flat.Width) {t : State} {r b : Reg} {imm : BitVec 12} {mem' : Memory}
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0)
    (hw : t.mem.writeWord (t.regs.get b + sext imm) w.bytes (t.regs.get r) = some mem') :
    ∃ t', Sel.runIs (A := arch) linux oracle [.store (width w) r b imm] t = some t' ∧ t'.mem = mem' ∧
      t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧ ∀ q, t'.regs.get q = t.regs.get q :=
  ⟨{ t.goto t.regs (t.regs.pc + 4) with mem := mem' }, runIs_one hh fun n => by
      simp only [exec, ha, width_bytes, hw]; rfl,
    rfl, rfl, by simpa [State.goto] using pc4 ha, fun _ => rfl⟩


/-- The value an immediate form of a binary operation computes. -/
theorem binImm_val {op : BinOp} {d n : Reg} {w : UInt64} {cs : List Instr} (hd : d ≠ 0)
    (h : binImm op d n w = some cs) (r : Regs) :
    ∃ r', aluRun cs r = some r' ∧ r'.get d = op.eval (r.get n) w ∧
      ∀ q, q ≠ d → r'.get q = r.get q := by
  unfold binImm at h; split at h
  · rename_i hw
    have hs : sext (BitVec.ofNat 12 w.toNat) = w := by
      rw [sext_small hw]; exact UInt64.ofNat_toNat
    cases op <;> cases h <;>
      refine ⟨_, rfl, ?_, fun q hq => get_set_ne hq⟩ <;>
      simp only [Instr.alu, addi, ImmOp.alu, AluOp.eval, get_set_eq hd rfl, hs, BinOp.eval]
    apply UInt64.toNat_inj.mp
    have : (4096 - w.toNat) % 4096 < 4096 := Nat.mod_lt _ (by decide)
    rw [show BitVec.ofNat 12 (4096 - w.toNat) = BitVec.ofNat 12 ((4096 - w.toNat) % 4096) from
      BitVec.eq_of_toNat_eq (by simp), UInt64.toNat_add, sext12 _ this, UInt64.toNat_sub]
    have := w.toNat_lt; have := (r.get n).toNat_lt
    split <;> omega
  · cases h

end Access

/-! ## Data accesses -/

section MemIx

/-- The code and base register of an access are the shared `ixCode` and `ixReg` at `ixOff off`. -/
theorem memIx_eq (k c : Nat) (b : Bool) (a : Operand) (off : UInt64) :
    (memIx k c a off).1 = (selOps k c b).ixCode a (ixOff off) ∧
      (memIx k c a off).2.1 = (selOps k c b).ixReg a (ixOff off) := by
  unfold memIx ixOff Sel.Ops.ixCode Sel.Ops.ixReg Sel.Ops.memPre
  by_cases h : off.toNat < 2048
  · simp only [h, ite_true]; exact ⟨rfl, rfl⟩
  · have h0 : off ≠ 0 := fun e => h (by subst e; decide)
    simp only [h, ite_false, h0]
    exact ⟨rfl, rfl⟩

/-- The displacement of an access adds the part of `off` that the index leaves out. -/
theorem memIx_disp (k c : Nat) (a : Operand) (off : UInt64) :
    ixOff off + sext (memIx k c a off).2.2 = off := by
  unfold memIx ixOff; split
  · rw [sext_small ‹_›, UInt64.ofNat_toNat, UInt64.zero_add]
  · rw [sext_zero, UInt64.add_zero]

theorem memB_ne_t1 {k c : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (mb : Bool) (o : Operand) (off : UInt64) :
    memB k c mb o off ≠ t1 := by
  unfold memB memIx; split
  · split
    · exact src_ne hk (by decide) (by decide) o
    · exact (by decide : t0 ≠ t1)
  · exact (by decide : t0 ≠ t1)

end MemIx

/-! ## The laws -/

section Laws
variable {mb : Sel.Flags} {lvo : Option LiveSets} {far : Bool} {Ps : Lin.Prog}

/-- The RV64 selector's operations are lawful at `conv k c` for `k ≤ 12` and `c ≤ 10`. -/
theorem selOps_laws {k c : Nat} (hk : k ≤ 12 ∧ c ≤ 10) :
    (selOps k c mb).Laws linux (conv k c mb) (selector k c mb lvo far Ps) (fun P => instrs k c mb lvo far P 0 0) where
  resolve_op _ _ _ := rfl
  ra_keep _ _ h := h Reg.ra (show Reg.ra ≠ t0 by decide) (show Reg.ra ≠ t1 by decide)
  defs_saves {P g x fn ins} hg hi hd hx hxF hne := by
    show (if mb.abi then _ else _) = true
    split
    · exact Sel.abiSaves_defs hg hi hd hx hxF hne
    · exact decide_eq_true (Nat.lt_min.2 ⟨hx, by rw [Sel.calleeFrame_eq hg]; exact hxF⟩)
  sel_mov := sel_mov k c
  sel_bin := sel_bin k c
  cnt_mov := cnt_mov k c
  sel_base h := absurd h (by simp [conv])
  cnt_base h := absurd h (by simp [conv])
  sel_baseAbs _ := sel_base k c
  cnt_baseAbs _ := cnt_base k c
  symLen_pos _ := Nat.two_pos
  cnt_bin := cnt_bin k c
  reg_get _ _ _ := rfl
  preg_inj x y hx hy h := loc_inj hk hx hy h
  preg_ne x hx := ⟨loc_ne (r := t0) hk hx (by decide), loc_ne (r := t1) hk hx (by decide)⟩
  ld_preg x hx := ⟨loc_ne0 hk hx, loc_wr hk hx, loc_ne (r := t2) hk hx (by decide)⟩
  ld_nil x o hx h := by
    cases o with
    | imm w => simp [selOps, ldTo, ldIs, li] at h; split at h <;> simp at h
    | slot y =>
      simp only [selOps, ldTo] at h
      split at h
      · split at h
        · rename_i hy hb
          exact congrArg _ (loc_inj hk hy hx (by simpa using hb))
        · cases h
      · simp [ldIs] at h
  src_reg r o := by
    cases o with
    | imm w => exact Or.inl rfl
    | slot y =>
      show (src k c r (.slot y)).2 = r ∨ ∃ z, z < k + c ∧ (src k c r (.slot y)).2 = loc k z
      simp only [src]; split
      · exact Or.inr ⟨y, ‹_›, rfl⟩
      · exact Or.inl rfl
  ld0 := show t0 ≠ 0 ∧ Wr t0 ∧ t0 ≠ t2 by decide
  ld1 := show t1 ≠ 0 ∧ Wr t1 ∧ t1 ≠ t2 by decide
  r01 := show t1 ≠ t0 by decide
  st_pos x r hx := by
    show 0 < (stTo k c x r).length
    simp [stTo, show ¬ x < k + c by simpa using hx]
  st0 := trivial
  st_src _ := trivial
  stBin _ := trivial
  bin_pos op _ _ _ := by cases op <;> exact Nat.succ_pos _
  binOk_src a b := ⟨src_ne (r := t0) (q := t2) hk (by decide) (by decide) a,
    src_ne (r := t1) (q := t2) hk (by decide) (by decide) b⟩
  binOk01 := show t0 ≠ t2 ∧ t1 ≠ t2 by decide
  binRes_preg _ _ _ := rfl
  straight_ld _ _ o hr := straightC_all (plain_ldTo hr.2.1 o)
  straight_src _ _ o hr := straightC_all (plain_src hr.2.1 o)
  straight_st _ x r _ := straightC_all (plain_stTo hk x r)
  straight_bin _ op d n m hd := straightC_all (plain_binR hd.2.1 n m op)
  straight_binI _ _ _ _ _ _ hc hd := straightC_all (plain_binImm hd.2.1 hc)
  binI_pos op d n w cs hc := by
    change binImm op d n w = some cs at hc
    unfold binImm at hc; split at hc
    · cases op <;> cases hc <;> exact Nat.one_pos
    · cases hc
  ok_match hM := match_pc4 hM
  run_ld hM hok hr ho hm hsp hh ha hK := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_ldTo (oracle := ‹_›) hM hsm ⟨hm, hsp, hh, ha⟩ hr.1 ho hK
    exact ⟨t', h1, h2, h3, h6 _ (Ne.symm hr.2.1.1), h4, h5, h6⟩
  run_src hM hok hr ho hm hsp hh ha hK := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_src (oracle := ‹_›) hM hsm ⟨hm, hsp, hh, ha⟩ hr.1 ho hK
    exact ⟨t', h1, h2, h3, h6 _ (Ne.symm hr.2.1.1), h4, h5, h6⟩
  run_bin {oracle} op d n m t x y hd hnm hx hy hh ha := by
    obtain ⟨r', h1, h2, h3⟩ := binR_val op hd.1 hd.2.2 hnm.1 hnm.2 t.regs
    obtain ⟨t', e, hm, hw, hp, hg⟩ := run_alu (oracle := oracle) h1 hh ha
    exact ⟨t', e, hm, hw, (hg _).trans (h3 _ (Ne.symm hd.2.1.1) (by decide)), hp,
      (hg d).trans (by subst hx hy; exact h2),
      fun z hz hzd _ => (hg _).trans (h3 _ hzd (loc_ne (r := t2) hk hz (by decide)))⟩
  binKill_add := rfl
  kill_bin _ _ _ h := by cases h
  run_binI {oracle} op d n w cs t x hc hd _ hx hh ha := by
    obtain ⟨r', h1, h2, h3⟩ := binImm_val hd.1 hc t.regs
    obtain ⟨t', e, hm, hw, hp, hg⟩ := run_alu (oracle := oracle) h1 hh ha
    exact ⟨t', e, hm, hw, (hg _).trans (h3 _ (Ne.symm hd.2.1.1)), hp,
      (hg d).trans (by subst hx; exact h2), fun z _ hzd _ => (hg _).trans (h3 _ hzd)⟩
  run_st {oracle _ _ _ lo _ _ m fn _ _ j t x r _} hM hok _ hkx hx hsp hh ha hw := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    have hkx' : k + c ≤ x := by simpa using hkx
    have e : stTo k c x r = [sdw r Reg.sp (x - c)] := by simp [stTo, show ¬ x < k + c by omega]
    have ha' : t.regs.get Reg.sp + UInt64.ofNat (8 * (x - c)) = Sel.wa lo (j + x - c) := by
      have hs : Regs.get t.regs Reg.sp = Sel.wa lo j := hsp.trans hM.sp
      rw [hs, wa_off]
      congr 1; omega
    obtain ⟨t', h1, h2, h3, -, h5⟩ := run_sdw (oracle := oracle) (show x - c < 256 by unfold maxFrame at hsm; omega) hh ha
      (by rw [ha']; exact hw)
    exact ⟨t', by show Sel.runIs linux oracle (stTo k c x r) t = _; rw [e]; exact h1, h2, h3, h5 Reg.sp,
      fun z _ => h5 _⟩
  run_stReg {oracle t x r} hx _ hh ha := by
    have hx' : x < k + c := hx
    show ∃ t', Sel.runIs linux oracle (stTo k c x r) t = some t' ∧ _
    by_cases he : loc k x = r
    · have e : stTo k c x r = [] := by subst he; simp [stTo, hx']
      rw [e]
      exact ⟨t, rfl, rfl, rfl, rfl, by show t.regs.get (loc k x) = t.regs.get r; rw [he],
        fun _ _ => rfl⟩
    · have e : stTo k c x r = [mv (loc k x) r] := by simp [stTo, hx', beq_false_of_ne he]
      rw [e]
      obtain ⟨t', h1, h2, h3, -, h5, h6⟩ := run_mv (oracle := oracle) (s := r) (loc_ne0 hk hx') hh ha
      exact ⟨t', h1, h2, h3, h6 _ (Ne.symm (loc_nesp hk hx')), h5, h6⟩
  bin_add := rfl
  run_sym {oracle ρ p Dd ds r xs ys is} hr hD h := by
    obtain ⟨pre, h1, h2, ⟨hi, lo, rfl⟩, h4⟩ := ops_run_sym (oracle := oracle) hr.1 hD h
    refine ⟨_, h1, h2, straightC_all (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(plain_auipc ..).2 hr.2.1, (plain_opImm ..).2 hr.2.1⟩), fun cx t hcx hpc hh ha => ?_⟩
    obtain ⟨t', e, hm, hw, hp, hv, ho⟩ := h4 cx t hcx hpc hh ha
    exact ⟨t', e, hm, hw, ho _ (Ne.symm hr.2.1.1), hp, hv, ho⟩

theorem dst_ne {k c : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (x : Nat) {q : Reg} (hq : Free q) (hq0 : q ≠ t0) :
    (selOps k c mb).dst (k + c) x ≠ q := by
  show (if x < k + c then loc k x else t0) ≠ q
  split
  · exact loc_ne hk ‹_› hq
  · exact Ne.symm hq0

/-- The RV64 selector's `load` and `store` blocks are lawful at `conv k c mb`. -/
theorem selOps_memLaws {k c : Nat} (hk : k ≤ 12 ∧ c ≤ 10) :
    (selOps k c mb).MemLaws linux (conv k c mb) (selector k c mb lvo far Ps) (fun P => instrs k c mb lvo far P 0 0) where
  sel_load := sel_load k c
  sel_store := sel_store k c
  cnt_load := cnt_load k c
  cnt_store := cnt_store k c
  run_memX {oracle P AP symTab lo N s m fn f a j o off Dm L is code} hM hok ho hDm hr hen := by
    have hB : (conv k c mb).base symTab = Dm := by simp [Sel.Conv.base_of hDm, conv]
    rw [hB, UInt64.add_comm Dm, UInt64.sub_add_cancel]
    obtain ⟨b, jb, ab⟩ := mb
    have hO := selOps_laws (lvo := lvo) (far := far) (mb := ⟨b, jb, ab⟩) (Ps := Ps) hk
    cases b with
    | false =>
      rw [memX_eq] at hr
      obtain ⟨pre, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hO.run_memAt hM hok ho hDm hr hen
      rw [hB, UInt64.add_comm Dm, UInt64.sub_add_cancel] at h9
      refine ⟨pre, t, h1, by
        rw [h2]; show (selOps k c false).memLenAt true o off = (selOps k c false).memXLen o off
        erw [← memAt_length (mb := ⟨false, jb, ab⟩), ← memX_eq]; rfl, h3, h4, h5, h6, h7, h8, ?_, h10⟩
      show t.regs.get t0 + sext 0 = _
      rw [sext_zero, UInt64.add_zero]; exact h9
    | true =>
      have hr' : Asm.resolveAt arch (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
          (ops (memIx k c o off).1 ++ ops L) = some is := hr
      obtain ⟨is', rfl, h2⟩ := resolveAt_ops_append hr'
      obtain rfl := resolveAt_ops_inv h2
      obtain ⟨e1, e2⟩ := memIx_eq k c true o off
      obtain ⟨t, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hO.run_ix (oracle := oracle) hM hok ho (ixOff off)
      refine ⟨_, t, rfl, by show _ = (ops (memIx k c o off).1).length; exact (List.length_map ..).symm,
        ?_, ?_, h3, h4, h5, h6, ?_, h8⟩
      · rw [e1]; exact h2
      · rw [e1]; exact h1
      · show t.regs.get (memIx k c o off).2.1 + sext (memIx k c o off).2.2 = _
        have h7' : t.regs.get ((selOps k c true).ixReg o (ixOff off)) = o.eval s.frame + ixOff off := h7
        rw [e2, h7', UInt64.add_assoc, memIx_disp]
  ea_r1 t t' o off h := by
    exact congrArg (· + sext (memD k c mb o off)) (h _ (memB_ne_t1 hk mb o off))
  straight_ldW _ w d _ _ hd := straightC_all fun i hi => by
    rw [List.mem_singleton.1 hi]; exact (plain_load w d _ _).2 hd.2.1
  ldW_pos _ _ _ _ := Nat.one_pos
  straight_stW _ w r _ _ := straightC_all fun i hi => by
    rw [List.mem_singleton.1 hi]; exact plain_store _ _ _ _
  stW_pos _ _ _ _ := Nat.one_pos
  straight_stI _ w v _ _ cs hc := by
    simp only [selOps, stImm] at hc; split at hc
    · cases hc; exact straightC_all (by simp)
    · cases hc
  stI_pos _ v _ _ cs hc := by
    simp only [selOps, stImm] at hc; split at hc
    · cases hc; exact Nat.one_pos
    · cases hc
  run_ldW {oracle} w x o off t Dm M h ad hR hDM hb hv hh ha := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_load (oracle := oracle) w
      (dst_ne hk x (q := 0) (by decide) (by decide)) hh ha
      (by rw [show t.regs.get (memB k c mb o off) + sext (memD k c mb o off) = Dm + ad from hv]
          exact Sel.readWord_data hR (by omega) w ad hb)
    exact ⟨t', h1, h2, h3, h6 _ (Ne.symm (dst_ne hk x (q := Reg.sp) (by decide) (by decide))), h4, h5,
      fun z _ hz => h6 _ hz⟩
  run_stW {oracle} w o off b t Dm M h ad v hR hDM hb hv hv' hh ha := by
    obtain ⟨mem', hwr, hR', hF, hout⟩ := Sel.writeWord_data hR (by omega) w ad v hb
    obtain ⟨t', h1, h2, h3, -, h5⟩ := run_store (oracle := oracle) (r := (src k c t1 b).2) w hh ha
      (by rw [show t.regs.get (memB k c mb o off) + sext (memD k c mb o off) = Dm + ad from hv,
            show t.regs.get (src k c t1 b).2 = v from hv']
          exact hwr)
    exact ⟨t', h1, h2 ▸ hR', h2 ▸ hF, h2 ▸ hout, h3, h5 Reg.sp, fun z _ => h5 _⟩
  run_stI {oracle} w v o off cs t Dm M h ad hc hR hDM hb hv hh ha := by
    simp only [selOps, stImm] at hc; split at hc
    · rename_i hv0; cases hc; subst hv0
      obtain ⟨mem', hwr, hR', hF, hout⟩ := Sel.writeWord_data hR (by omega) w ad 0 hb
      obtain ⟨t', h1, h2, h3, -, h5⟩ := run_store (oracle := oracle) (r := 0) w hh ha
        (by rw [show t.regs.get (memB k c mb o off) + sext (memD k c mb o off) = Dm + ad from hv]
            exact hwr)
      exact ⟨t', h1, h2 ▸ hR', h2 ▸ hF, h2 ▸ hout, h3, h5 Reg.sp, fun z _ => h5 _⟩
    · cases hc

end Laws

end Millipede.RV64.Select
