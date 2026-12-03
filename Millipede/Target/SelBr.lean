module

public import Millipede.Target.SelOps

@[expose] public section

/-!
# Jumps and branches on comparisons proved over an ISA's operations

An ISA's code for `jmp l` is one jump, and its code for `jcmp cs l` is, for each comparison of
`cs`, the first operand put into a register by `src`, the comparison code of `BrOps.cmpWith` and a
branch to `l` that is taken when the comparison fails (`BrOps.jcmpIs`). `Ops.BrLaws` states what
the proofs need of an ISA besides `Ops.Laws`. The selector builds these blocks and the counts are
their lengths. The comparison code runs as straight-line code, and from the state after it the
resolved branch falls through when the comparison holds and reaches the label otherwise
(`Ops.CmpRun`). The laws say nothing about how the ISA decides, so flags are one ISA's way and a
compare-and-branch instruction another's.

From the laws, this module proves once for every ISA that the blocks of `jmp` and `jcmp`
re-establish the relation, and that a silent jump is a step of no machine instruction. An ISA
that selects another instruction as a `jcmp`, such as `jz o l` as `jcmp [o ≠ 0] l`, proves its
case with `sim_cmp`.
-/

namespace Millipede.Sel

open Flat (Operand BinOp)

variable {A : Asm.Arch}

/-- Whether comparison `op` of `x` with `y` holds, or of `y` with `x` when `swap`. -/
def cmpVal (swap : Bool) (op : BinOp) (x y : UInt64) : Bool :=
  (if swap then op.eval y x else op.eval x y) != 0

namespace Ops
variable (O : Ops A) (C : Conv A) (abi : Abi A.isa) (oracle : Oracle)

/-- The jump `br` to a label, resolved where the label is at `q` and placed at the `pc` of `t`,
executes in one step, which falls through when `v` and reaches `q` otherwise. It keeps the
memory, the world, the stack pointer, every register and the register invariant, and after
falling through `Ok` holds. -/
def BrStep (br : Nat → A.SInstr) (v : Bool) (t : MState A.isa.Regs) : Prop :=
  ∀ {refAddr : Asm.Ref → Option UInt64} {p q : UInt64} {l : Nat} {i : A.isa.Instr} {e : List UInt8},
    A.resolve refAddr p (br l) = some i → refAddr (.label l) = some q → A.isa.encode i = some e →
    A.isa.pc t.regs = p →
    ∃ t', A.isa.exec (abi.trap oracle) i e.length t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      A.isa.sp t'.regs = A.isa.sp t.regs ∧ (∀ r, O.get t'.regs r = O.get t.regs r) ∧
      (∀ symTab, C.regOk symTab t.regs → C.regOk symTab t'.regs) ∧
      A.isa.pc t'.regs = (if v then p + UInt64.ofNat e.length else q) ∧ (v = true → O.Ok t')

/-- The branch `br` to a label, resolved where the label is at `q`, encoded and placed in memory at
the `pc` of `t`, runs from `t` in at least one and at most one machine step per instruction, and
it falls through when `v` and reaches `q` otherwise. It keeps the memory, the world, the stack
pointer, every register and the register invariant, and after falling through `Ok` holds. -/
def BrRun (br : Nat → List A.SInstr) (v : Bool) (t : MState A.isa.Regs) : Prop :=
  ∀ {refAddr : Asm.Ref → Option UInt64} {p q : UInt64} {l : Nat} {is : List A.isa.Instr}
    {code : List UInt8} (cy : Nat),
    Asm.resolveAt A refAddr p (br l) = some is → Asm.encodeAll A.isa is = some code →
    t.mem.CodeAt p code → refAddr (.label l) = some q → A.isa.pc t.regs = p →
    t.world.halted = false →
    ∃ n t', Leg abi oracle (fun x => A.isa.sp x.regs = A.isa.sp t.regs) t cy n t' ∧ 0 < n ∧
      n ≤ (br l).length ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      (∀ r, O.get t'.regs r = O.get t.regs r) ∧ (∀ symTab, C.regOk symTab t.regs → C.regOk symTab t'.regs) ∧
      A.isa.pc t'.regs = (if v then p + UInt64.ofNat code.length else q) ∧ (v = true → O.Ok t')

/-- The comparison code `c` runs from `t` to a state from which the branch `br` decides on `v`.
It keeps the memory, the world and every register but `r1`. -/
def CmpRun (br : Nat → List A.SInstr) (c : List A.isa.Instr) (t : MState A.isa.Regs) (v : Bool) :
    Prop :=
  ∃ t₁, runIs abi oracle c t = some t₁ ∧ t₁.mem = t.mem ∧ t₁.world = t.world ∧ O.Ok t₁ ∧
    (∀ r, r ≠ O.r1 → O.get t₁.regs r = O.get t.regs r) ∧ O.BrRun C abi oracle br v t₁

variable {O C abi oracle}

/-- A run of at most one step has at most its first state before its end. -/
theorem _root_.Millipede.Sel.RunBefore.le_one {E : MState A.isa.Regs → Prop} {t : (M abi).State} {n : Nat}
    (hn : n ≤ 1) (h : E t.1) : RunBefore abi oracle E t n := by
  intro k hk t' ht
  obtain rfl : k = 0 := by omega
  cases ht; exact h

/-- A branch of one instruction that steps as `BrStep` says runs as `BrRun` says. -/
theorem BrStep.run (hil : A.isa.Laws) {br : Nat → A.SInstr} {v : Bool} {t : MState A.isa.Regs}
    (h : O.BrStep C abi oracle br v t) : O.BrRun C abi oracle (fun l => [br l]) v t := by
  intro ρ p q l is code cy hr he hcd hρ hpc hh
  obtain ⟨i, is', hri, hr', rfl⟩ := Asm.resolveAt_cons_inv hr
  cases hr'
  obtain ⟨e, es, hei, hes, rfl⟩ := Asm.encodeAll_cons_inv he
  cases hes
  obtain ⟨t', hx, hm, hw, hsp, hk, hR, hpc', hOk⟩ := h hri hρ hei hpc
  rw [List.append_nil] at hcd ⊢
  have hst := step_exec abi hil (c := cy) hh hei (by rw [hpc]; exact hcd) hx
  exact ⟨1, t', Leg.one hst rfl hsp, Nat.one_pos, Nat.le_refl _, hm, hw, hk, hR, hpc', hOk⟩

end Ops

/-- The laws of an ISA's jumps and branches `B` for the selector `D`, the counts `cnt` and the
convention `C`, where `jumps` says whether silent jumps have no code. `B` uses the scratch
registers, the operand code and the embedding of `O`. -/
structure Ops.BrLaws (O : Ops A) (B : BrOps A O.Reg) (abi : Abi A.isa) (C : Conv A)
    (D : Selector A) (cnt : Lin.Prog → Nat → Nat → Lin.Fn → Lin.Instr → Nat) (jumps : Bool) :
    Prop where
  r0 : B.r0 = O.r0
  r1 : B.r1 = O.r1
  op : B.op = O.op
  src : B.src = O.src
  sel_jmp : ∀ P i pc fn l, D.instr P i pc fn (.jmp l) = B.jmpBlock (jumps && jumpSilent fn.code pc l) l
  sel_jcmp : ∀ P i pc fn cs l,
    D.instr P i pc fn (.jcmp cs l) = B.jcmpBlock (jumps && jumpSilent fn.code pc l) cs l
  cnt_jmp : ∀ P i pc fn l, cnt P i pc fn (.jmp l) = if jumps && jumpSilent fn.code pc l then 0 else 1
  cnt_jcmp : ∀ P i pc fn cs l, cnt P i pc fn (.jcmp cs l) =
    if jumps && jumpSilent fn.code pc l then 0 else ((B.jcmpIs l cs).getD []).length
  /-- With silent jumps on, every silent instruction has no code. -/
  sel_silent : jumps = true → ∀ P i q fn ins b d, fn.code[q]? = some ins →
    silentAt fn.code q = true → D.instr P i q fn ins = .ok (b, d) → b = []
  straight_cmpI : ∀ oracle swap op r w c, B.cmpI swap op r w = some c → ∀ i ∈ c, StraightC C abi oracle i
  straight_cmpR : ∀ oracle swap op r r' c, B.cmpR swap op r r' = some c → ∀ i ∈ c, StraightC C abi oracle i
  run_cmpI : ∀ {oracle swap op r w c} {t : MState A.isa.Regs}, B.cmpI swap op r w = some c →
    O.ldOk r → t.world.halted = false → O.Ok t →
    O.CmpRun C abi oracle (B.br swap op r (.imm w)) c t (cmpVal swap op (O.get t.regs r) w)
  /-- `cmpR` decides the comparison with an operand that `cmpI` does not take as an immediate. -/
  run_cmpR : ∀ {oracle swap op r o c} {t : MState A.isa.Regs}, B.cmpR swap op r (O.src O.r1 o).2 = some c →
    O.ldOk r → t.world.halted = false → O.Ok t → (∀ w, o = .imm w → B.cmpI swap op r w = none) →
    O.CmpRun C abi oracle (B.br swap op r o) c t
      (cmpVal swap op (O.get t.regs r) (O.get t.regs (O.src O.r1 o).2))
  run_jmp : ∀ {oracle} {t : MState A.isa.Regs}, O.Ok t → O.BrStep C abi oracle B.jmp false t

namespace Ops

variable {O : Ops A} {B : BrOps A O.Reg} {abi : Abi A.isa} {C : Conv A} {D : Selector A}
  {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat} {cnt : Lin.Prog → Nat → Nat → Lin.Fn → Lin.Instr → Nat}
  {jumps : Bool} {P : Lin.Prog} {AP : Asm.Prog A} {symTab : String → Option UInt64} {lo N : Nat}

/-- The code of the comparison of register `r` with operand `o`, from a state with the memory,
stack pointer and the operand's register of a related state, decides on the comparison of the
value of `r` with the value of `o`. -/
theorem BrLaws.run_cmpWith (hO : O.Laws abi C D cnt') (hB : O.BrLaws B abi C D cnt jumps)
    {oracle : Oracle} {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64}
    {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {swap : Bool}
    {op : BinOp} {r : O.Reg} {o : Operand} {c : List A.isa.Instr}
    (hc : B.cmpWith swap op r o = some c) (ho : Lin.OpsBelow [o] fn.frame) (hr : r ≠ O.r1)
    (hrl : O.ldOk r)
    {t : MState A.isa.Regs} (hm : t.mem = m.mem) (hsp : A.isa.sp t.regs = A.isa.sp m.regs)
    (hh : t.world.halted = false) (hOk : O.Ok t) (hK : O.KeepsOp (C.k + C.c) o m.regs t.regs) :
    O.CmpRun C abi oracle (B.br swap op r o) c t (cmpVal swap op (O.get t.regs r) (o.eval s.frame)) ∧
      ∀ i ∈ c, StraightC C abi oracle i := by
  -- the operand in a register by `r1` and `cmpR`
  have hreg : ∀ {c'}, B.cmpR swap op r (O.src O.r1 o).2 = some c' →
      (∀ w, o = .imm w → B.cmpI swap op r w = none) →
      O.CmpRun C abi oracle (B.br swap op r o) ((O.src O.r1 o).1 ++ c') t
        (cmpVal swap op (O.get t.regs r) (o.eval s.frame)) ∧
      ∀ i ∈ (O.src O.r1 o).1 ++ c', StraightC C abi oracle i := fun {c'} h' hI => by
    obtain ⟨t₀, h0, hm0, hw0, -, hOk0, hv0, hk0⟩ :=
      hO.run_src (oracle := oracle) hM hok hO.ld1 ho hm hsp hh hOk hK
    obtain ⟨t₁, h1, hm1, hw1, hOk1, hk1, hbr⟩ := hB.run_cmpR (oracle := oracle) h' hrl (hw0 ▸ hh) hOk0 hI
    rw [hv0, hk0 r hr] at hbr
    exact ⟨⟨t₁, by rw [runIs_append, h0, Option.bind_some, h1], hm1.trans hm0, hw1.trans hw0, hOk1,
      fun r' h => (hk1 r' h).trans (hk0 r' h), hbr⟩,
      List.forall_mem_append.2 ⟨hO.straight_src oracle _ o hO.ld1, hB.straight_cmpR oracle _ _ _ _ _ h'⟩⟩
  have hR : (∀ w, o = .imm w → B.cmpI swap op r w = none) →
      (B.cmpR swap op r (O.src O.r1 o).2).map ((O.src O.r1 o).1 ++ ·) = some c →
      O.CmpRun C abi oracle (B.br swap op r o) c t (cmpVal swap op (O.get t.regs r) (o.eval s.frame)) ∧
        ∀ i ∈ c, StraightC C abi oracle i := by
    intro hI; rw [Option.map_eq_some_iff]; rintro ⟨c', h', rfl⟩; exact hreg h' hI
  cases o with
  | slot y => simp only [BrOps.cmpWith, hB.src, hB.r1] at hc; exact hR (fun _ e => nomatch e) hc
  | imm w =>
    simp only [BrOps.cmpWith] at hc
    split at hc
    · rename_i c' h'
      cases hc
      exact ⟨hB.run_cmpI h' hrl hh hOk, hB.straight_cmpI oracle _ _ _ _ _ h'⟩
    · rename_i hn
      rw [hB.src, hB.r1] at hc; exact hR (fun _ e => by cases e; exact hn) hc

/-- The code of comparison `q` and its branch to label `l`, at the `pc` of a state with the
memory, world, stack pointer and location registers of a related state, runs at least one and at
most one machine step per instruction and keeps all of these. It falls through to its end when the
comparison holds and reaches the label otherwise. -/
theorem BrLaws.run_brIs (hO : O.Laws abi C D cnt') (hB : O.BrLaws B abi C D cnt jumps)
    {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {oracle : Oracle} {s : Lin.State}
    {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {q : Lin.Cmp} {l : Nat}
    {b : List A.SInstr} (hq : B.brIs q l = some b) (ho : Lin.OpsBelow [q.a, q.b] fn.frame)
    {refAddr : Asm.Ref → Option UInt64} {tgt p : UInt64} (hρ : refAddr (.label l) = some tgt)
    (hc : SeqAt m.mem refAddr p b) {t : MState A.isa.Regs} (cy : Nat) (hpc : A.isa.pc t.regs = p)
    (hm : t.mem = m.mem) (hw : t.world = m.world) (hsp : A.isa.sp t.regs = A.isa.sp m.regs)
    (hOk : O.Ok t) (hK : O.Keeps (C.k + C.c) m.regs t.regs) (hR : C.regOk symTab t.regs) :
    ∃ n t', Leg abi oracle (fun x => A.isa.sp x.regs = A.isa.sp m.regs) t cy n t' ∧ 0 < n ∧
      n ≤ b.length ∧ t'.mem = m.mem ∧ t'.world = m.world ∧ O.Keeps (C.k + C.c) m.regs t'.regs ∧
      C.regOk symTab t'.regs ∧ C.ra t'.regs = C.ra t.regs ∧
      A.isa.pc t'.regs = (if q.holds s.frame then p + UInt64.ofNat (Asm.seqSize A b) else tgt) ∧
      (q.holds s.frame = true → O.Ok t') ∧
      ((∀ swap op r o l', (B.br swap op r o l').length ≤ 1) →
        RunBefore abi oracle (PcIn p (Asm.seqSize A b)) (t, cy) n) := by
  obtain ⟨op, qa, qb⟩ := q
  simp only [BrOps.brIs, hB.r0, hB.src, hB.op, Option.map_eq_some_iff] at hq
  obtain ⟨c, hcw, rfl⟩ := hq
  have hv : cmpVal (Lin.Cmp.swap ⟨op, qa, qb⟩) op
      ((if (Lin.Cmp.swap ⟨op, qa, qb⟩) = true then qb else qa).eval s.frame)
      ((if (Lin.Cmp.swap ⟨op, qa, qb⟩) = true then qa else qb).eval s.frame) =
      Lin.Cmp.holds s.frame ⟨op, qa, qb⟩ := by
    cases Lin.Cmp.swap ⟨op, qa, qb⟩ <;> simp [cmpVal, Lin.Cmp.holds]
  generalize Lin.Cmp.swap ⟨op, qa, qb⟩ = swap at hcw hv hc ⊢
  have hn : Lin.OpsBelow [if swap then qb else qa] fn.frame := fun y hy => by
    split at hy <;> exact ho y (by simp_all)
  have hm' : Lin.OpsBelow [if swap then qa else qb] fn.frame := fun y hy => by
    split at hy <;> exact ho y (by simp_all)
  have hh : t.world.halted = false := hw ▸ hM.halted
  -- the first operand into a register, then the comparison code
  obtain ⟨t₀, h0, hm0, hw0, hsp0, hOk0, hv0, hk0⟩ :=
    hO.run_src (oracle := oracle) hM hok hO.ld0 hn hm hsp hh hOk (hK.op _)
  have hK0 : O.Keeps (C.k + C.c) m.regs t₀.regs := fun x hx => (hk0 _ (hO.ne_r0 x hx)).trans (hK x hx)
  obtain ⟨⟨t₁, h1, hm1, hw1, hOk1, hk1, hbr⟩, hs1⟩ := hB.run_cmpWith hO (oracle := oracle) hM hok hcw hm'
    (hO.src0_ne _) (hO.ldOk_src0 _) (hm0.trans hm) (hsp0.trans hsp) (hw0 ▸ hh) hOk0 (hK0.op _)
  rw [hv0, hv] at hbr
  have hrun : runIs abi oracle ((O.src O.r0 (if swap then qb else qa)).1 ++ c) t = some t₁ := by
    rw [runIs_append, h0, Option.bind_some, h1]
  have hst : ∀ i ∈ (O.src O.r0 (if swap then qb else qa)).1 ++ c, StraightC C abi oracle i :=
    List.forall_mem_append.2 ⟨hO.straight_src oracle _ _ hO.ld0, hs1⟩
  -- the straight-line part of the code
  generalize (O.src O.r0 (if swap then qb else qa)).1 ++ c = L at hrun hst hc
  obtain ⟨hc₁, hc₂⟩ := seqAt_append hl hc
  obtain ⟨is, code, hr₁, he₁, hcd₁⟩ := hc₁
  rw [hO.resolveAt_op] at hr₁; cases hr₁
  obtain ⟨hrun₁, -, -, hpc₁, hall₁⟩ := run_straight (abi := abi) hil cy (hm ▸ hM.wx) he₁
    (by rw [hpc, hm]; exact hcd₁) (fun i h => (hst i h).1) hrun
  have hsp₁ : A.isa.sp t₁.regs = A.isa.sp m.regs := (hall₁ _ (Nat.le_refl _) _ hrun₁).trans hsp
  -- the branch
  obtain ⟨is₂, code₂, hr₂, he₂, hcd₂⟩ := hc₂
  have hsz₂ := (Asm.resolveAt_size hl _ _ _ _ hr₂ he₂).1
  have hsz₁ := (Asm.resolveAt_size hl _ _ _ _ (hO.resolveAt_op (refAddr := refAddr) _ p) he₁).1
  obtain ⟨n, t₂, hleg, hpos, hn, hm2, hw2, hk2, hR2, hpc2, hOk2⟩ := hbr (cy + L.length) hr₂ he₂
    (by rw [hm1, hm0, hm]; exact hcd₂) hρ (by rw [hpc₁, hpc, hsz₁]) (hw1 ▸ hw0 ▸ hh)
  refine ⟨L.length + n, t₂, ?_, by omega, by simp; omega, hm2.trans (hm1.trans (hm0.trans hm)),
    hw2.trans (hw1.trans (hw0.trans hw)),
    fun x hx => (hk2 _).trans ((hk1 _ (hO.ne_r1 x hx)).trans (hK0 x hx)),
    hR2 symTab (runIs_regOk hst hrun hR),
    (hO.ra_keep _ _ fun r _ _ => hk2 r).trans (runIs_ra hst hrun), ?_, hOk2, fun hone => ?_⟩
  · exact Leg.trans (Leg.of_run hrun₁ (RunAll.mono (fun x h => h.trans hsp) hall₁))
      (Leg.mono (fun x h => h.trans hsp₁) hleg)
  · rw [hpc2, Asm.seqSize_append, ← hsz₁, ← hsz₂, UInt64.ofNat_add, UInt64.add_assoc]
  -- the straight part runs within its code, then the branch of one instruction starts after it
  · have hin₁ := run_straight_pcIn (abi := abi) hil cy (hm ▸ hM.wx) he₁ (by rw [hpc, hm]; exact hcd₁)
      (fun i h => (hst i h).1) hrun
    rw [hpc] at hin₁
    obtain ⟨x, xs, hx⟩ : ∃ x xs, B.br swap op (O.src O.r0 (if swap = true then qb else qa)).2
        (if swap = true then qa else qb) l = x :: xs :=
      List.exists_cons_of_ne_nil (fun h => by rw [h] at hn; simp at hn; omega)
    have hn1 : n ≤ 1 := Nat.le_trans hn (hone _ _ _ _ _)
    rw [hx] at hr₂ hsz₂
    obtain ⟨i, is', -, -, rfl⟩ := Asm.resolveAt_cons_inv hr₂
    obtain ⟨e, es, hei, -, rfl⟩ := Asm.encodeAll_cons_inv he₂
    have he0 := (hil.encode_length i e hei).1
    refine RunBefore.add (hin₁.mono fun _ h => h.mono (by rw [Asm.seqSize_append, ← hsz₁, hx]; simp at hsz₂; omega))
      hrun₁ (RunBefore.le_one hn1 ⟨code.length, ?_, ?_⟩)
    · rw [Asm.seqSize_append, ← hsz₁, hx]; simp at hsz₂; omega
    · rw [hpc₁, hpc]

/-- The code of the comparisons of a `jcmp` to label `l`, at the `pc` of a state with the memory,
world, stack pointer and location registers of a related state, keeps all of these in at most one
machine step per instruction. It falls through to its end when every comparison holds and reaches
the label otherwise. -/
theorem BrLaws.run_jcmp (hO : O.Laws abi C D cnt') (hB : O.BrLaws B abi C D cnt jumps)
    {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {oracle : Oracle} {s : Lin.State}
    {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hok : D.fnOk fn = true) {l : Nat}
    {refAddr : Asm.Ref → Option UInt64} {tgt : UInt64} (hρ : refAddr (.label l) = some tgt) :
    ∀ (cs : List Lin.Cmp) (b : List A.SInstr) (p : UInt64) (t : MState A.isa.Regs) (cy : Nat),
      B.jcmpIs l cs = some b → SeqAt m.mem refAddr p b → A.isa.pc t.regs = p → t.mem = m.mem →
      t.world = m.world → A.isa.sp t.regs = A.isa.sp m.regs → O.Ok t →
      O.Keeps (C.k + C.c) m.regs t.regs → C.regOk symTab t.regs → Lin.OpsBelow (Lin.Cmp.ops cs) fn.frame →
      ∃ n t', Leg abi oracle (fun x => A.isa.sp x.regs = A.isa.sp m.regs) t cy n t' ∧ n ≤ b.length ∧
        (0 < n ∨ cs = []) ∧ t'.mem = m.mem ∧ t'.world = m.world ∧
        O.Keeps (C.k + C.c) m.regs t'.regs ∧ C.regOk symTab t'.regs ∧ C.ra t'.regs = C.ra t.regs ∧
        A.isa.pc t'.regs =
          (if cs.all (Lin.Cmp.holds s.frame) then p + UInt64.ofNat (Asm.seqSize A b) else tgt) ∧
        ((∀ swap op r o l', (B.br swap op r o l').length ≤ 1) →
          RunBefore abi oracle (PcIn p (Asm.seqSize A b)) (t, cy) n)
  | [], b, p, t, cy, hb, _, hpc, hm, hw, hsp, _, hK, hR, _ => by
    simp only [BrOps.jcmpIs, Option.some.injEq] at hb; subst hb
    exact ⟨0, t, Leg.of_run rfl (RunAll.zero hsp), Nat.le_refl _, .inr rfl, hm, hw, hK, hR, rfl,
      by simp [hpc, Asm.seqSize], fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | q :: qs, b, p, t, cy, hb, hc, hpc, hm, hw, hsp, hOk, hK, hR, ho => by
    simp only [BrOps.jcmpIs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
    obtain ⟨b₁, hq, rest, hrest, rfl⟩ := hb
    have ho' : Lin.OpsBelow [q.a, q.b] fn.frame := fun y hy => ho y (by
      simp only [Lin.Cmp.ops, List.mem_cons] at hy ⊢; rcases hy with h | h | h <;> simp_all)
    have hos : Lin.OpsBelow (Lin.Cmp.ops qs) fn.frame := fun y hy => ho y (by
      simp only [Lin.Cmp.ops, List.mem_cons]; exact Or.inr (Or.inr hy))
    obtain ⟨hc₁, hc₂⟩ := seqAt_append hl hc
    obtain ⟨n₁, t₁, hleg, hpos, hn₁, hm1, hw1, hK1, hR1, hra1, hpc1, hOk1, hin1⟩ :=
      hB.run_brIs hO hl hil hM hok hq ho' hρ hc₁ cy hpc hm hw hsp hOk hK hR
    by_cases hq' : q.holds s.frame = true
    · simp only [hq', ↓reduceIte] at hpc1
      obtain ⟨n, t', hleg', hn, -, hm', hw', hK', hR', hra', hpc', hin'⟩ :=
        run_jcmp hO hB hl hil hM hok hρ qs rest _ t₁ (cy + n₁) hrest hc₂ hpc1 hm1 hw1
          (hleg.all _ (Nat.le_refl _) _ hleg.run) (hOk1 hq') hK1 hR1 hos
      refine ⟨n₁ + n, t', hleg.trans hleg', by simp; omega, .inl (by omega), hm', hw', hK',
        hR', hra'.trans hra1, ?_, fun hone => ?_⟩
      · rw [hpc', Asm.seqSize_append]
        simp only [List.all_cons, hq', Bool.true_and, UInt64.ofNat_add, UInt64.add_assoc]
      -- the first comparison's code, then the rest's after it
      · rw [Asm.seqSize_append]
        exact RunBefore.add ((hin1 hone).mono fun _ h => h.mono (by omega)) hleg.run
          ((hin' hone).mono fun _ h => h.shift)
    · exact ⟨n₁, t₁, hleg, by simp; omega, .inl hpos, hm1, hw1, hK1, hR1, hra1,
        by simp only [Bool.not_eq_true] at hq'; simpa [hq'] using hpc1,
        fun hone => (hin1 hone).mono fun _ h => h.mono (by rw [Asm.seqSize_append]; omega)⟩

/-- A silent jump, when the selector gives every silent instruction no code, is a step of no
machine instruction. -/
theorem BrLaws.silent (hB : O.BrLaws B abi C D cnt jumps) {asm : Asm.Assembler A} (hl : asm.Laws)
    (hsel : select D P = .ok AP) (F : RegAlloc.Flex P) {oracle : Oracle} {costModel : CostModel}
    {s s' : Lin.State} {m : MState A.isa.Regs} {c : Nat} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64}
    {j : Nat} {ins : Lin.Instr} {l K : Nat} {own : Bool} (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hi : fn.code[s.pc]? = some ins) (hj : IsJump ins l)
    (hsl : (jumps && jumpSilent fn.code s.pc l) = true) (hs : Lin.step costModel P oracle s = some s') :
    ∃ n m', (M abi).run oracle (m, c) n = some (m', c + n) ∧
      ((∃ s'', F.R s' s'' ∧ ∃ fn f a j, MatchAt C P AP symTab lo N s'' m' fn f a j) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧ RunAll abi oracle (SpBound C P lo N) (m, c) n ∧ n ≤ K ∧
      AndOwn own (Quiet abi P AP symTab oracle m c n) (OwnBefore abi P AP symTab oracle m c n) := by
  obtain ⟨hj1, hj2⟩ := Bool.and_eq_true_iff.1 hsl
  obtain ⟨h1, h2, h3, h4⟩ := silent_jump hl hsel F (hB.sel_silent hj1 P) hM hi hj hj2 hs
  exact ⟨0, m, h1, Or.inl h2, fun _ => h3, h4, Nat.zero_le _, andOwn_zero quiet_zero⟩

end Ops

/-- The instruction `ins` is selected and counted as `jcmp cs l` and steps as it does. -/
structure CmpAs {O : Ops A} (B : BrOps A O.Reg) (D : Selector A)
    (cnt : Lin.Prog → Nat → Nat → Lin.Fn → Lin.Instr → Nat) (jumps : Bool) (P : Lin.Prog)
    (ins : Lin.Instr) (cs : List Lin.Cmp) (l : Nat) : Prop where
  jump : IsJump ins l
  sel : ∀ i pc fn, D.instr P i pc fn ins = B.jcmpBlock (jumps && jumpSilent fn.code pc l) cs l
  cnt : ∀ i pc fn, cnt P i pc fn ins =
    if jumps && jumpSilent fn.code pc l then 0 else ((B.jcmpIs l cs).getD []).length
  exec : ∀ costModel oracle Q fn s, Lin.exec costModel oracle Q fn ins s = Lin.exec costModel oracle Q fn (.jcmp cs l) s
  wf : ∀ i fr len, ins.Wf P i fr len → Lin.OpsBelow (Lin.Cmp.ops cs) fr ∧ l < len

namespace Ops

variable {O : Ops A} {B : BrOps A O.Reg} {abi : Abi A.isa} {C : Conv A} {D : Selector A}
  {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat} {cnt : Lin.Prog → Nat → Nat → Lin.Fn → Lin.Instr → Nat}
  {jumps : Bool} {P : Lin.Prog} {AP : Asm.Prog A} {symTab : String → Option UInt64} {lo N : Nat}

theorem BrLaws.cmpAs_jcmp (hB : O.BrLaws B abi C D cnt jumps) (cs : List Lin.Cmp) (l : Nat) :
    CmpAs B D cnt jumps P (.jcmp cs l) cs l :=
  ⟨.inr (.inr ⟨cs, rfl⟩), (hB.sel_jcmp P · · · cs l), (hB.cnt_jcmp P · · · cs l), fun _ _ _ _ _ => rfl, fun _ _ _ h => h⟩

/-- `jz o l` is the branch on `o ≠ 0` for a selector that selects and counts it so. -/
theorem cmpAs_jz {o : Operand} {l : Nat}
    (hsel : ∀ i pc fn, D.instr P i pc fn (.jz o l) =
      B.jcmpBlock (jumps && jumpSilent fn.code pc l) [⟨.ne, o, .imm 0⟩] l)
    (hcnt : ∀ i pc fn, cnt P i pc fn (.jz o l) = if jumps && jumpSilent fn.code pc l then 0
      else ((B.jcmpIs l [⟨.ne, o, .imm 0⟩]).getD []).length) :
    CmpAs B D cnt jumps P (.jz o l) [⟨.ne, o, .imm 0⟩] l :=
  ⟨.inr (.inl ⟨o, rfl⟩), hsel, hcnt, fun costModel oracle Q fn s => Lin.exec_jz costModel oracle Q fn o l s,
    fun _ _ _ ⟨ho, hl⟩ => ⟨fun y hy => ho y (by simpa [Lin.Cmp.ops] using hy), hl⟩⟩

/-- The case of an instruction selected as a `jcmp`. Its code runs each comparison and branches to
the label at the first that fails, and with silent jumps on a silent one has no code. -/
theorem BrLaws.sim_cmp (hO : O.Laws abi C D cnt') (hB : O.BrLaws B abi C D cnt jumps)
    {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) (hsel : select D P = .ok AP)
    (hwf : P.Wf) (F : RegAlloc.Flex P) {pred : Lin.Instr → Prop}
    (h : ∀ ins, pred ins → ∃ cs l, CmpAs B D cnt jumps P ins cs l) {own : Bool}
    (hown : own = true → ∀ swap op r o l, (B.br swap op r o l).length ≤ 1 := by intro h; cases h) :
    StepOkAt abi C P AP symTab lo N F (cnt P) pred own := by
  intro oracle costModel s s' m cy fn f a j ins _ hM hi hp hs
  obtain ⟨cs, l, H⟩ := h ins hp
  by_cases hj : (jumps && jumpSilent fn.code s.pc l) = true
  · exact hB.silent hl hsel F hM hi H.jump hj hs
  simp only [Bool.not_eq_true] at hj
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  rw [H.sel, hj] at hsi
  obtain ⟨hne, hb⟩ := B.jcmpBlock_ok hsi
  obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨ho, hlt⟩ := H.wf _ _ _ hC.wf
  have hpc := pc_lt hi
  obtain ⟨n, t', hleg, hn, hpos, hm', hw', hK', hR', hra', hpc', hin⟩ := hB.run_jcmp hO hl hil hM hC.sel.ok
    (label_addr (show l ≤ f.blocks.length by rw [hC.nblocks]; omega)) (q :: qs) b _ m cy hb
    hC.code hM.rip rfl rfl rfl (hO.ok_match hM) (Keeps.refl _) hM.regOk ho
  have hpos : 0 < n := hpos.resolve_right (by simp)
  refine ⟨n, t', hleg.run, Or.inl ⟨_, F.refl _, fn, f, a, j, ?_⟩, fun h => absurd h (by omega),
    RunAll.mono (fun _ h => spBound_of_keep hM h) hleg.all, ?_,
    .mk (quiet_of_keep hil hleg.run hleg.all) fun ho => ownBefore_of_block hM hC.blk (hin (hown ho))⟩
  · rw [H.exec]
    refine matchAt_keep hM rfl rfl rfl rfl rfl rfl hm' hw' (hleg.all _ (Nat.le_refl _) _ hleg.run)
      (by show (if (q :: qs).all (Lin.Cmp.holds s.frame) then s.pc + 1 else l) ≤ _
          split <;> omega) ?_
      (fun x hx => by rw [hO.reg_get _ _ hx, hO.reg_get _ _ hx]; exact hK' x hx) hR' hra'
    show A.isa.pc t'.regs = a + UInt64.ofNat (f.labelOff
      (if (q :: qs).all (Lin.Cmp.holds s.frame) then s.pc + 1 else l))
    rw [hpc']; split
    · rw [labelOff_succ f hC.blk, UInt64.ofNat_add, UInt64.add_assoc]
    · rfl
  · rw [H.cnt]; simpa [hj, hb] using hn

/-- The case `jcmp cs l`. -/
theorem BrLaws.sim_jcmp (hO : O.Laws abi C D cnt') (hB : O.BrLaws B abi C D cnt jumps)
    {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) (hsel : select D P = .ok AP)
    (hwf : P.Wf) (F : RegAlloc.Flex P) {own : Bool}
    (hown : own = true → ∀ swap op r o l, (B.br swap op r o l).length ≤ 1 := by intro h; cases h) :
    StepOkAt abi C P AP symTab lo N F (cnt P) (fun i => ∃ cs l, i = .jcmp cs l) own :=
  hB.sim_cmp hO hl hil hsel hwf F (fun _ ⟨cs, l, h⟩ => ⟨cs, l, h ▸ hB.cmpAs_jcmp cs l⟩) hown

/-- The case `jmp l`, whose block is one jump to the label, or nothing when the jump is silent. -/
theorem BrLaws.sim_jmp (hO : O.Laws abi C D cnt') (hB : O.BrLaws B abi C D cnt jumps)
    {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) (hsel : select D P = .ok AP)
    (hwf : P.Wf) (F : RegAlloc.Flex P) {own : Bool} :
    StepOkAt abi C P AP symTab lo N F (cnt P) (fun i => ∃ l, i = .jmp l) own := by
  intro oracle costModel s s' m cy fn f a j ins _ hM hi ⟨l, he⟩ hs
  subst he
  by_cases hj : (jumps && jumpSilent fn.code s.pc l) = true
  · exact hB.silent hl hsel F hM hi (.inl rfl) hj hs
  simp only [Bool.not_eq_true] at hj
  obtain ⟨rfl, -⟩ := step_getD hM hi hs
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  rw [hB.sel_jmp, BrOps.jmpBlock, hj] at hsi
  simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hlt : l < fn.code.length := hC.wf
  obtain ⟨is, code, hr, he, hcd⟩ := hC.code
  have hsz := (Asm.resolveAt_size hl _ _ _ _ hr he).1
  obtain ⟨i, is', hri, hr', rfl⟩ := Asm.resolveAt_cons_inv hr
  cases hr'
  obtain ⟨e, es, hei, hes, rfl⟩ := Asm.encodeAll_cons_inv he
  cases hes
  obtain ⟨t, hx, hm, hw, hsp, hk, hR, hpc, -⟩ := hB.run_jmp (oracle := oracle) (hO.ok_match hM) hri
    (label_addr (by rw [hC.nblocks]; omega)) hei hM.rip
  rw [List.append_nil] at hcd
  have hst := step_exec abi hil (c := cy) hM.halted hei (by rw [hM.rip]; exact hcd) hx
  refine ⟨1, t, Sem.run_one hst, Or.inl ⟨_, F.refl _, fn, f, a, j, matchAt_keep hM rfl rfl rfl rfl
    rfl rfl hm hw hsp (by show l ≤ _; omega) (by rw [hpc]; rfl)
    (fun x hx => by rw [hO.reg_get _ _ hx, hO.reg_get _ _ hx, hk]) (hR symTab hM.regOk)
    (hO.ra_keep _ _ fun r _ _ => hk r)⟩,
    fun h => absurd h (by omega), RunAll.one (spBound_of_keep hM rfl) hst (spBound_of_keep hM hsp),
    by rw [hB.cnt_jmp]; simp [hj],
    .mk (quiet_of_keep hil (Sem.run_one hst) (RunAll.one (Q := fun y => A.isa.sp y.regs = A.isa.sp m.regs) rfl hst hsp))
      fun _ => ownBefore_of_block hM hC.blk (RunBefore.one ⟨0, ?_, by rw [hM.rip]; simp⟩)⟩
  -- the jump's encoding is not empty, so the block's start lies within it
  have := (hil.encode_length i e hei).1
  simp only [List.append_nil] at hsz; omega

end Ops

end Millipede.Sel
