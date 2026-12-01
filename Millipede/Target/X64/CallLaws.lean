module

public import Millipede.Target.X64.SelectProof
public import Millipede.Target.SelCall

@[expose] public section

/-!
# x64's call operations

The selector builds its call and return blocks from x64's call operations `calls k c mb`, and
this module proves their laws, `calls_laws`, so the shared proofs of `call` and `ret` hold of the
selected code.
-/

namespace Millipede.X64

open Flat (Operand)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa

open Sel

attribute [local simp] Instr.keepsSp_iff Instr.branches.eq_5 Alu.writes Instr.writes.eq_1
  Instr.writes.eq_2 Instr.writes.eq_3 Instr.writes.eq_4 Instr.writes.eq_5 Instr.writes.eq_6
  Instr.writes.eq_7 Instr.writes.eq_8 Instr.writes.eq_9 Instr.writes.eq_10 Instr.writes.eq_11
  Instr.writes.eq_12 Instr.writes.eq_13 Instr.writes.eq_14 Instr.writes.eq_15 Instr.writes.eq_16
  Instr.writes.eq_17 Instr.writes.eq_18 Instr.writes.eq_19 Instr.writes.eq_20 Instr.writes.eq_21

/-! ## Stack words -/

/-- Storing register `r` at `[rsp + d]`, with `rsp` at stack word `j` and the address at word
`q`, sets word `q` to `r` and keeps every other word of the region. -/
theorem exec_store_word {trap : State → Option State} {s : State} {lo N j q : Nat} {d : UInt32}
    {r : Reg} {n : Nat} (hR : Region s.mem lo N) (hsp : s.regs.gpr .rsp = wa lo j)
    (hd : wa lo j + sext32 d = wa lo q) (hq : q < N) :
    ∃ s', exec trap (.store (.base .rsp d) r) n s = some s' ∧ s'.world = s.world ∧
      s'.regs.gpr = s.regs.gpr ∧ s'.regs.rip = s.regs.rip + UInt64.ofNat n ∧
      Region s'.mem lo N ∧ Memory.Frame s.mem s'.mem ∧ LowSame lo s.mem s'.mem ∧
      ∀ i, i < N → word s'.mem lo i = if i = q then s.regs.gpr r else word s.mem lo i := by
  obtain ⟨m', hs, hR', hF, hv, hrest⟩ := store_wa hR hq (s.regs.gpr r)
  refine ⟨{ s with mem := m', regs := { s.regs with rip := s.regs.rip + UInt64.ofNat n } },
    by simp only [exec, Mem.addr, hsp, hd, hs, Option.map_some], rfl, rfl, rfl, hR', hF,
    store_wa_low hR hq hs, fun i hi => ?_⟩
  split
  · subst i; exact hv
  · exact hrest i hi ‹_›

/-- The address of word `x` of a callee frame of `G` words, relative to the caller's `rsp` at
word `j`, is stack word `j - 1 - G + x`. -/
theorem calleeMem_addr {lo j G x : Nat} (hG : 8 * (G + 1) ≤ 2 ^ 31) (hjG : G + 1 ≤ j) (hx : x < G) :
    wa lo j + sext32 (0 - UInt32.ofNat (8 * (G - x) + 8)) = wa lo (j - 1 - G + x) := by
  rw [show 8 * (G - x) + 8 = 8 * (G - x + 1) by omega, below_addr (by omega) (by omega) (by omega)]
  congr 1; omega

/-- Loading `[rsp + d]` into `r`, with `rsp` at stack word `j` and the address at word `q`,
sets `r` to word `q`. -/
theorem exec_load_word {trap : State → Option State} {s : State} {lo N j q : Nat} {d : UInt32}
    {r : Reg} {n : Nat} (hR : Region s.mem lo N) (hsp : s.regs.gpr .rsp = wa lo j)
    (hd : wa lo j + sext32 d = wa lo q) (hq : q < N) :
    exec trap (.load r (.base .rsp d)) n s = some (s.upd r (word s.mem lo q) n) := by
  simp only [exec, Mem.addr, hsp, hd, load_wa hR hq, Option.bind_some]; rfl

/-- An instruction that does not branch, is no `syscall` and writes only registers `ld` may
load is straight-line code of the convention. -/
theorem sc1 {k c : Nat} {mb : Sel.Flags} {pl : Plat} {oracle : Oracle} {i : Instr} (h1 : i ≠ .syscall)
    (h2 : i.branches = false) (h3 : ∀ r ∈ i.writes, Free k r) :
    ∀ i' ∈ [i], Sel.StraightC (conv k c mb pl bt lf) linux oracle i' :=
  scw fun i' hi => by rw [List.mem_singleton.1 hi]; exact ⟨h1, h2, h3⟩

/-- A call of a symbol is in memory only when the symbol is assigned, because the call does not
resolve otherwise. -/
theorem seqAt_callSym {m : Memory} {refAddr : Asm.Ref → Option UInt64} {p : UInt64} {s : String}
    (hc : Sel.SeqAt (A := arch) m refAddr p [SI.call (.sym s)]) : ∃ ag, refAddr (.sym s) = some ag := by
  obtain ⟨ins, hr, -⟩ := seqAt_x64 hc
  obtain ⟨ic, isc, hc₁, -, -⟩ := Asm.resolveAt_cons_inv hr
  cases ha : refAddr (.sym s) with
  | none => simp [SI.resolve, ha] at hc₁
  | some ag => exact ⟨ag, rfl⟩

/-- `call sym` at `p`, with `rsp` at stack word `i + 1`, pushes the return address into word `i`
and jumps to the symbol's address `ag`, changing no other word and no register but `rsp`. -/
theorem step_callSym_bytes {oracle : Oracle} {lo N i cy : Nat} {sym : String} {ag p : UInt64} {refAddr : Asm.Ref → Option UInt64}
    {t : State} (hc : Sel.SeqAt (A := arch) t.mem refAddr p [SI.call (.sym sym)])
    (hag : refAddr (.sym sym) = some ag) (hpc : t.regs.rip = p) (hsp : t.regs.gpr .rsp = wa lo (i + 1))
    (hiN : i < N) (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', M.step oracle (t, cy) = some (t', cy + 1) ∧ t'.regs.rip = ag ∧ t'.regs.gpr .rsp = wa lo i ∧
      word t'.mem lo i = p + UInt64.ofNat (Asm.seqSize arch [SI.call (.sym sym)]) ∧
      t'.world = t.world ∧ Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧ (∀ q, q < N → q ≠ i → word t'.mem lo q = word t.mem lo q) ∧
      (∀ y, ¬ Memory.InRange (wa lo i) 8 y → t'.mem.bytes y = t.mem.bytes y) ∧
      ∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r := by
  obtain ⟨ins, hr, hcode⟩ := seqAt_x64 hc
  obtain ⟨ic, isc, hc₁, hc₂, rfl⟩ := Asm.resolveAt_cons_inv hr
  cases hc₂
  simp only [SI.resolve, hag, Option.bind_some] at hc₁
  obtain ⟨r, hrel, rfl⟩ := Option.map_eq_some_iff.1 hc₁
  obtain ⟨m₂, hst₂, hR₂, hF₂, hv₂, hrest₂⟩ := writeWord_wa hR hiN
    (t.regs.rip + UInt64.ofNat (encode (Instr.call r)).length)
  obtain ⟨t', e2, hmem2, hw2, hsp2, hrip2⟩ := exec_call (trap := linux.trap oracle) (r := r) hsp
    (by omega) (by rw [show i + 1 - 1 = i by omega, store64_wa hR hiN]; exact hst₂)
  have hst := step_exec (c := cy) hh (by rw [hpc]; simpa using hcode) e2
  rw [show i + 1 - 1 = i by omega] at hsp2
  refine ⟨t', hst, by rw [hrip2, hpc, ← rel32_spec hrel]; rfl, hsp2,
    by rw [hmem2, hv₂, hpc]; rfl, hw2, hmem2 ▸ hF₂, hmem2 ▸ writeWord_wa_low hR hiN hst₂,
    hmem2 ▸ hR₂, fun q hq hne => by rw [hmem2]; exact hrest₂ q hq hne,
    fun y hy => by rw [hmem2]; exact Memory.writeWord_outside hst₂ hy, fun y hy => ?_⟩
  exact exec_gpr (by nofun) e2 _ (fun h => hy (List.mem_singleton.1 h))

/-- `step_callSym_bytes` without the bytes outside the return address. -/
theorem step_callSym {oracle : Oracle} {lo N i cy : Nat} {sym : String} {ag p : UInt64} {refAddr : Asm.Ref → Option UInt64}
    {t : State} (hc : Sel.SeqAt (A := arch) t.mem refAddr p [SI.call (.sym sym)])
    (hag : refAddr (.sym sym) = some ag) (hpc : t.regs.rip = p) (hsp : t.regs.gpr .rsp = wa lo (i + 1))
    (hiN : i < N) (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', M.step oracle (t, cy) = some (t', cy + 1) ∧ t'.regs.rip = ag ∧ t'.regs.gpr .rsp = wa lo i ∧
      word t'.mem lo i = p + UInt64.ofNat (Asm.seqSize arch [SI.call (.sym sym)]) ∧
      t'.world = t.world ∧ Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧ (∀ q, q < N → q ≠ i → word t'.mem lo q = word t.mem lo q) ∧
      ∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r := by
  obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h10⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := cy) hc hag hpc hsp hiN hR hh
  exact ⟨t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

section Laws
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {pl : Plat} {ms : String} {bt : Sel.Bottom}
  {lf : RegAlloc.LiveFn}

/-- `add rsp, 8W; ret` frees a frame of `W` words and returns to the address in the word above
it. -/
theorem run_retTail {oracle : Oracle} {lo N j W cy : Nat} {ra : UInt64} {code : List UInt8} {t : State}
    (hsp : t.regs.gpr .rsp = wa lo j) (hjN : j + W + 1 ≤ N) (hW : 8 * W < 2 ^ 31)
    (hra : word t.mem lo (j + W) = ra) (he : Asm.encodeAll isa (retTail W) = some code)
    (hc : t.mem.CodeAt t.regs.rip code) (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', Sel.Leg (A := arch) linux oracle (SpFrom lo N j) t cy (retTail W).length t' ∧
      t'.regs.rip = ra ∧ t'.regs.gpr .rsp = wa lo (j + W + 1) ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ ∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r := by
  rw [encodeAll_eq] at he
  cases he
  obtain ⟨t3, e3, hmem3, hw3, hsp3, hrip3, hoth3⟩ := exec_addSp (trap := linux.trap oracle)
    (G := W) (n := (encode (Instr.aluRI .add .rsp (UInt32.ofNat (8 * W)))).length) hsp hW
  obtain ⟨t4, e4, hmem4, hw4, hsp4, hrip4, hoth4⟩ := exec_ret (trap := linux.trap oracle)
    (n := (encode Instr.ret).length) hsp3 (by rw [hmem3]; exact load_wa hR (by omega))
  have hst3 := step_exec (c := cy) hh (by simpa [retTail] using (codeAt_append _ _ _ _ hc).1) e3
  have hst4 := step_exec (c := cy + 1) (by rw [hw3]; exact hh)
    (by rw [hrip3, hmem3]; simpa [retTail, UInt64.add_assoc] using (codeAt_append _ _ _ _ hc).2) e4
  refine ⟨t4, (Sel.Leg.one hst3 ⟨j, Nat.le_refl _, by omega, hsp⟩
      ⟨j + W, by omega, by omega, hsp3⟩).trans (Sel.Leg.one hst4 ⟨j + W, by omega, by omega, hsp3⟩
        ⟨j + W + 1, by omega, by omega, hsp4⟩), hrip4.trans hra, hsp4,
    by rw [hmem4, hmem3], by rw [hw4, hw3], fun r hr => by rw [hoth4 r hr, hoth3 r hr]⟩

local notation "Cv" => conv k c mb pl bt lf
local notation "So" => selOps k c mb pl
local notation "Co" => calls k c mb pl

/-- The `call` transfer pushes the return address into the word above the callee frame and jumps
to the callee, keeping every other word and every location register: the `run_xfer` law of x64's
call operations. -/
theorem calls_run_xfer (ha : mb.abi = false) :
    ∀ {oracle : Oracle} {lo N j' W : Nat} {F : Lin.Fn} {g cy : Nat} {ag p : UInt64}
      {refAddr : Asm.Ref → Option UInt64} {t : MState arch.isa.Regs},
    (Co).CBase lo j' W t.regs → SeqAt t.mem refAddr p [(Co).xfer g] →
    refAddr (Asm.Ref.sym (fnSym g)) = some ag → arch.isa.pc t.regs = p →
    frameW (Cv).k (Cv).c F.frame = W → j' + (Cv).next F ≤ N → Region t.mem lo N →
    t.mem.WxorX → t.world.halted = false → (So).Ok t →
    ∃ (t' : MState arch.isa.Regs),
      Leg linux oracle (SpFrom lo N j') t cy 1 t' ∧
      arch.isa.pc t'.regs = ag ∧
      (Co).RaAt lo j' W t' (p + UInt64.ofNat (Asm.seqSize arch [(Co).xfer g])) ∧
      t'.world = t.world ∧
      t.mem.Frame t'.mem ∧
      LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧
      (∀ (q : Nat), q < N → q ≠ j' + W → word t'.mem lo q = word t.mem lo q) ∧
      (∀ (y : Nat), y < (Cv).k + (Cv).c → (So).get t'.regs ((So).preg y) = (So).get t.regs ((So).preg y)) ∧
      ∀ (symTab : String → Option UInt64), (Cv).regOk symTab t.regs → (Cv).regOk symTab t'.regs := by
  intro oracle lo N j' W F g cy ag p ρ t hB hc hag hpc hFW hjN' hR hwx hh _
  have hjN : j' + W < N := by
    simp only [conv_k, conv_c] at hFW; subst hFW; simp only [conv_next, fwX_def ha] at hjN'; omega
  obtain ⟨t', hst, hrip, hsp, hra, hw, hF, hl, hR', hq, hg⟩ :=
    step_callSym (oracle := oracle) (cy := cy) hc hag hpc hB.1 hjN hR hh
  exact ⟨t', Sel.Leg.one hst ⟨j' + W + 1, by omega, by omega, hB.1⟩ ⟨j' + W, by omega, by omega,
    hsp⟩, hrip, ⟨hsp, hra, hB.2⟩, hw, hF, hl, hR', hq,
    fun y _ => hg _ (loc_ne_rsp k y), fun _ _ => KeepsCaller.of_noAbi _ ha⟩

/-- The callee's entry `sub rsp, 8W` makes room for the callee frame below the return address,
keeping memory, the world and every location register: the `run_entry` law of x64's call
operations. -/
theorem calls_run_entry (ha : mb.abi = false) :
    ∀ {oracle : Oracle} {lo N j' W : Nat} {F : Lin.Fn} {cy : Nat} {symTab : String → Option UInt64}
      {ra p : UInt64} {refAddr : Asm.Ref → Option UInt64} {t : MState arch.isa.Regs},
    (Co).RaAt lo j' W t ra → SeqAt t.mem refAddr p ((Co).entry ((Cv).lra F) W) →
    (∀ (s : String), refAddr (Asm.Ref.sym s) = symTab s) → arch.isa.pc t.regs = p →
    (Cv).fnAddr p → (Cv).ok p lo j' → frameW (Cv).k (Cv).c F.frame = W →
    j' + (Cv).next F ≤ N → Region t.mem lo N → t.mem.WxorX → t.world.halted = false →
    ∃ (t' : MState arch.isa.Regs),
      Leg linux oracle (SpFrom lo N j') t cy ((Co).entry ((Cv).lra F) W).length t' ∧
      arch.isa.pc t'.regs = p + UInt64.ofNat (Asm.seqSize arch ((Co).entry ((Cv).lra F) W)) ∧
      arch.isa.sp t'.regs = wa lo j' ∧
      (if (Cv).lra F = true then (Cv).ra t'.regs else word t'.mem lo (j' + W)) = ra ∧
      t'.world = t.world ∧
      t.mem.Frame t'.mem ∧
      LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧
      (∀ (q : Nat), q < N → q ≠ j' + W → word t'.mem lo q = word t.mem lo q) ∧
      (∀ (y : Nat), y < (Cv).k + (Cv).c → (So).get t'.regs ((So).preg y) = (So).get t.regs ((So).preg y)) ∧
      (Cv).regOk symTab t'.regs := by
  intro oracle lo N j' W F cy symTab ra p ρ t hra hc hρ hpc _ _ hFW hjN' hR hwx hh
  have hjN : j' + W < N := by
    simp only [conv_k, conv_c] at hFW; subst hFW; simp only [conv_next, fwX_def ha] at hjN'; omega
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hc
  obtain rfl := resolveAt_ops_inv (is := [Instr.aluRI .sub .rsp (UInt32.ofNat (8 * W))]) he
  have hW : 8 * W < 2 ^ 31 := by have := hra.2.2; omega
  obtain ⟨t₁, e1, hmem1, hw1, hsp1, hrip1⟩ := exec_subSp (trap := linux.trap oracle) (G := W)
    (n := (encode (Instr.aluRI .sub .rsp (UInt32.ofNat (8 * W)))).length) hra.1 hW (by omega)
  have hst := step_exec (c := cy) hh (by rw [show t.regs.rip = p from hpc]; simpa using hecode) e1
  rw [show j' + W - W = j' by omega] at hsp1
  refine ⟨t₁, ⟨Sem.run_one hst, RunAll.one ⟨j' + W, by omega, by omega, hra.1⟩ hst ⟨j', by omega,
      by omega, hsp1⟩⟩, by
      show t₁.regs.rip = _
      rw [hrip1, show t.regs.rip = p from hpc]; simp [calls, Asm.seqSize, SI.size],
    hsp1, by rw [hmem1]; exact hra.2.1, hw1, by rw [hmem1]; exact Memory.Frame.refl _,
    by rw [hmem1]; exact LowSame.refl _ _, by rw [hmem1]; exact hR, fun q _ _ => by rw [hmem1],
    fun y _ => exec_gpr (by nofun) e1 _ (by simp only [Instr.writes, Alu.writes]; exact fun h => loc_ne_rsp k y (List.mem_singleton.1 h)),
    KeepsCaller.of_noAbi _ ha⟩

/-- Storing a result register into a result slot beyond the register locations writes that
slot's frame word and nothing else: the `run_stR` law of x64's call operations. -/
theorem calls_run_stR :
    ∀ {oracle : Oracle} {lo N jc d x : Nat} {r : (So).Reg} {fa : Lin.Fn} {t : MState arch.isa.Regs},
    fa ∈ P.funs → (selector k c mb (lf.live P) pl ms P).fnOk fa = true → (Co).RBase lo jc d t.regs →
    arch.isa.sp t.regs = wa lo jc → (Cv).k + (Cv).c ≤ x → d ≤ x → x < d + (Co).maxRet →
    x < fa.frame → jc + frameW (Cv).k (Cv).c fa.frame ≤ N → Region t.mem lo N →
    t.world.halted = false → (So).Ok t → (So).stOk r →
    ∃ (t' : MState arch.isa.Regs), runIs linux oracle ((Co).stR d x r) t = some t' ∧
      t'.world = t.world ∧
      t.mem.Frame t'.mem ∧
      LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧
      (∀ (q : Nat), q < N →
        word t'.mem lo q = if q = jc + x - (Cv).c then (So).get t.regs r else word t.mem lo q) ∧
      arch.isa.sp t'.regs = arch.isa.sp t.regs ∧
      (So).Ok t' ∧
      (Co).RBase lo jc d t'.regs ∧
      ∀ (r' : (So).Reg), (So).get t'.regs r' = (So).get t.regs r' := by
  intro oracle lo N jc d x r fa t _ hok _ hsp hkx _ _ hx hN hR hh _ _
  simp only [conv_k, conv_c] at hkx hN
  have := (fnOk_iff.1 hok).1.1
  have hxW := Sel.slot_lt_frameW (k := k) (c := c) hx hkx
  obtain ⟨t', e1, hw1, hg1, -, hR1, hF1, hl1, hv1⟩ := exec_store_word (trap := linux.trap oracle)
    (r := r) (q := jc + x - c) (n := (encode (.store (slotMem (x - c)) r)).length) hR hsp
    (slotW_addr (by omega) (by omega)) (by omega)
  exact ⟨t', runIs_one hh e1, hw1, hF1, hl1, hR1, hv1, congrFun hg1 _, trivial, trivial,
    fun r' => congrFun hg1 _⟩

/-- The return tail `add rsp, 8W; ret` pops the frame and returns to the saved return address,
keeping memory, the world, the result registers and the location registers below `k`: the
`run_tail` law of x64's call operations. -/
theorem calls_run_tail (ha : mb.abi = false) :
    ∀ {oracle : Oracle} {lo N j cy : Nat} {ra : UInt64} {fn : Lin.Fn} {code : List UInt8}
      {t : MState arch.isa.Regs} {a : UInt64},
    (selector k c mb (lf.live P) pl ms P).fnOk fn = true → arch.isa.sp t.regs = wa lo j →
    (Cv).ok a lo j → j + (Cv).next fn ≤ N →
    (if (Cv).lra fn = true then (Cv).ra t.regs
      else word t.mem lo (j + frameW (Cv).k (Cv).c fn.frame)) = ra →
    Asm.encodeAll arch.isa ((Co).tail ((Cv).lra fn) (frameW (Cv).k (Cv).c fn.frame)) = some code →
    t.mem.CodeAt (arch.isa.pc t.regs) code → t.mem.WxorX → Region t.mem lo N →
    t.world.halted = false → (So).Ok t → (∀ (t' : MState arch.isa.Regs), arch.isa.pc t'.regs = ra → (So).Ok t') →
    ∃ (t' : MState arch.isa.Regs),
      Leg linux oracle (SpFrom lo N j) t cy ((Co).tail ((Cv).lra fn) (frameW (Cv).k (Cv).c fn.frame)).length t' ∧
      arch.isa.pc t'.regs = ra ∧
      arch.isa.sp t'.regs = wa lo (j + (Cv).next fn) ∧
      t'.mem = t.mem ∧
      t'.world = t.world ∧
      (∀ (i : Nat), i < (Co).maxRet → (So).get t'.regs ((Co).resR i) = (So).get t.regs ((Co).resR i)) ∧
      (∀ (y : Nat), y < (Cv).k → (So).get t'.regs ((So).preg y) = (So).get t.regs ((So).preg y)) ∧
      ∀ (symTab : String → Option UInt64), (Cv).regOk symTab t.regs → (Cv).regOk symTab t'.regs := by
  intro oracle lo N j cy ra fn code t _ hok hsp _ hjN hra he hc _ hR hh _ _
  have := (fnOk_iff.1 hok).1.1
  have := Sel.frameW_le k c fn.frame
  simp only [conv_next, fwX_def ha] at hjN ⊢
  obtain ⟨t', L, h1, h2, h3, h4, h5⟩ := run_retTail (oracle := oracle) (cy := cy) hsp hjN (by omega) hra he hc
    hR hh
  exact ⟨t', L, h1, by rw [h2, Nat.add_assoc], h3, h4, fun i _ => h5 _ (retReg_ne_rsp i),
    fun y _ => h5 _ (loc_ne_rsp k y), fun _ _ => KeepsCaller.of_noAbi _ ha⟩

/-- x64's call operations satisfy the call laws when `r15` is no location's register under the
option `memBase`. -/
theorem calls_laws (hb : mb.memBase = true → k < maxK) (ha : mb.abi = false) :
    (calls k c mb pl).Laws linux (conv k c mb pl bt lf) (selector k c mb (lf.live P) pl ms P) P
      ((counts k c mb (lf.live P) pl).ins P) where
  fw_eq fn := fwX_def ha fn
  raW_eq fn := fwX_def ha fn
  sel_call _ _ _ _ _ _ := by simp [selector, selInstr, ha]
  sel_ret _ _ _ := by simp [selector, selInstr, ha]
  sel_entry _ hc := by simp [selector, ha, hc]; rfl
  cnt_call i pc fn g args d gf hgf := by
    simp only [counts, instrs, conv_k, conv_c, calleeFrame_eq hgf, ha]
    simp [calls]
  cnt_ret i pc fn rl d hrl := by
    simp only [conv_k, conv_c] at hrl ⊢
    simp only [counts, instrs, hrl, Option.getD_some, ha]
    simp [calls]
  retOff _ _ _ _ _ := by simp [conv, ha]
  full := conv_full ha
  ok_call _ _ _ := trivial
  ok_ret _ _ := trivial
  ok_pc _ _ := trivial
  kill_call g args d x h1 h2 := by
    simp only [conv_k, conv_c] at h1 h2
    simp [conv, RegAlloc.Alloc.Classes.across, cls]; omega
  fnOk_ret fn h := (fnOk_iff.1 h).1.2
  tmpA_ld := (free_of : Free k Reg.rax)
  tmpA_ne x _ := loc_ne_rax k x
  tmpR_ld := (free_of : Free k Reg.r11)
  tmpR_st := trivial
  tmpR_ne x _ := loc_ne (r := .r11) rfl
  resR_ld i _ := free_of (retReg_free i)
  resR_st _ _ := trivial
  resR_inj _ _ ha hb h := retReg_inj ha hb h
  resR_tmp i _ := retReg_ne_r11 i
  resR_ne i x _ hx := by
    show retReg i ≠ loc k x
    rw [loc_of_lt (show x < k from hx)]; exact Ne.symm (preg_ne_retReg x i)
  preg_st _ _ := trivial
  srcA_st _ := trivial
  cb_preg _ _ := List.not_mem_nil
  cb_r0 := List.not_mem_nil
  cb_tmpA := List.not_mem_nil
  straight_pre _ _ := by simp [calls]
  straight_stC _ _ _ _ _ := sc1 (by nofun) rfl (fun r h => by simp [Instr.writes] at h)
  straight_ldC _ _ _ _ hr := sc1 (by nofun) rfl (wr1 hr)
  straight_ldF _ _ _ hr := sc1 (by nofun) rfl (wr1 hr)
  straight_srcA _ o := scw fun i hi => ⟨(src_ok k c .rax o i hi).1, (src_ok k c .rax o i hi).2.1, by
    rw [(src_ok k c .rax o i hi).2.2.2]
    exact wr1 free_of⟩
  straight_resPre _ _ := by simp [calls]
  straight_stR _ _ _ _ _ := sc1 (by nofun) rfl (fun r h => by simp [Instr.writes] at h)
  len_mv _ _ := by simp [selOps]
  len_stR _ _ _ := by simp [calls]
  run_pre {oracle lo N j' gf t} hok hsp _ _ _ _ :=
    ⟨t, rfl, rfl, rfl, rfl, trivial, ⟨by rw [conv_next, fwX_def ha] at hsp; exact hsp.trans (by rw [Nat.add_assoc]; rfl), by
      have := (fnOk_iff.1 hok).1.1; have := Sel.frameW_le k c gf.frame
      show 8 * (frameW k c gf.frame + 1) ≤ 2 ^ 31; omega⟩, fun _ _ => rfl⟩
  cbase_keep h hsp _ := ⟨hsp.trans h.1, h.2⟩
  rbase_keep _ _ _ := trivial
  run_stC {oracle lo N j' W x r t} hB hx hjN hR hh _ _ := by
    obtain ⟨t', e1, hw1, hg1, -, hR1, hF1, hl1, hv1⟩ := exec_store_word (trap := linux.trap oracle)
      (r := r) (q := j' + x) (n := (encode (.store (calleeMem W x) r)).length) hR hB.1
      (by rw [calleeMem_addr hB.2 (by omega) hx]; congr 1; omega) (by omega)
    exact ⟨t', runIs_one hh e1, hw1, hF1, hl1, hR1, hv1, congrFun hg1 _, trivial,
      ⟨(congrFun hg1 _).trans hB.1, hB.2⟩, fun y _ => congrFun hg1 _⟩
  run_ldC {oracle lo N j' W x r t} hB hx hjN hR hh _ hr := by
    have e := exec_load_word (trap := linux.trap oracle) (r := r) (q := j' + x)
      (n := (encode (.load r (calleeMem W x))).length) hR hB.1
      (by rw [calleeMem_addr hB.2 (by omega) hx]; congr 1; omega) (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts hr.1 (word t.mem lo (j' + x))
      (encode (.load r (calleeMem W x))).length
    exact ⟨_, runIs_one hh e, h1, h2, h3, trivial, h4, h5⟩
  run_ldF {oracle lo N j x r _ fn t} hok hx hsp _ hjN hR hh _ hr := by
    have := (fnOk_iff.1 hok).1.1
    have e := exec_load_word (trap := linux.trap oracle) (r := r) (q := j + x)
      (n := (encode (.load r (slotMem x))).length) hR hsp (slot_addr (by omega)) (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts hr.1 (word t.mem lo (j + x))
      (encode (.load r (slotMem x))).length
    exact ⟨_, runIs_one hh e, h1, h2, h3, trivial, h4, h5⟩
  run_ldI {oracle r w t} hr hh _ := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts hr.1 w (encode (.movRI r w)).length
    exact ⟨_, runIs_one hh (show exec _ (.movRI r w) _ t = some (State.upd t r w _) from rfl), h1, h2,
      h3, trivial, h4, h5⟩
  run_srcA {oracle AP symTab lo N s m fn f a j t o} hM hok ho hR hw hsp hh _ hK := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_src (oracle := oracle) hM (fnOk_iff.1 hok).1.1
      ⟨hR, hw, hsp, hh⟩ (show Reg.rax ≠ .rsp by decide) ho hK
    exact ⟨t', h1, h2, h3, h4, trivial, h5, h6⟩
  run_resPre {oracle lo N jc d _ fa t} _ _ _ _ _ _ _ _ :=
    ⟨t, rfl, rfl, rfl, rfl, trivial, trivial, fun _ _ => rfl, fun _ _ => rfl⟩
  run_stR := calls_run_stR
  xfer_sym hc := seqAt_callSym hc
  run_xfer := calls_run_xfer ha
  run_entry := calls_run_entry ha
  tail_ne _ := by simp [calls, retTail]
  run_tail := calls_run_tail ha

end Laws

end Millipede.X64
