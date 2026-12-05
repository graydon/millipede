module

public import Millipede.Target.X64.CallLaws

@[expose] public section

/-!
# x64's call operations under the standard convention

The selector builds calls, returns and entries from `abiOps`, and this module proves their laws,
`abiOps_laws`, so that the shared proofs of `call` and `ret` hold of the selected code. A callee's
entry `entryIs` runs `push rbp; mov rbp, rsp; sub rsp, 8W` and stores each preserved register of
its save set into its save word, and its return loads them back before
`add rsp, 8W; pop rbp; ret`.

`run_entryIs` runs the entry, joining `run_fpEntry`, `run_subSp` and `run_saveStores`, and states
its effect as the record `EntryRun`; the call law `abiOps_run_callIn` and the entries of `main`
and of a function called from outside the program use it. `run_abiRetTail` runs the return,
which restores `rbp` from the word above the frame, and feeds `abiOps_run_tailIn`.
-/

namespace Millipede.X64

open Flat (Operand)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa

open Sel

/-! ## The result registers -/

theorem abiRes_mem (i : Nat) : abiRes i ∈ abiRegs := by
  unfold abiRes; rw [List.getD_eq_getElem?_getD]
  cases h : abiRegs[i]? with
  | none => simp [abiRegs]
  | some r => exact List.mem_of_getElem? h

theorem abiRes_ne {r : Reg} (hr : r ∉ abiRegs) (i : Nat) : abiRes i ≠ r :=
  fun h => hr (h ▸ abiRes_mem i)

theorem abiRes_inj {a b : Nat} (ha : a < 8) (hb : b < 8) (h : abiRes a = abiRes b) : a = b := by
  have : ∀ a b : Fin 8, abiRes a = abiRes b → a = b := by decide
  exact congrArg Fin.val (this ⟨a, ha⟩ ⟨b, hb⟩ h)

theorem abiRes_ne_preg (i x : Nat) : abiRes i ≠ preg x := by
  unfold preg; split <;> exact abiRes_ne (by decide) i

theorem seqSize_ops : ∀ L : List Instr, Asm.seqSize arch (ops L) = (L.flatMap encode).length
  | [] => rfl
  | i :: L => by
    show (encode i).length + Asm.seqSize arch (ops L) = _
    rw [seqSize_ops L]; simp


theorem adjSp_length_le (op : Alu) (W : Nat) : (adjSp op W).length ≤ 1 := by
  unfold adjSp; split <;> simp

theorem adjSp_cases (op : Alu) (W : Nat) :
    (adjSp op W = [] ∧ W = 0) ∨ adjSp op W = [.aluRI op .rsp (UInt32.ofNat (8 * W))] := by
  unfold adjSp; split <;> simp_all

/-- A sequence `is` that is `sub rsp, 8W`, or empty when `W = 0`, moves `rsp` down over a frame
of `W` words and keeps memory and every other register. -/
theorem run_subSp {oracle : Oracle} {lo j W cy : Nat} {t : State} {is : List Instr}
    (his : (is = [] ∧ W = 0) ∨ is = [.aluRI .sub .rsp (UInt32.ofNat (8 * W))])
    (hsp : t.regs.gpr .rsp = wa lo (j + W)) (hW : 8 * W < 2 ^ 31)
    (hc : t.mem.CodeAt t.regs.rip (is.flatMap encode)) (hh : t.world.halted = false) :
    ∃ t', Sel.LegE (A := arch) linux oracle
        (fun x => x.regs.gpr .rsp = wa lo (j + W) ∨ x.regs.gpr .rsp = wa lo j)
        (fun x => Sel.NoCall x ∧ x.regs.rip = t.regs.rip ∧ is ≠ []) t cy is.length t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.gpr .rsp = wa lo j ∧
      (∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r) ∧
      t'.regs.rip = t.regs.rip + UInt64.ofNat (is.flatMap encode).length := by
  rcases his with ⟨rfl, rfl⟩ | rfl
  · exact ⟨t, ⟨rfl, Sel.RunAll.zero (Or.inl hsp), fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, rfl, rfl,
      by simpa using hsp, fun _ _ => rfl, by simp⟩
  · obtain ⟨t₁, e1, hmem, hw, hsp1, hrip⟩ := exec_subSp (trap := linux.trap oracle) (G := W)
      (n := (encode (Instr.aluRI .sub .rsp (UInt32.ofNat (8 * W)))).length) hsp hW (by omega)
    rw [show j + W - W = j by omega] at hsp1
    have hc1 : t.mem.CodeAt t.regs.rip (encode (.aluRI .sub .rsp (UInt32.ofNat (8 * W)))) := by
      simpa using hc
    have hst := step_exec (c := cy) hh hc1 e1
    refine ⟨t₁, Sel.LegE.one hst (Or.inl hsp) (Or.inr hsp1) ⟨noCall_codeAt hc1 nofun, rfl, nofun⟩, hmem, hw,
      hsp1, fun r hr => exec_gpr (by nofun) e1 _ (by
        simp only [Instr.writes, Alu.writes]; exact fun h => hr (List.mem_singleton.1 h)),
      by simp [hrip]⟩

/-- The frame record's entry `fpEntry`, with `rsp` at the return-address word `j + W + 1`, pushes
`rbp` into word `j + W`, points `rbp` at that word and keeps memory outside it and every other
register. -/
theorem run_fpEntry {oracle : Oracle} {lo N j W cy : Nat} {t : State}
    (hsp : t.regs.gpr .rsp = wa lo (j + W + 1)) (hjN : j + W + 1 ≤ N)
    (hc : t.mem.CodeAt t.regs.rip (fpEntry.flatMap encode)) (hR : Region t.mem lo N)
    (hwx : t.mem.WxorX) (hh : t.world.halted = false) :
    ∃ t', Sel.LegE (A := arch) linux oracle (SpFrom lo N j) (fun x => Sel.NoCall x ∧
        Sel.PcIn (A := arch) t.regs.rip (fpEntry.flatMap encode).length x) t cy fpEntry.length t' ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = wa lo (j + W) ∧ t'.regs.gpr .rbp = wa lo (j + W) ∧
      (∀ r, r ≠ .rsp → r ≠ .rbp → t'.regs.gpr r = t.regs.gpr r) ∧
      t'.regs.rip = t.regs.rip + UInt64.ofNat (fpEntry.flatMap encode).length ∧
      Region t'.mem lo N ∧ Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      word t'.mem lo (j + W) = t.regs.gpr .rbp ∧
      ∀ q, q < N → q ≠ j + W → word t'.mem lo q = word t.mem lo q := by
  obtain ⟨m', hs, hR', hF, hv, hrest⟩ := store_wa hR (show j + W < N by omega) (t.regs.gpr .rbp)
  obtain ⟨t₁, e1, hmem1, hw1, hsp1, hrip1, hoth1⟩ := exec_push (trap := linux.trap oracle)
    (n := (encode (Instr.push .rbp)).length) (src := .rbp) hsp (by omega)
    (by rw [show j + W + 1 - 1 = j + W by omega]; exact hs)
  rw [show j + W + 1 - 1 = j + W by omega] at hsp1
  have hc' : t.mem.CodeAt t.regs.rip (encode (.push .rbp) ++ encode (.movRR .rbp .rsp)) := by
    simpa [fpEntry] using hc
  obtain ⟨hc1, hc2⟩ := codeAt_append _ _ _ _ hc'
  have hc2' : t₁.mem.CodeAt t₁.regs.rip (encode (.movRR .rbp .rsp)) := by
    rw [hrip1, hmem1]; exact codeAt_frame hwx hF _ _ hc2
  have e2 := exec_mv (trap := linux.trap oracle) (t := t₁) (d := .rbp) (r := .rsp)
    (n := (encode (Instr.movRR .rbp .rsp)).length)
  obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts (t := t₁) (r := .rbp) (by decide) (t₁.regs.gpr .rsp)
    (encode (Instr.movRR .rbp .rsp)).length
  have hst1 := step_exec (c := cy) hh hc1 e1
  have hst2 := step_exec (c := cy + 1) (by rw [hw1]; exact hh) hc2' e2
  have hlen1 : (encode (.push .rbp)).length < (fpEntry.flatMap encode).length := by
    have := (encode_length (.movRR .rbp .rsp)).1; simp [fpEntry]; omega
  have hlen0 : 0 < (fpEntry.flatMap encode).length := by omega
  refine ⟨_, (Sel.LegE.one hst1 ⟨j + W + 1, by omega, hjN, hsp⟩ ⟨j + W, by omega, by omega, hsp1⟩
      ⟨noCall_codeAt hc1 nofun, 0, hlen0, by simp⟩).trans
      (Sel.LegE.one hst2 ⟨j + W, by omega, by omega, hsp1⟩ ⟨j + W, by omega, by omega, h3.trans hsp1⟩
        ⟨noCall_codeAt hc2' nofun, (encode (.push .rbp)).length, hlen1,
          show t₁.regs.rip = _ from hrip1⟩), by rw [h2, hw1], h3.trans hsp1, h4.trans hsp1,
      fun r hr1 hr2 => by rw [h5 r hr2, hoth1 r hr1], ?_, by rw [h1, hmem1]; exact hR',
      by rw [h1, hmem1]; exact hF, by rw [h1, hmem1]; exact store_wa_low hR (by omega) hs,
      by rw [h1, hmem1]; exact hv, fun q hq hne => by rw [h1, hmem1]; exact hrest q hq hne⟩
  show t₁.regs.rip + UInt64.ofNat (encode (Instr.movRR .rbp .rsp)).length = _
  rw [hrip1]; simp [fpEntry, UInt64.add_assoc]

/-- `abiRetTail W` frees a frame of `W` words, restores `rbp` from the word above it and returns
to the address in the word above that. -/
theorem run_abiRetTail {oracle : Oracle} {lo N j W cy : Nat} {ra : UInt64} {t : State}
    (hsp : t.regs.gpr .rsp = wa lo j) (hjN : j + W + 2 ≤ N) (hW : 8 * W < 2 ^ 31)
    (hra : word t.mem lo (j + W + 1) = ra) (hc : t.mem.CodeAt t.regs.rip ((abiRetTail W).flatMap encode))
    (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', Sel.LegE (A := arch) linux oracle (SpFrom lo N j) (fun x => Sel.NoCall x ∧
        Sel.PcIn (A := arch) t.regs.rip ((abiRetTail W).flatMap encode).length x) t cy (abiRetTail W).length t' ∧
      t'.regs.rip = ra ∧ t'.regs.gpr .rsp = wa lo (j + W + 2) ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rbp = word t.mem lo (j + W) ∧
      ∀ r, r ≠ .rsp → r ≠ .rbp → t'.regs.gpr r = t.regs.gpr r := by
  have hc' : t.mem.CodeAt t.regs.rip ((adjSp .add W).flatMap encode ++
      (encode (.pop .rbp) ++ encode .ret)) := by simpa [abiRetTail] using hc
  obtain ⟨hca, hcpr⟩ := codeAt_append _ _ _ _ hc'
  obtain ⟨hcp, hcr⟩ := codeAt_append _ _ _ _ hcpr
  have hlen : ((abiRetTail W).flatMap encode).length = ((adjSp .add W).flatMap encode).length +
      ((encode (.pop .rbp)).length + (encode .ret).length) := by simp [abiRetTail]
  have hp0 := (encode_length (.pop .rbp)).1
  have hr0 := (encode_length .ret).1
  -- `add rsp, 8W`, when the frame has words
  have hA : ∃ t₁, Sel.LegE (A := arch) linux oracle (SpFrom lo N j)
      (fun x => Sel.NoCall x ∧ x.regs.rip = t.regs.rip) t cy (adjSp .add W).length t₁ ∧
      t₁.mem = t.mem ∧ t₁.world = t.world ∧ t₁.regs.gpr .rsp = wa lo (j + W) ∧
      (∀ r, r ≠ .rsp → t₁.regs.gpr r = t.regs.gpr r) ∧
      t₁.regs.rip = t.regs.rip + UInt64.ofNat ((adjSp .add W).flatMap encode).length := by
    rcases adjSp_cases .add W with ⟨he, rfl⟩ | he
    · rw [he]
      exact ⟨t, ⟨rfl, Sel.RunAll.zero ⟨j, Nat.le_refl _, by omega, hsp⟩,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, rfl, rfl, by simpa using hsp, fun _ _ => rfl, by simp⟩
    · rw [he] at hca ⊢
      obtain ⟨t₁, e1, hmem1, hw1, hsp1, hrip1, hoth1⟩ := exec_addSp (trap := linux.trap oracle) (G := W)
        (n := (encode (Instr.aluRI .add .rsp (UInt32.ofNat (8 * W)))).length) hsp hW
      have hc1 : t.mem.CodeAt t.regs.rip (encode (.aluRI .add .rsp (UInt32.ofNat (8 * W)))) := by
        simpa using hca
      exact ⟨t₁, Sel.LegE.one (step_exec (c := cy) hh hc1 e1) ⟨j, Nat.le_refl _, by omega, hsp⟩
        ⟨j + W, by omega, by omega, hsp1⟩ ⟨noCall_codeAt hc1 nofun, rfl⟩, hmem1, hw1, hsp1, hoth1,
        by simp [hrip1]⟩
  obtain ⟨t₁, L1, hmem1, hw1, hsp1, hoth1, hrip1⟩ := hA
  -- `pop rbp`
  obtain ⟨t₂, e2, hmem2, hw2, hsp2, hbp2, hrip2, hoth2⟩ := exec_pop (trap := linux.trap oracle)
    (n := (encode (Instr.pop .rbp)).length) (d := .rbp) (by decide) hsp1
    (by rw [hmem1]; exact load_wa hR (show j + W < N by omega))
  have hc2 : t₁.mem.CodeAt t₁.regs.rip (encode (.pop .rbp)) := by rw [hmem1, hrip1]; exact hcp
  -- `ret`
  obtain ⟨t₃, e3, hmem3, hw3, hsp3, hrip3, hoth3⟩ := exec_ret (trap := linux.trap oracle)
    (n := (encode Instr.ret).length) hsp2 (by rw [hmem2, hmem1]; exact load_wa hR (show j + W + 1 < N by omega))
  have hc3 : t₂.mem.CodeAt t₂.regs.rip (encode .ret) := by
    rw [hmem2, hmem1, hrip2, hrip1]; exact hcr
  have hst2 := step_exec (c := cy + (adjSp .add W).length) (by rw [hw1]; exact hh) hc2 e2
  have hst3 := step_exec (c := cy + (adjSp .add W).length + 1) (by rw [hw2, hw1]; exact hh) hc3 e3
  have L := (Sel.LegE.mono (E' := fun x => Sel.NoCall x ∧
      Sel.PcIn (A := arch) t.regs.rip ((abiRetTail W).flatMap encode).length x) (fun _ h => h)
      (fun x hx => ⟨hx.1, 0, by omega, by rw [show arch.isa.pc x.regs = x.regs.rip from rfl, hx.2]; simp⟩) L1).trans
    ((Sel.LegE.one hst2 ⟨j + W, by omega, by omega, hsp1⟩ ⟨j + W + 1, by omega, by omega, hsp2⟩
      ⟨noCall_codeAt hc2 nofun, ((adjSp .add W).flatMap encode).length, by omega, hrip1⟩).trans
      (Sel.LegE.one hst3 ⟨j + W + 1, by omega, by omega, hsp2⟩ ⟨j + W + 2, by omega, by omega, hsp3⟩
        ⟨noCall_codeAt hc3 nofun, ((adjSp .add W).flatMap encode).length + (encode (.pop .rbp)).length,
          by omega, by
          show t₂.regs.rip = _; rw [hrip2, hrip1, UInt64.add_assoc, ← UInt64.ofNat_add]⟩))
  refine ⟨t₃, by simpa [abiRetTail] using L, by rw [hrip3]; exact hra, hsp3,
    by rw [hmem3, hmem2, hmem1], by rw [hw3, hw2, hw1], by rw [hoth3 _ (by decide), hbp2],
    fun r h1 h2 => by rw [hoth3 r h1, hoth2 r h1 h2, hoth1 r h1]⟩

/-! ## Save and restore sequences -/

/-- The stores of the preserved registers of `ss` into their save words of the frame at stack word
`j`, whose save words start at frame word `sb`, set each of those words and keep every register
and every other word. -/
theorem run_saveStores {oracle : Oracle} {lo N j sb : Nat} :
    ∀ (ss : List Nat) (t : State), (∀ x ∈ ss, 8 * (sb + x) < 2 ^ 31 ∧ j + sb + x < N) →
    t.regs.gpr .rsp = wa lo j → Region t.mem lo N → t.world.halted = false →
    ∃ t', runIs (A := arch) linux oracle (ss.map fun x => Instr.store (slotMem (sb + x)) (preg x)) t = some t' ∧
      t'.world = t.world ∧ t'.regs.gpr = t.regs.gpr ∧ Region t'.mem lo N ∧
      Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      (∀ x ∈ ss, word t'.mem lo (j + sb + x) = t.regs.gpr (preg x)) ∧
      ∀ q, q < N → (∀ x ∈ ss, q ≠ j + sb + x) → word t'.mem lo q = word t.mem lo q
  | [], t, _, _, hR, _ => ⟨t, rfl, rfl, rfl, hR, Memory.Frame.refl _, LowSame.refl _ _,
      by simp, fun _ _ _ => rfl⟩
  | x :: ss, t, hb, hsp, hR, hh => by
    obtain ⟨hx, hxN⟩ := hb x List.mem_cons_self
    obtain ⟨t₁, e1, hw1, hg1, -, hR1, hF1, hl1, hv1⟩ := exec_store_word (trap := linux.trap oracle)
      (r := preg x) (q := j + sb + x) (n := (encode (.store (slotMem (sb + x)) (preg x))).length) hR hsp
      (by rw [slot_addr hx, ← Nat.add_assoc]) hxN
    obtain ⟨t', hr, hw, hg, hR', hF, hl, hv, hq⟩ := run_saveStores ss t₁
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (by rw [hg1]; exact hsp) hR1
      (by rw [hw1]; exact hh)
    refine ⟨t', by rw [List.map_cons, runIs_cons' (i := .store (slotMem (sb + x)) (preg x)) hh e1, hr], hw.trans hw1, hg.trans hg1, hR',
      hF1.trans hF, hl1.trans hl, fun y hy => ?_, fun q hq' hne => ?_⟩
    · by_cases hm : y ∈ ss
      · rw [hv y hm, hg1]
      · obtain rfl : y = x := by simpa [hm] using hy
        rw [hq _ (by omega) (fun z hz he => hm (by rwa [show y = z by omega])), hv1 _ (by omega),
          ite_eq_left rfl]
    · rw [hq q hq' (fun z hz => hne z (List.mem_cons_of_mem _ hz)), hv1 q hq',
        ite_eq_right (hne x List.mem_cons_self)]

/-- The loads of the preserved registers of `ss` from their words of the frame at stack word `j`
set each of those registers and keep memory and every other register. -/
theorem run_restoreLoads {oracle : Oracle} {lo N j sb : Nat} :
    ∀ (ss : List Nat) (t : State), (∀ x ∈ ss, x < maxK ∧ 8 * (sb + x) < 2 ^ 31 ∧ j + sb + x < N) →
    t.regs.gpr .rsp = wa lo j → Region t.mem lo N → t.world.halted = false →
    ∃ t', runIs (A := arch) linux oracle (ss.map fun x => Instr.load (preg x) (slotMem (sb + x))) t = some t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧
      (∀ r, (∀ x ∈ ss, r ≠ preg x) → t'.regs.gpr r = t.regs.gpr r) ∧
      ∀ x ∈ ss, t'.regs.gpr (preg x) = word t.mem lo (j + sb + x)
  | [], t, _, _, _, _ => ⟨t, rfl, rfl, rfl, fun _ _ => rfl, by simp⟩
  | x :: ss, t, hb, hsp, hR, hh => by
    obtain ⟨hxk, hx, hxN⟩ := hb x List.mem_cons_self
    have e1 := exec_load_word (trap := linux.trap oracle) (r := preg x) (q := j + sb + x)
      (n := (encode (.load (preg x) (slotMem (sb + x)))).length) hR hsp
      (by rw [slot_addr hx, ← Nat.add_assoc]) hxN
    obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts (preg_ne (r := .rsp) rfl) (word t.mem lo (j + sb + x))
      (encode (.load (preg x) (slotMem (sb + x)))).length (t := t)
    obtain ⟨t', hr, hm, hw, ho, hv⟩ := run_restoreLoads ss _
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (by rw [h3]; exact hsp) (by rw [h1]; exact hR)
      (by rw [h2]; exact hh)
    refine ⟨t', by rw [List.map_cons, runIs_cons' (i := .load (preg x) (slotMem (sb + x))) hh e1, hr], hm.trans h1, hw.trans h2,
      fun r hr' => ?_, fun y hy => ?_⟩
    · rw [ho r (fun z hz => hr' z (List.mem_cons_of_mem _ hz)), h5 r (hr' x List.mem_cons_self)]
    · by_cases hy' : y ∈ ss
      · rw [hv y hy', h1]
      · obtain rfl : y = x := by simpa [hy'] using hy
        rw [ho _ (fun z hz he => hy' (by
          rwa [preg_inj hxk (hb z (List.mem_cons_of_mem _ hz)).1 he])), h4]

/-- The instructions of the entry of a frame of `W` words with save set `ss` and save words from
frame word `sb` on, which `abiEntry W sb ss` names: the frame record's entry, the `sub rsp` of the
frame and the stores of the save set. -/
def entryIs (W sb : Nat) (ss : List Nat) : List Instr :=
  fpEntry ++ adjSp .sub W ++ ss.map fun x => .store (slotMem (sb + x)) (preg x)

theorem abiEntry_eq (W sb : Nat) (ss : List Nat) : abiEntry W sb ss = ops (entryIs W sb ss) := by
  simp [abiEntry, entryIs, ops]

/-- An entry is the frame record's entry, at most one `sub` and one store per save word. -/
theorem entryIs_length_le (W sb : Nat) (ss : List Nat) :
    (entryIs W sb ss).length ≤ fpEntry.length + 1 + ss.length := by
  have := adjSp_length_le .sub W; simp [entryIs]; omega

/-- What a run of the entry `entryIs W sb ss` of a frame at stack word `j`, from `t` to `t'`, has
done (evidence). -/
structure EntryRun (lo N j W sb : Nat) (ss : List Nat) (t t' : State) : Prop where
  /-- the world is unchanged -/
  world : t'.world = t.world
  /-- `rsp` is at the frame's first word -/
  sp : t'.regs.gpr .rsp = wa lo j
  /-- `rbp` points at the word above the frame, which holds the caller's `rbp` -/
  fp : t'.regs.gpr .rbp = wa lo (j + W)
  /-- every other register is unchanged -/
  regs : ∀ r, r ≠ .rsp → r ≠ .rbp → t'.regs.gpr r = t.regs.gpr r
  /-- the stack window stays readable and writable -/
  region : Region t'.mem lo N
  /-- memory changed only by stores -/
  frame : Memory.Frame t.mem t'.mem
  /-- the bytes below the stack window are unchanged -/
  low : LowSame lo t.mem t'.mem
  /-- the word above the frame holds the caller's `rbp` -/
  saved : word t'.mem lo (j + W) = t.regs.gpr .rbp
  /-- each save word holds its preserved register -/
  saves : ∀ x ∈ ss, word t'.mem lo (j + sb + x) = t.regs.gpr (preg x)
  /-- every other word of the window is unchanged -/
  rest : ∀ q, q < N → q ≠ j + W → (∀ x ∈ ss, q ≠ j + sb + x) → word t'.mem lo q = word t.mem lo q

/-- The entry `entryIs W ss`, run with `rsp` at the return-address word `j + W + 1` above a frame
of `W` words at stack word `j`, passes no call, keeps every state before its end within its code,
falls through and does what `EntryRun` says. The proof joins the legs of the frame record's
entry, the `sub rsp` and the save stores. -/
theorem run_entryIs {oracle : Oracle} {lo N j W sb cy : Nat} {ss : List Nat} {t : State}
    (hss : ∀ x ∈ ss, sb + x < W) (hsp : t.regs.gpr .rsp = wa lo (j + W + 1)) (hjN : j + W + 1 ≤ N)
    (hW : 8 * W < 2 ^ 31) (hc : t.mem.CodeAt t.regs.rip ((entryIs W sb ss).flatMap encode))
    (hR : Region t.mem lo N) (hwx : t.mem.WxorX) (hh : t.world.halted = false) :
    ∃ t', Sel.LegE (A := arch) linux oracle (SpFrom lo N j) (fun x => Sel.NoCall x ∧
        Sel.PcIn (A := arch) t.regs.rip ((entryIs W sb ss).flatMap encode).length x) t cy
        (entryIs W sb ss).length t' ∧
      t'.regs.rip = t.regs.rip + UInt64.ofNat ((entryIs W sb ss).flatMap encode).length ∧
      EntryRun lo N j W sb ss t t' := by
  -- the code of the three legs
  have hc' : t.mem.CodeAt t.regs.rip (fpEntry.flatMap encode ++ ((adjSp .sub W).flatMap encode ++
      (ss.map fun x => Instr.store (slotMem (sb + x)) (preg x)).flatMap encode)) := by
    simpa [entryIs, List.flatMap_append, List.append_assoc] using hc
  obtain ⟨hc1, hc23⟩ := codeAt_append _ _ _ _ hc'
  obtain ⟨hc2, hc3⟩ := codeAt_append _ _ _ _ hc23
  have htot : ((entryIs W sb ss).flatMap encode).length = (fpEntry.flatMap encode).length +
      ((adjSp .sub W).flatMap encode).length +
      ((ss.map fun x => Instr.store (slotMem (sb + x)) (preg x)).flatMap encode).length := by
    simp [entryIs, List.flatMap_append, Nat.add_assoc]
  have hn : (entryIs W sb ss).length = fpEntry.length + (adjSp .sub W).length +
      (ss.map fun x => Instr.store (slotMem (sb + x)) (preg x)).length := by simp [entryIs]; omega
  -- `push rbp; mov rbp, rsp`
  obtain ⟨t₁, L1, hw1, hsp1, hbp1, hg1, hrip1, hR1, hF1, hl1, hv1, hq1⟩ :=
    run_fpEntry (oracle := oracle) (cy := cy) hsp hjN hc1 hR hwx hh
  -- `sub rsp, 8W`
  obtain ⟨t₂, L2, hmem2, hw2, hsp2, hg2, hrip2⟩ := run_subSp (oracle := oracle)
    (cy := cy + fpEntry.length) (adjSp_cases .sub W) hsp1 hW
    (by rw [hrip1]; exact codeAt_frame hwx hF1 _ _ hc2) (by rw [hw1]; exact hh)
  -- the save stores
  have hwx2 : t₂.mem.WxorX := by rw [hmem2]; exact hF1.wxorx hwx
  have hb : ∀ x ∈ ss, 8 * (sb + x) < 2 ^ 31 ∧ j + sb + x < N := fun x hx => by
    have := hss x hx; omega
  obtain ⟨t₃, hr3, hw3, hg3, hR3, hF3, hl3, hv3, hq3⟩ := run_saveStores (oracle := oracle) ss t₂ hb
    hsp2 (by rw [hmem2]; exact hR1) (by rw [hw2, hw1]; exact hh)
  have hc3' : t₂.mem.CodeAt t₂.regs.rip ((ss.map fun x => Instr.store (slotMem (sb + x)) (preg x)).flatMap encode) := by
    rw [hrip2, hrip1, hmem2]
    exact codeAt_frame hwx hF1 _ _ hc3
  have hst : ∀ i ∈ ss.map fun x => Instr.store (slotMem (sb + x)) (preg x),
      i.branches = false ∧ i.keepsSp = true := fun i hi => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi; exact ⟨rfl, by simp [Instr.keepsSp, Instr.writes]⟩
  obtain ⟨hrun3, -, -, hrip3, hall3⟩ := run_straight (oracle := oracle)
    (cy + fpEntry.length + (adjSp .sub W).length) hwx2 hc3' hst hr3
  have hin3 := run_straight_pcIn (oracle := oracle) (cy + fpEntry.length + (adjSp .sub W).length)
    hwx2 hc3' hst hr3
  have L3 : Sel.LegE (A := arch) linux oracle (SpFrom lo N j) (fun x => Sel.NoCall x ∧
      Sel.PcIn (A := arch) t₂.regs.rip ((ss.map fun x => Instr.store (slotMem (sb + x)) (preg x)).flatMap encode).length x)
      t₂ (cy + fpEntry.length + (adjSp .sub W).length) _ t₃ :=
    ⟨hrun3, hall3.mono fun x hx => ⟨j, Nat.le_refl _, by omega, hx.trans hsp2⟩,
      fun k hk u hu => ⟨Sel.RunBefore.of_keep laws hrun3 hall3 k hk u hu, hin3 k hk u hu⟩⟩
  -- the legs joined, each state placed within the entry's code
  have L := (L1.mono (fun _ h => h) (E' := fun x => Sel.NoCall x ∧
      Sel.PcIn (A := arch) t.regs.rip ((entryIs W sb ss).flatMap encode).length x)
      (fun x hx => ⟨hx.1, hx.2.mono (by omega)⟩)).trans
    ((L2.mono (Q' := SpFrom lo N j) (fun x hx => hx.elim (fun h => ⟨j + W, by omega, by omega, h⟩)
        (fun h => ⟨j, by omega, by omega, h⟩))
      (fun x ⟨hx1, hx2, hx3⟩ => ⟨hx1, (fpEntry.flatMap encode).length, by
        rcases adjSp_cases .sub W with ⟨he, -⟩ | he
        · exact absurd he hx3
        · have := (encode_length (.aluRI .sub .rsp (UInt32.ofNat (8 * W)))).1; rw [he, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htot
          omega,
        by rw [show arch.isa.pc x.regs = x.regs.rip from rfl, hx2, hrip1]⟩)).trans
      (L3.mono (fun _ h => h) (fun x hx => ⟨hx.1, by
        have h := hx.2
        rw [hrip2, hrip1, UInt64.add_assoc, ← UInt64.ofNat_add] at h
        exact (h.shift).mono (by omega)⟩)))
  refine ⟨t₃, by rw [hn, Nat.add_assoc]; exact L, ?_, ⟨by rw [hw3, hw2, hw1], by rw [hg3]; exact hsp2,
    by rw [hg3, hg2 _ (by decide)]; exact hbp1, fun r h1 h2 => by rw [hg3, hg2 _ h1, hg1 r h1 h2],
    hR3, hF1.trans (hmem2 ▸ hF3), hl1.trans (hmem2 ▸ hl3), ?_, fun x hx => ?_, fun q hq h1 h2 => ?_⟩⟩
  · rw [hrip3, hrip2, hrip1, htot]; simp [UInt64.add_assoc, UInt64.ofNat_add]
  · rw [hq3 _ (by omega) (fun x hx => by have := hss x hx; omega), hmem2, hv1]
  · rw [hv3 x hx, hg2 _ (preg_ne (r := .rsp) rfl), hg1 _ (preg_ne (r := .rsp) rfl) (preg_ne_rbp _)]
  · rw [hq3 q hq h2, hmem2, hq1 q hq h1]

section Laws
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {pl : Plat} {ms : String} {bt : Sel.Bottom}
  {lf : RegAlloc.LiveFn}

-- Short names for the convention, the selector's operations, the call operations and the selector
-- in the statements of the call laws below.
local notation "Cv" => conv k c mb pl bt lf
local notation "So" => selOps k c mb pl
local notation "Ao" => abiOps k c mb pl
local notation "Sl" => selector k c mb (lf.live P) pl ms P

@[simp] theorem abiOps_entry (r : Bool) (W sb : Nat) (ss : List Nat) :
    (abiOps k c mb pl).entry r W sb ss = abiEntry W sb ss := rfl
@[simp] theorem abiOps_tail (r : Bool) (W sb : Nat) (ss : List Nat) :
    (abiOps k c mb pl).tail r W sb ss = abiTail W sb ss := rfl
@[simp] theorem abiOps_resPre (d : Nat) : (abiOps k c mb pl).resPre d = [] := rfl
@[simp] theorem abiOps_maxRet : (abiOps k c mb pl).maxRet = 8 := rfl

theorem saveList_abi {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) : saveList (conv k c mb pl bt lf) P g = Sel.abiSaveList k P fn := by
  simp [saveList, Sel.abiSaveList, conv, abiSaves, hg]

/-- The saved locations of `g` are preserved locations below its data block. -/
theorem save_bound_off {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {x : Nat}
    (hx : x ∈ saveList (conv k c mb pl bt lf) P g) : x < k ∧ saveBase k c fn + x < dataOff k c fn := by
  have h : x < min k (calleeFrame P g) := (conv k c mb pl bt lf).saves_lt P g x (mem_saveList.1 hx)
  have h' : saveBase k c (calleeFn P g) + x < dataOff k c (calleeFn P g) :=
    (conv k c mb pl bt lf).save_lt P g x (mem_saveList.1 hx)
  rw [calleeFn_eq hg] at h'
  exact ⟨by omega, h'⟩

/-- The saved locations of `g` are preserved locations below its frame of `W` words. -/
theorem save_bound {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {x : Nat}
    (hx : x ∈ saveList (conv k c mb pl bt lf) P g) : x < k ∧ saveBase k c fn + x < abiW k c fn := by
  have := save_bound_off hg hx; have := dataOff_data k c fn; omega

/-- The call transfer, the entry's frame setup and the stores of the save set run as the machine's
    steps, every state after the transfer and before the entry's end lies within the entry: the
    standard-convention `run_call` law of x64's call operations and its `call_in` law. The proof runs
    the transfer, the `sub rsp` and the save stores in turn and joins their legs. -/
theorem abiOps_run_callIn :
    ∀ {oracle : Oracle} {lo N j' g cy : Nat} {gf : Lin.Fn} {ag p : UInt64} {symTab : String → Option
      UInt64} {refAddr refAddr' : Asm.Ref → Option UInt64} {t : MState arch.isa.Regs},
    SeqAt t.mem refAddr p [(Ao).xfer g] →
    refAddr (Asm.Ref.sym (fnSym g)) = some ag →
    SeqAt t.mem refAddr' ag ((Ao).entry ((Ao).record P g) ((Cv).fw gf) ((Cv).saveB gf) (saveList (Cv) P g)) →
    (∀ (s : String), refAddr' (Asm.Ref.sym s) = symTab s) →
    arch.isa.pc t.regs = p →
    (Cv).fnAddr ag →
    (Cv).ok ag lo j' →
    arch.isa.sp t.regs = wa lo (j' + (Cv).next gf) →
    P.funs[g]? = some gf →
    (Sl).fnOk gf = true →
    j' + (Cv).next gf ≤ N →
    Region t.mem lo N →
    t.mem.WxorX →
    t.world.halted = false →
    (So).Ok t →
    (Cv).regOk symTab t.regs →
    (∀ n, 0 < n → n < 1 + ((Ao).entry ((Ao).record P g) ((Cv).fw gf) ((Cv).saveB gf) (saveList (Cv) P g)).length →
        ∀ u, M.run oracle (t, cy) n = some u → Sel.PcIn (A := arch) ag
          (Asm.seqSize arch ((Ao).entry ((Ao).record P g) ((Cv).fw gf) ((Cv).saveB gf) (saveList (Cv) P g))) u.1) ∧
    ∃ (t' : MState arch.isa.Regs),
      Leg linux oracle (SpFrom lo N j') t cy (1 + ((Ao).entry ((Ao).record P g) ((Cv).fw gf) ((Cv).saveB gf) (saveList (Cv) P
        g)).length) t' ∧
      arch.isa.callAt t = some ag ∧
      (∀ n, 0 < n → n < 1 + ((Ao).entry ((Ao).record P g) ((Cv).fw gf) ((Cv).saveB gf) (saveList (Cv) P g)).length →
        ∀ u, M.run oracle (t, cy) n = some u → NoCall (A := arch) u.1) ∧
      arch.isa.pc t'.regs = ag + UInt64.ofNat (Asm.seqSize arch ((Ao).entry ((Ao).record P g) ((Cv).fw gf) ((Cv).saveB gf)
        (saveList (Cv) P g))) ∧
      arch.isa.sp t'.regs = wa lo j' ∧
      (if (Cv).lra gf = true then (Cv).ra t'.regs else word t'.mem lo (j' + (Cv).raW gf)) = p + UInt64.ofNat
        (Asm.seqSize arch [(Ao).xfer g]) ∧
      (∀ (x : Nat), (Cv).saves P g x = true → word t'.mem lo (j' + (Cv).saveB gf + x) =
        (So).get t.regs ((So).preg x)) ∧
      t'.world = t.world ∧
      t.mem.Frame t'.mem ∧
      LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧
      (∀ (q : Nat), q < N → q < j' ∨ j' + (Cv).next gf ≤ q → word t'.mem lo q = word t.mem lo q) ∧
      (∀ (q : Nat), j' + (Cv).off gf ≤ q → q < j' + (Cv).off gf + gf.dataW →
        word t'.mem lo q = word t.mem lo q) ∧
      (∀ (y : Nat), y < (Cv).k + (Cv).c → (So).get t'.regs ((So).preg y) = (So).get t.regs ((So).preg y)) ∧
      (Cv).regOk symTab t'.regs := by
  intro oracle lo N j' g cy gf ag p symTab ρ ρ' t hc hag hent _ hpc _ _ hsp hgf hok hjN hR hwx hh _ hB
  simp only [conv_fw, conv_raW, conv_next, conv_saveB] at hent hsp hjN ⊢
  have hfr := (fnOk_iff.1 hok).1.1
  have hWle : abiW k c gf ≤ gf.frame + gf.dataW + 1 := by
    have := abiW_le k c gf; have := Sel.frameW_le k c gf.frame; have := fnOk_slots hok; omega
  have hW : 8 * abiW k c gf < 2 ^ 31 := by omega
  have hsp' : t.regs.gpr .rsp = wa lo (j' + abiW k c gf + 1 + 1) := hsp
  -- the transfer pushes the return address into word `j' + W + 1`
  obtain ⟨t₁, hst1, hrip1, hsp1, hra1, hw1, hF1, hl1, hR1, hq1, hg1⟩ :=
    step_callSym (oracle := oracle) (cy := cy) hc hag hpc hsp' (by omega) hR hh
  -- the entry: frame record, frame and save stores
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hent
  simp only [abiOps, abiEntry_eq] at he
  obtain rfl := resolveAt_ops_inv he
  have hss : ∀ x ∈ saveList (conv k c mb pl bt lf) P g, saveBase k c gf + x < abiW k c gf :=
    fun x hx => (save_bound hgf hx).2
  obtain ⟨t₂, L2, hrip2, E⟩ := run_entryIs (oracle := oracle) (cy := cy + 1) (j := j') hss hsp1
    (by omega) hW (by rw [hrip1]; exact codeAt_frame hwx hF1 _ _ hecode) hR1 (hF1.wxorx hwx)
    (by rw [hw1]; exact hh)
  have L := (Sel.Leg.one hst1 ⟨j' + abiW k c gf + 2, by omega, by omega, hsp'⟩
      ⟨j' + abiW k c gf + 1, by omega, by omega, hsp1⟩).trans
    (L2.mono (fun _ h => h) (fun _ _ => trivial))
  have hlen : 1 + (entryIs (abiW k c gf) (saveBase k c gf) (saveList (conv k c mb pl bt lf) P g)).length =
      1 + ((abiOps k c mb pl).entry ((abiOps k c mb pl).record P g)
        (abiW k c gf) (saveBase k c gf) (saveList (conv k c mb pl bt lf) P g)).length := by
    simp [abiOps, abiEntry_eq, ops]
  have hsize : Asm.seqSize arch ((abiOps k c mb pl).entry ((abiOps k c mb pl).record P g)
      (abiW k c gf) (saveBase k c gf) (saveList (conv k c mb pl bt lf) P g)) =
      ((entryIs (abiW k c gf) (saveBase k c gf) (saveList (conv k c mb pl bt lf) P g)).flatMap encode).length := by
    simp only [abiOps, abiEntry_eq, seqSize_ops]
  -- the states after the transfer are the entry's, which pass no call and lie within its code
  have hafter : ∀ n, 0 < n → n < 1 + ((abiOps k c mb pl).entry ((abiOps k c mb pl).record P g)
      (abiW k c gf) (saveBase k c gf) (saveList (conv k c mb pl bt lf) P g)).length →
      ∀ u, M.run oracle (t, cy) n = some u → Sel.NoCall (A := arch) u.1 ∧
        Sel.PcIn (A := arch) ag (Asm.seqSize arch ((abiOps k c mb pl).entry
          ((abiOps k c mb pl).record P g) (abiW k c gf) (saveBase k c gf) (saveList (conv k c mb pl bt lf) P g))) u.1 :=
    fun n hn0 hn u hu => by
    obtain ⟨n', rfl⟩ : ∃ n', n = 1 + n' := ⟨n - 1, by omega⟩
    rw [Sem.run_add_of (Sem.run_one hst1)] at hu
    have := L2.quiet n' (by rw [← hlen] at hn; omega) u hu
    rw [hsize, ← hrip1]; exact this
  refine ⟨fun n h1 h2 u hu => (hafter n h1 h2 u hu).2, t₂, hlen ▸ L, callAt_callSym hc hag hpc,
    fun n h1 h2 u hu => (hafter n h1 h2 u hu).1, by rw [hrip2, hrip1, hsize], E.sp, ?_, fun x hx => ?_,
    by rw [E.world, hw1], hF1.trans E.frame, hl1.trans E.low, E.region, fun q hq hout => ?_,
    fun q h1 h2 => ?_, fun y _ => ?_,
    KeepsCaller.of_eq (fun y _ _ => by
      rw [E.regs _ (preg_ne (r := .rsp) rfl) (preg_ne_rbp _), hg1 _ (preg_ne (r := .rsp) rfl)]) hB⟩
  · show word t₂.mem lo (j' + (abiW k c gf + 1)) = _
    rw [show j' + (abiW k c gf + 1) = j' + abiW k c gf + 1 by omega,
      E.rest _ (by omega) (by omega) (fun x hx => by have := hss x hx; omega)]
    exact hra1
  · have hx' := mem_saveList.2 hx
    have hxk := (save_bound hgf hx').1
    show word t₂.mem lo (j' + saveBase k c gf + x) = t.regs.gpr (loc k x)
    rw [loc_of_lt hxk, E.saves x hx', hg1 _ (preg_ne (r := .rsp) rfl)]
  · rw [E.rest q hq (by omega) (fun x hx => by have := hss x hx; omega), hq1 q hq (by omega)]
  · -- the data words lie between the save words and the saved frame pointer
    have hoff : (Cv).off gf = dataOff k c gf := rfl
    have := dataOff_data k c gf
    rw [hoff] at h1 h2
    rw [E.rest q (by omega) (by omega) (fun x hx => by have := save_bound_off hgf hx; omega),
      hq1 q (by omega) (by omega)]
  · show t₂.regs.gpr (loc k y) = t.regs.gpr (loc k y)
    rw [E.regs _ (loc_ne_rsp k y) (loc_ne_rbp k y), hg1 _ (loc_ne_rsp k y)]

/-- The return tail restores the saved registers, pops the frame and returns to the saved return address,
    keeping the result registers and every register location that is not saved, and every state of it
    before its end lies within its code: the `run_tail` law of x64's call operations and its `tail_in`
    law. The proof runs the restore loads and then the return tail. -/
theorem abiOps_run_tailIn :
    ∀ {oracle : Oracle} {lo N j g cy : Nat} {ra : UInt64} {fn : Lin.Fn} {code : List UInt8} {t : MState
      arch.isa.Regs} {a : UInt64},
    P.funs[g]? = some fn →
    (Sl).fnOk fn = true →
    arch.isa.sp t.regs = wa lo j →
    (Cv).ok a lo j →
    j + (Cv).next fn ≤ N →
    (if (Cv).lra fn = true then (Cv).ra t.regs else word t.mem lo (j + (Cv).raW fn)) = ra →
    Asm.encodeAll arch.isa ((Ao).tail ((Ao).record P g) ((Cv).fw fn) ((Cv).saveB fn) (saveList (Cv) P g)) = some code →
    t.mem.CodeAt (arch.isa.pc t.regs) code →
    t.mem.WxorX →
    Region t.mem lo N →
    t.world.halted = false →
    (So).Ok t →
    (∀ (t' : MState arch.isa.Regs), arch.isa.pc t'.regs = ra → (So).Ok t') →
    Sel.RunBefore (A := arch) linux oracle (Sel.PcIn (A := arch) (arch.isa.pc t.regs) code.length) (t, cy)
      ((Ao).tail ((Ao).record P g) ((Cv).fw fn) ((Cv).saveB fn) (saveList (Cv) P g)).length ∧
    ∃ (t' : MState arch.isa.Regs),
      LegE linux oracle (SpFrom lo N j) NoCall t cy ((Ao).tail ((Ao).record P g) ((Cv).fw fn) ((Cv).saveB fn) (saveList (Cv) P g)).length
        t' ∧
      arch.isa.pc t'.regs = ra ∧
      arch.isa.sp t'.regs = wa lo (j + (Cv).next fn) ∧
      t'.mem = t.mem ∧
      t'.world = t.world ∧
      (∀ (i : Nat), i < (Ao).maxRet → (So).get t'.regs ((Ao).resR i) = (So).get t.regs ((Ao).resR i)) ∧
      (∀ (y : Nat), y < (Cv).k → (So).get t'.regs ((So).preg y) = if (Cv).saves P g y = true then word t.mem lo (j
        + (Cv).saveB fn + y) else (So).get t.regs ((So).preg y)) ∧
      (Cv).tailOut lo t.mem j fn t'.regs ∧
      ∀ (symTab : String → Option UInt64), (Cv).regOk symTab t.regs → (Cv).regOk symTab t'.regs := by
  intro oracle lo N j g cy ra fn code t _ hg hok hsp _ hjN hra he hc hwx hR hh _ _
  have hfr := (fnOk_iff.1 hok).1.1
  have hkK := (fnOk_iff.1 hok).2.1.1
  have hWle : abiW k c fn ≤ fn.frame + fn.dataW + 1 := by
    have := abiW_le k c fn; have := Sel.frameW_le k c fn.frame; have := fnOk_slots hok; omega
  simp only [conv_next, conv_raW, conv_fw, conv_saveB] at hjN hra he ⊢
  simp only [abiOps, abiTail] at he ⊢
  rw [encodeAll_eq] at he
  cases he
  rw [List.flatMap_append] at hc
  obtain ⟨hcl, hcr⟩ := codeAt_append _ _ _ _ hc
  have hb : ∀ x ∈ saveList (conv k c mb pl bt lf) P g,
      x < maxK ∧ 8 * (saveBase k c fn + x) < 2 ^ 31 ∧ j + saveBase k c fn + x < N :=
    fun x hx => by have := save_bound hg hx; omega
  obtain ⟨t₁, hr1, hm1, hw1, ho1, hv1⟩ := run_restoreLoads (oracle := oracle) _ t hb hsp hR hh
  obtain ⟨hrun1, -, -, hrip1, hall1⟩ := run_straight (oracle := oracle) cy hwx hcl
    (fun i hi => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi
      exact ⟨rfl, by simpa [Instr.keepsSp, Instr.writes] using (preg_ne (x := x) (r := .rsp) rfl).symm⟩) hr1
  have hsp1 : t₁.regs.gpr .rsp = wa lo j :=
    (ho1 _ fun x _ => (preg_ne (r := .rsp) rfl).symm).trans hsp
  obtain ⟨t₂, L₂, hrip2, hsp2, hm2, hw2, ho2⟩ := run_abiRetTail (oracle := oracle) (ra := ra) (cy := cy +
    (List.map (fun x => Instr.load (preg x) (slotMem (saveBase k c fn + x))) (saveList (conv k c mb pl bt lf) P g)).length)
    hsp1 (by omega) (by omega) (by rw [hm1]; exact hra)
    (by rw [hrip1, hm1]; exact hcr) (by rw [hm1]; exact hR) (by rw [hw1]; exact hh)
  -- the loads lie in the tail's first part and the return in the rest
  have hin : Sel.RunBefore (A := arch) linux oracle (Sel.PcIn (A := arch) t.regs.rip
      ((List.map (fun x => Instr.load (preg x) (slotMem (saveBase k c fn + x))) (saveList (conv k c mb pl bt lf) P g) ++
        abiRetTail (abiW k c fn)).flatMap encode).length) (t, cy)
      ((List.map (fun x => Instr.load (preg x) (slotMem (saveBase k c fn + x))) (saveList (conv k c mb pl bt lf) P g)).length +
        (abiRetTail (abiW k c fn)).length) := by
    rw [List.flatMap_append, List.length_append]
    refine ((run_straight_pcIn cy hwx hcl (fun i hi => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi
      exact ⟨rfl, by simpa [Instr.keepsSp, Instr.writes] using (preg_ne (x := x) (r := .rsp) rfl).symm⟩)
      hr1).mono fun _ h => h.mono (by omega)).add hrun1 (L₂.quiet.mono fun _ h => ?_)
    rw [hrip1] at h; exact h.2.shift
  have L₂' := L₂.mono (fun _ h => h) fun _ h => h.1
  refine ⟨by simpa using hin, t₂, by simpa using (⟨hrun1, hall1.mono fun x hx => ⟨j, by omega, by omega, hx.trans hsp⟩,
      Sel.RunBefore.of_keep laws hrun1 hall1⟩ :
      Sel.LegE (A := arch) linux oracle (SpFrom lo N j) Sel.NoCall t cy _ t₁).trans L₂', hrip2, by
      simpa [Nat.add_assoc] using hsp2, by rw [hm2, hm1], by rw [hw2, hw1],
    fun i _ => ?_, fun y hy => ?_, by show _ = _; rw [ho2.1, hm1], fun _ hB => KeepsCaller.of_eq (fun y hky hy => by
      rw [ho2.2 _ (preg_ne (r := .rsp) rfl) (preg_ne_rbp _)]
      refine ho1 _ fun x hx he => ?_
      have hxk := (save_bound hg hx).1
      have := preg_inj hy (by unfold maxK at hy ⊢; omega) he
      omega) hB⟩
  · show t₂.regs.gpr (abiRes i) = t.regs.gpr (abiRes i)
    rw [ho2.2 _ (abiRes_ne (by decide) i) (abiRes_ne (by decide) i), ho1 _ fun x _ => abiRes_ne_preg i x]
  · show t₂.regs.gpr (loc k y) = if (conv k c mb pl bt lf).saves P g y then _ else t.regs.gpr (loc k y)
    rw [ho2.2 _ (loc_ne_rsp k y) (loc_ne_rbp k y), loc_of_lt (show y < k from hy)]
    split
    · exact hv1 y (mem_saveList.2 ‹_›)
    · refine ho1 _ fun x hx he => ?_
      have hxk := (save_bound hg hx).1
      have hyx : y = x := preg_inj (show y < maxK by have : y < k := hy; omega) (by omega) he
      subst hyx
      exact ‹¬_› (mem_saveList.1 hx)

/-- x64's call operations under the standard convention satisfy its laws. -/
theorem abiOps_laws :
    (abiOps k c mb pl).Laws linux (conv k c mb pl bt lf) (selector k c mb (lf.live P) pl ms P) P
      ((counts k c mb (lf.live P) pl).ins P) where
  sel_call _ _ _ _ _ _ := by simp [selector, selInstr]
  sel_ret _ _ fn hfn := by
    simp only [selector, selInstr, abiRet, AbiOps.retBlock, saveList_abi hfn, conv_k,
      conv_c, abiOps_tail]
    cases h : (abiOps k c mb pl).retLd k c fn.ret <;> simp [ops, selOps]
  sel_entry g fn hg hc := by simp [selector, hc, saveList_abi hg]
  cnt_call i pc fn g args d gf al hgf hal := by
    simp only [conv_k, conv_c, conv_live] at hal ⊢
    have := Sel.abiSaveList_length_le k P gf
    have := adjSp_length_le .sub (abiW k c gf)
    simp [counts, instrs, hgf, hal, saveList_abi hgf, abiEntry, ops, fpEntry]; omega
  cnt_ret i pc fn rl d hfn hrl := by
    simp only [conv_k, conv_c, conv_live] at hrl ⊢
    simp [counts, instrs, hrl, saveList_abi hfn]
  retOff i pc g args d gf al hgf hal := by
    simp only [conv_k, conv_c, conv_live] at hal
    simp [conv, hgf, hal]
  saves := by funext P g x; simp [conv]
  ok_call _ _ _ := trivial
  ok_ret _ _ := trivial
  ok_pc _ _ := trivial
  kill_call g args d x h1 h2 := by
    simp only [conv_k, conv_c, conv_live] at h1 h2
    simp [conv, RegAlloc.Alloc.Classes.across, cls]; omega
  fnOk_ret fn h := (fnOk_iff.1 h).1.2
  nArg_le := Nat.le_refl _
  argR_loc i _ := by show loc k (k + i) = creg i; rw [loc, ite_eq_right (by omega)]; simp
  sretR_shift _ := rfl
  sretR_ne h := by simp [abiOps] at h
  res :=
    { tmpR_ld := (free_of : Free k Reg.r11)
      tmpR_st := trivial
      tmpR_ne := fun x _ => loc_ne (r := .r11) rfl
      resR_ld := fun i _ => ⟨abiRes_ne (r := .rsp) (by decide) i, fun y _ _ => abiRes_ne_preg i y⟩
      resR_st := fun _ _ => trivial
      resR_inj := fun _ _ ha hb h => abiRes_inj ha hb h
      resR_tmp := fun i _ => abiRes_ne (r := .r11) (by decide) i
      resR_ne := fun i x _ hx => by
        show abiRes i ≠ loc k x
        rw [loc_of_lt (show x < k from hx)]; exact abiRes_ne_preg i x
      straight_resPre := fun _ _ => by simp [abiOps, AbiOps.res]
      straight_stR := fun _ _ _ _ _ => sc1 (by nofun) rfl (fun r h => by simp [Instr.writes] at h)
      len_mv := fun _ _ => by simp [selOps]
      len_stR := fun _ _ _ => by simp [abiOps, AbiOps.res]
      rbase_keep := fun _ _ _ => trivial
      run_resPre := fun {oracle lo N jc d _ fa t} _ _ _ _ _ _ _ _ =>
        ⟨t, rfl, rfl, rfl, rfl, trivial, trivial, fun _ _ => rfl, fun _ _ => rfl⟩
      run_stR := fun {oracle lo N jc d x r fa t} _ hok _ hsp hkx _ _ hx hN hR hh _ _ => by
        simp only [conv_k, conv_c] at hkx hN
        have := (fnOk_iff.1 hok).1.1
        have hxW := Sel.slot_lt_frameW (k := k) (c := c) hx hkx
        obtain ⟨t', e1, hw1, hg1, -, hR1, hF1, hl1, hv1⟩ := exec_store_word (trap := linux.trap oracle)
          (r := r) (q := jc + x - (k + c)) (n := (encode (.store (slotMem (x - (k + c))) r)).length)
          hR hsp (slotW_addr (by omega) (by omega)) (by omega)
        exact ⟨t', runIs_one hh e1, hw1, hF1, hl1, hR1, hv1, congrFun hg1 _, trivial, trivial,
          fun r' => congrFun hg1 _⟩ }
  tmpA_ld := (free_of : Free k Reg.rax)
  tmpA_ne x _ := loc_ne_rax k x
  preg_st _ _ := trivial
  straight_ldF _ _ _ hr := sc1 (by nofun) rfl (wr1 hr)
  straight_addrF _ _ _ hr := sc1 (by nofun) rfl (wr1 hr)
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
  xfer_len _ := rfl
  xfer_pos := Nat.succ_pos 4
  xfer_sym hc := seqAt_callSym hc
  run_call hc hag he hs hpc hfa hok hsp hgf hfn hjN hR hwx hh hO hB :=
    (abiOps_run_callIn hc hag he hs hpc hfa hok hsp hgf hfn hjN hR hwx hh hO hB).2
  tail_ne _ _ _ _ := by simp [abiOps, abiTail, abiRetTail]
  run_tail hg hok hsp ha hjN hra he hc hwx hR hh hO hraOk :=
    (abiOps_run_tailIn hg hok hsp ha hjN hra he hc hwx hR hh hO hraOk).2

/-- x64's transfer and return tail run within their code, so its calls and returns run own code. -/
theorem abiOps_ownLaws :
    (abiOps k c mb pl).OwnLaws linux (conv k c mb pl bt lf) (selector k c mb (lf.live P) pl ms P) P where
  call_in hc hag he hs hpc hfa hok hsp hgf hfn hjN hR hwx hh hO hB :=
    (abiOps_run_callIn hc hag he hs hpc hfa hok hsp hgf hfn hjN hR hwx hh hO hB).1
  tail_in hg hok hsp ha hjN hra he hc hwx hR hh hO hraOk :=
    (abiOps_run_tailIn hg hok hsp ha hjN hra he hc hwx hR hh hO hraOk).1

end Laws

end Millipede.X64
