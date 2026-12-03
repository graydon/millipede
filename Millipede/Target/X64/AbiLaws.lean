module

public import Millipede.Target.X64.CallLaws

@[expose] public section

/-!
# x64's call operations under the standard convention

The selector builds calls, returns and entries from `abiOps`, and this module proves their laws,
`abiOps_laws`, so that the shared proofs of `call` and `ret` hold of the selected code. A callee's entry runs
`sub rsp, 8W` and stores each preserved register of its save set into its save word, and its
return loads them back before `add rsp, 8W; ret`.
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

theorem abiEntry_eq (W : Nat) (ss : List Nat) :
    abiEntry W ss = ops (adjSp .sub W ++ ss.map fun x => .store (slotMem x) (preg x)) := by
  simp [abiEntry, ops]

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
        (fun x => x.regs.gpr .rsp = wa lo (j + W) ∨ x.regs.gpr .rsp = wa lo j) Sel.NoCall t cy is.length t' ∧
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
    refine ⟨t₁, Sel.LegE.one hst (Or.inl hsp) (Or.inr hsp1) (noCall_codeAt hc1 nofun), hmem, hw,
      hsp1, fun r hr => exec_gpr (by nofun) e1 _ (by
        simp only [Instr.writes, Alu.writes]; exact fun h => hr (List.mem_singleton.1 h)),
      by simp [hrip]⟩

/-- `abiRetTail W` frees a frame of `W` words and returns to the address in the word above it. -/
theorem run_abiRetTail {oracle : Oracle} {lo N j W cy : Nat} {ra : UInt64} {t : State}
    (hsp : t.regs.gpr .rsp = wa lo j) (hjN : j + W + 1 ≤ N) (hW : 8 * W < 2 ^ 31)
    (hra : word t.mem lo (j + W) = ra) (hc : t.mem.CodeAt t.regs.rip ((abiRetTail W).flatMap encode))
    (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', Sel.LegE (A := arch) linux oracle (SpFrom lo N j) (fun x => Sel.NoCall x ∧
        Sel.PcIn (A := arch) t.regs.rip ((abiRetTail W).flatMap encode).length x) t cy (abiRetTail W).length t' ∧
      t'.regs.rip = ra ∧ t'.regs.gpr .rsp = wa lo (j + W + 1) ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ ∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r := by
  by_cases hW0 : W = 0
  · subst hW0
    obtain ⟨t₁, e1, hmem1, hw1, hsp1, hrip1, hoth1⟩ := exec_ret (trap := linux.trap oracle)
      (n := (encode Instr.ret).length) hsp (load_wa hR (by omega))
    have hc1 : t.mem.CodeAt t.regs.rip (encode .ret) := by simpa [abiRetTail, adjSp] using hc
    have hst := step_exec (c := cy) hh hc1 e1
    exact ⟨t₁, by simpa [abiRetTail, adjSp] using
        (Sel.LegE.one (E := fun x => Sel.NoCall x ∧
          Sel.PcIn (A := arch) t.regs.rip ((abiRetTail 0).flatMap encode).length x) hst ⟨j, Nat.le_refl _, by omega, hsp⟩ ⟨j + 1, by omega, by omega, hsp1⟩
          ⟨noCall_codeAt hc1 nofun, 0, by simp [abiRetTail, adjSp]; exact (encode_length .ret).1, by simp⟩),
      hrip1.trans (by simpa using hra), by simpa using hsp1, hmem1, hw1, hoth1⟩
  · have he : abiRetTail W = retTail W := by simp [abiRetTail, adjSp, hW0, retTail]
    rw [he] at hc ⊢
    exact run_retTail hsp hjN hW hra (encodeAll_eq _) hc hR hh

/-! ## Save and restore sequences -/

/-- The stores of the preserved registers of `ss` into their words of the frame at stack word `j`
set each of those words and keep every register and every other word. -/
theorem run_saveStores {oracle : Oracle} {lo N j : Nat} :
    ∀ (ss : List Nat) (t : State), (∀ x ∈ ss, 8 * x < 2 ^ 31 ∧ j + x < N) →
    t.regs.gpr .rsp = wa lo j → Region t.mem lo N → t.world.halted = false →
    ∃ t', runIs (A := arch) linux oracle (ss.map fun x => Instr.store (slotMem x) (preg x)) t = some t' ∧
      t'.world = t.world ∧ t'.regs.gpr = t.regs.gpr ∧ Region t'.mem lo N ∧
      Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      (∀ x ∈ ss, word t'.mem lo (j + x) = t.regs.gpr (preg x)) ∧
      ∀ q, q < N → (∀ x ∈ ss, q ≠ j + x) → word t'.mem lo q = word t.mem lo q
  | [], t, _, _, hR, _ => ⟨t, rfl, rfl, rfl, hR, Memory.Frame.refl _, LowSame.refl _ _,
      by simp, fun _ _ _ => rfl⟩
  | x :: ss, t, hb, hsp, hR, hh => by
    obtain ⟨hx, hxN⟩ := hb x List.mem_cons_self
    obtain ⟨t₁, e1, hw1, hg1, -, hR1, hF1, hl1, hv1⟩ := exec_store_word (trap := linux.trap oracle)
      (r := preg x) (q := j + x) (n := (encode (.store (slotMem x) (preg x))).length) hR hsp
      (slot_addr hx) hxN
    obtain ⟨t', hr, hw, hg, hR', hF, hl, hv, hq⟩ := run_saveStores ss t₁
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (by rw [hg1]; exact hsp) hR1
      (by rw [hw1]; exact hh)
    refine ⟨t', by rw [List.map_cons, runIs_cons' (i := .store (slotMem x) (preg x)) hh e1, hr], hw.trans hw1, hg.trans hg1, hR',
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
theorem run_restoreLoads {oracle : Oracle} {lo N j : Nat} :
    ∀ (ss : List Nat) (t : State), (∀ x ∈ ss, x < maxK ∧ 8 * x < 2 ^ 31 ∧ j + x < N) →
    t.regs.gpr .rsp = wa lo j → Region t.mem lo N → t.world.halted = false →
    ∃ t', runIs (A := arch) linux oracle (ss.map fun x => Instr.load (preg x) (slotMem x)) t = some t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧
      (∀ r, (∀ x ∈ ss, r ≠ preg x) → t'.regs.gpr r = t.regs.gpr r) ∧
      ∀ x ∈ ss, t'.regs.gpr (preg x) = word t.mem lo (j + x)
  | [], t, _, _, _, _ => ⟨t, rfl, rfl, rfl, fun _ _ => rfl, by simp⟩
  | x :: ss, t, hb, hsp, hR, hh => by
    obtain ⟨hxk, hx, hxN⟩ := hb x List.mem_cons_self
    have e1 := exec_load_word (trap := linux.trap oracle) (r := preg x) (q := j + x)
      (n := (encode (.load (preg x) (slotMem x))).length) hR hsp (slot_addr hx) hxN
    obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts (preg_ne (r := .rsp) rfl) (word t.mem lo (j + x))
      (encode (.load (preg x) (slotMem x))).length (t := t)
    obtain ⟨t', hr, hm, hw, ho, hv⟩ := run_restoreLoads ss _
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (by rw [h3]; exact hsp) (by rw [h1]; exact hR)
      (by rw [h2]; exact hh)
    refine ⟨t', by rw [List.map_cons, runIs_cons' (i := .load (preg x) (slotMem x)) hh e1, hr], hm.trans h1, hw.trans h2,
      fun r hr' => ?_, fun y hy => ?_⟩
    · rw [ho r (fun z hz => hr' z (List.mem_cons_of_mem _ hz)), h5 r (hr' x List.mem_cons_self)]
    · by_cases hy' : y ∈ ss
      · rw [hv y hy', h1]
      · obtain rfl : y = x := by simpa [hy'] using hy
        rw [ho _ (fun z hz he => hy' (by
          rwa [preg_inj hxk (hb z (List.mem_cons_of_mem _ hz)).1 he])), h4]

section Laws
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {pl : Plat} {ms : String} {bt : Sel.Bottom}
  {lf : RegAlloc.LiveFn}

-- Short names for the convention, the selector's operations, the call operations and the selector
-- in the statements of the call laws below.
local notation "Cv" => conv k c mb pl bt lf
local notation "So" => selOps k c mb pl
local notation "Ao" => abiOps k c mb pl
local notation "Sl" => selector k c mb (lf.live P) pl ms P

@[simp] theorem abiOps_entry (r : Bool) (W : Nat) (ss : List Nat) :
    (abiOps k c mb pl).entry r W ss = abiEntry W ss := rfl
@[simp] theorem abiOps_tail (r : Bool) (W : Nat) (ss : List Nat) :
    (abiOps k c mb pl).tail r W ss = abiTail W ss := rfl
@[simp] theorem abiOps_resPre (d : Nat) : (abiOps k c mb pl).resPre d = [] := rfl
@[simp] theorem abiOps_maxRet : (abiOps k c mb pl).maxRet = 8 := rfl

theorem saveList_abi {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) : saveList (conv k c mb pl bt lf) P g = Sel.abiSaveList k P fn := by
  simp [saveList, Sel.abiSaveList, conv, abiSaves, hg]

/-- The saved locations of `g` are preserved locations below its data block. -/
theorem save_bound_off {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {x : Nat}
    (hx : x ∈ saveList (conv k c mb pl bt lf) P g) : x < k ∧ x < dataOff k c fn := by
  have h : x < min k (calleeFrame P g) := (conv k c mb pl bt lf).saves_lt P g x (mem_saveList.1 hx)
  have h' : x < dataOff k c (calleeFn P g) := (conv k c mb pl bt lf).save_lt P g x (mem_saveList.1 hx)
  rw [calleeFn_eq hg] at h'
  exact ⟨by omega, h'⟩

/-- The saved locations of `g` are preserved locations below its frame of `W` words. -/
theorem save_bound {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {x : Nat}
    (hx : x ∈ saveList (conv k c mb pl bt lf) P g) : x < k ∧ x < abiW k c fn := by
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
    SeqAt t.mem refAddr' ag ((Ao).entry ((Ao).record P g) ((Cv).fw gf) (saveList (Cv) P g)) →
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
    (∀ n, 0 < n → n < 1 + ((Ao).entry ((Ao).record P g) ((Cv).fw gf) (saveList (Cv) P g)).length →
        ∀ u, M.run oracle (t, cy) n = some u → Sel.PcIn (A := arch) ag
          (Asm.seqSize arch ((Ao).entry ((Ao).record P g) ((Cv).fw gf) (saveList (Cv) P g))) u.1) ∧
    ∃ (t' : MState arch.isa.Regs),
      Leg linux oracle (SpFrom lo N j') t cy (1 + ((Ao).entry ((Ao).record P g) ((Cv).fw gf) (saveList (Cv) P
        g)).length) t' ∧
      arch.isa.callAt t = some ag ∧
      (∀ n, 0 < n → n < 1 + ((Ao).entry ((Ao).record P g) ((Cv).fw gf) (saveList (Cv) P g)).length →
        ∀ u, M.run oracle (t, cy) n = some u → NoCall (A := arch) u.1) ∧
      arch.isa.pc t'.regs = ag + UInt64.ofNat (Asm.seqSize arch ((Ao).entry ((Ao).record P g) ((Cv).fw gf)
        (saveList (Cv) P g))) ∧
      arch.isa.sp t'.regs = wa lo j' ∧
      (if (Cv).lra gf = true then (Cv).ra t'.regs else word t'.mem lo (j' + (Cv).raW gf)) = p + UInt64.ofNat
        (Asm.seqSize arch [(Ao).xfer g]) ∧
      (∀ (x : Nat), (Cv).saves P g x = true → word t'.mem lo (j' + x) = (So).get t.regs ((So).preg x)) ∧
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
  simp only [conv_fw, conv_raW, conv_next] at hent hsp hjN ⊢
  have hfr := (fnOk_iff.1 hok).1.1
  have hWle : abiW k c gf ≤ gf.frame + gf.dataW + 1 := by
    have := abiW_le k c gf; have := Sel.frameW_le k c gf.frame; have := fnOk_slots hok; omega
  have hW : 8 * abiW k c gf < 2 ^ 31 := by omega
  have hjN' : j' + abiW k c gf < N := Nat.lt_of_succ_le hjN
  have hsp' : t.regs.gpr .rsp = wa lo (j' + abiW k c gf + 1) := hsp
  -- the transfer
  obtain ⟨t₁, hst1, hrip1, hsp1, hra1, hw1, hF1, hl1, hR1, hq1, hg1⟩ :=
    step_callSym (oracle := oracle) (cy := cy) hc hag hpc hsp' hjN' hR hh
  -- the entry's code
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hent
  simp only [abiOps, abiEntry_eq] at he
  obtain rfl := resolveAt_ops_inv he
  have hecode₁ := codeAt_frame hwx hF1 _ _ hecode
  rw [List.flatMap_append] at hecode₁
  obtain ⟨hcs, hcr⟩ := codeAt_append _ _ _ _ hecode₁
  -- `sub rsp, 8W`
  obtain ⟨t₂, L2, hmem2, hw2, hsp2, hg2, hrip2⟩ := run_subSp (oracle := oracle) (cy := cy + 1) (adjSp_cases .sub _) hsp1 hW
    (by rw [hrip1]; exact hcs) (by rw [hw1]; exact hh)
  -- the stores of the save set
  have hb : ∀ x ∈ saveList (conv k c mb pl bt lf) P g, 8 * x < 2 ^ 31 ∧ j' + x < N := fun x hx => by
    have := save_bound hgf hx; omega
  obtain ⟨t₃, hr3, hw3, hg3, hR3, hF3, hl3, hv3, hq3⟩ := run_saveStores (oracle := oracle) _ t₂ hb hsp2
    (by rw [hmem2]; exact hR1) (by rw [hw2, hw1]; exact hh)
  obtain ⟨hrun3, -, -, hrip3, hall3⟩ := run_straight (oracle := oracle) (cy + 1 + (adjSp .sub (abiW k c gf)).length)
    (by rw [hmem2]; exact Memory.Frame.wxorx hF1 hwx) (by rw [hrip2, hmem2, hrip1]; exact hcr)
    (fun i hi => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi; exact ⟨rfl, by simp [Instr.keepsSp, Instr.writes]⟩) hr3
  -- after the transfer, the entry's legs pass no direct call
  have Lpost := (L2.mono (Q' := SpFrom lo N j') (fun x hx => hx.elim
      (fun h => ⟨j' + abiW k c gf, by omega, by omega, h⟩) (fun h => ⟨j', by omega, by omega, h⟩))
      (fun _ h => h)).trans
    (⟨hrun3, hall3.mono fun x hx => ⟨j', by omega, by omega, hx.trans hsp2⟩,
      Sel.RunBefore.of_keep laws hrun3 hall3⟩ :
      Sel.LegE (A := arch) linux oracle (SpFrom lo N j') Sel.NoCall t₂ _ _ t₃)
  have L := (Sel.Leg.one hst1 ⟨j' + abiW k c gf + 1, by omega, by omega, hsp'⟩
      ⟨j' + abiW k c gf, by omega, by omega, hsp1⟩).trans
    (Lpost.mono (fun _ h => h) (fun _ _ => trivial))
  have hlen : 1 + ((adjSp .sub (abiW k c gf)).length + (List.map (fun x => Instr.store (slotMem x) (preg x))
      (saveList (conv k c mb pl bt lf) P g)).length) = 1 + ((abiOps k c mb pl).entry ((abiOps k c mb pl).record P g)
        (abiW k c gf) (saveList (conv k c mb pl bt lf) P g)).length := by
    simp [abiEntry, ops] <;> omega
  have hq₃ : ∀ q, q < N → q ≠ j' + abiW k c gf → (q < j' ∨ j' + abiW k c gf < q) →
      word t₃.mem lo q = word t.mem lo q := fun q hq hne hout => by
    rw [hq3 q hq (fun x hx => by have := save_bound hgf hx; omega), hmem2, hq1 q hq hne]
  have hquiet : ∀ n, 0 < n → n < 1 + ((abiOps k c mb pl).entry ((abiOps k c mb pl).record P g)
      (abiW k c gf) (saveList (conv k c mb pl bt lf) P g)).length →
      ∀ u, M.run oracle (t, cy) n = some u → Sel.NoCall (A := arch) u.1 := fun n hn0 hn u hu => by
    obtain ⟨n', rfl⟩ : ∃ n', n = 1 + n' := ⟨n - 1, by omega⟩
    rw [Sem.run_add_of (Sem.run_one hst1)] at hu
    exact Lpost.quiet n' (by omega) u hu
  -- the states of `sub rsp` and of the stores lie within the entry
  have hentIn : Sel.RunBefore (A := arch) linux oracle (Sel.PcIn (A := arch) ag
      ((adjSp .sub (abiW k c gf) ++ (saveList (conv k c mb pl bt lf) P g).map
        fun x => Instr.store (slotMem x) (preg x)).flatMap encode).length) (t₁, cy + 1)
      ((adjSp .sub (abiW k c gf)).length + (List.map (fun x => Instr.store (slotMem x) (preg x))
        (saveList (conv k c mb pl bt lf) P g)).length) := by
    refine Sel.RunBefore.add (fun i hi u hu => ?_) L2.run ((run_straight_pcIn _
      (by rw [hmem2]; exact Memory.Frame.wxorx hF1 hwx) (by rw [hrip2, hmem2, hrip1]; exact hcr)
      (fun i hi => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi; exact ⟨rfl, by simp [Instr.keepsSp, Instr.writes]⟩)
      hr3).mono fun x hx => ?_)
    · rcases adjSp_cases .sub (abiW k c gf) with ⟨he, -⟩ | he <;> rw [he] at hi ⊢
      · simp at hi
      · obtain rfl : i = 0 := by simpa using hi
        cases hu
        exact ⟨0, by simp only [List.singleton_append, List.flatMap_cons, List.length_append]; have := (encode_length (.aluRI .sub .rsp (UInt32.ofNat (8 * abiW k c gf)))).1; omega,
          by simp [hrip1]⟩
    · rw [hrip2, hrip1] at hx
      rw [List.flatMap_append, List.length_append]
      exact hx.shift
  have hin : ∀ n, 0 < n → n < 1 + ((abiOps k c mb pl).entry ((abiOps k c mb pl).record P g)
      (abiW k c gf) (saveList (conv k c mb pl bt lf) P g)).length →
      ∀ u, M.run oracle (t, cy) n = some u → Sel.PcIn (A := arch) ag (Asm.seqSize arch
        (abiEntry (abiW k c gf) (saveList (conv k c mb pl bt lf) P g))) u.1 := fun n hn0 hn u hu => by
    obtain ⟨n', rfl⟩ : ∃ n', n = 1 + n' := ⟨n - 1, by omega⟩
    rw [Sem.run_add_of (Sem.run_one hst1)] at hu
    rw [abiEntry_eq, seqSize_ops]
    exact hentIn n' (by rw [← hlen] at hn; omega) u hu
  refine ⟨hin, t₃, hlen ▸ L, callAt_callSym hc hag hpc, hquiet, ?_, by show t₃.regs.gpr .rsp = _; rw [hg3]; exact hsp2, ?_, fun x hx => ?_, by rw [hw3, hw2, hw1],
    hF1.trans (hmem2 ▸ hF3), hl1.trans (hmem2 ▸ hl3), hR3, fun q hq hout => ?_, fun q h1 h2 => ?_,
    fun y _ => ?_,
    KeepsCaller.of_eq (fun y _ _ => by
      rw [hg3, hg2 _ (preg_ne (r := .rsp) rfl), hg1 _ (preg_ne (r := .rsp) rfl)]) hB⟩
  · show t₃.regs.rip = ag + UInt64.ofNat (Asm.seqSize arch
      (abiEntry (abiW k c gf) (saveList (conv k c mb pl bt lf) P g)))
    rw [hrip3, hrip2, hrip1, abiEntry_eq, seqSize_ops, List.flatMap_append, List.length_append,
      UInt64.ofNat_add, UInt64.add_assoc]
  · show word t₃.mem lo (j' + abiW k c gf) = _
    rw [hq3 _ (by omega) (fun x hx => by have := save_bound hgf hx; omega), hmem2, hra1]; rfl
  · have hx' := mem_saveList.2 hx
    have hxk := (save_bound hgf hx').1
    show word t₃.mem lo (j' + x) = t.regs.gpr (loc k x)
    rw [loc_of_lt hxk, hv3 x hx', hg2 _ (preg_ne (r := .rsp) rfl), hg1 _ (preg_ne (r := .rsp) rfl)]
  · by_cases hqw : q = j' + abiW k c gf
    · omega
    · exact hq₃ q hq hqw (by omega)
  · -- the data words lie between the save words and the return address
    have hoff : (Cv).off gf = dataOff k c gf := rfl
    have := dataOff_data k c gf
    rw [hoff] at h1 h2
    rw [hq3 q (by omega) (fun x hx => by have := save_bound_off hgf hx; omega), hmem2,
      hq1 q (by omega) (by omega)]
  · show t₃.regs.gpr (loc k y) = t.regs.gpr (loc k y)
    rw [hg3, hg2 _ (loc_ne_rsp k y), hg1 _ (loc_ne_rsp k y)]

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
    Asm.encodeAll arch.isa ((Ao).tail ((Ao).record P g) ((Cv).fw fn) (saveList (Cv) P g)) = some code →
    t.mem.CodeAt (arch.isa.pc t.regs) code →
    t.mem.WxorX →
    Region t.mem lo N →
    t.world.halted = false →
    (So).Ok t →
    (∀ (t' : MState arch.isa.Regs), arch.isa.pc t'.regs = ra → (So).Ok t') →
    Sel.RunBefore (A := arch) linux oracle (Sel.PcIn (A := arch) (arch.isa.pc t.regs) code.length) (t, cy)
      ((Ao).tail ((Ao).record P g) ((Cv).fw fn) (saveList (Cv) P g)).length ∧
    ∃ (t' : MState arch.isa.Regs),
      LegE linux oracle (SpFrom lo N j) NoCall t cy ((Ao).tail ((Ao).record P g) ((Cv).fw fn) (saveList (Cv) P g)).length
        t' ∧
      arch.isa.pc t'.regs = ra ∧
      arch.isa.sp t'.regs = wa lo (j + (Cv).next fn) ∧
      t'.mem = t.mem ∧
      t'.world = t.world ∧
      (∀ (i : Nat), i < (Ao).maxRet → (So).get t'.regs ((Ao).resR i) = (So).get t.regs ((Ao).resR i)) ∧
      (∀ (y : Nat), y < (Cv).k → (So).get t'.regs ((So).preg y) = if (Cv).saves P g y = true then word t.mem lo (j
        + y) else (So).get t.regs ((So).preg y)) ∧
      ∀ (symTab : String → Option UInt64), (Cv).regOk symTab t.regs → (Cv).regOk symTab t'.regs := by
  intro oracle lo N j g cy ra fn code t _ hg hok hsp _ hjN hra he hc hwx hR hh _ _
  have hfr := (fnOk_iff.1 hok).1.1
  have hkK := (fnOk_iff.1 hok).2.1.1
  have hWle : abiW k c fn ≤ fn.frame + fn.dataW + 1 := by
    have := abiW_le k c fn; have := Sel.frameW_le k c fn.frame; have := fnOk_slots hok; omega
  simp only [conv_next, conv_raW, conv_fw] at hjN hra he ⊢
  simp only [abiOps, abiTail] at he ⊢
  rw [encodeAll_eq] at he
  cases he
  rw [List.flatMap_append] at hc
  obtain ⟨hcl, hcr⟩ := codeAt_append _ _ _ _ hc
  have hb : ∀ x ∈ saveList (conv k c mb pl bt lf) P g, x < maxK ∧ 8 * x < 2 ^ 31 ∧ j + x < N :=
    fun x hx => by have := save_bound hg hx; omega
  obtain ⟨t₁, hr1, hm1, hw1, ho1, hv1⟩ := run_restoreLoads (oracle := oracle) _ t hb hsp hR hh
  obtain ⟨hrun1, -, -, hrip1, hall1⟩ := run_straight (oracle := oracle) cy hwx hcl
    (fun i hi => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi
      exact ⟨rfl, by simpa [Instr.keepsSp, Instr.writes] using (preg_ne (x := x) (r := .rsp) rfl).symm⟩) hr1
  have hsp1 : t₁.regs.gpr .rsp = wa lo j :=
    (ho1 _ fun x _ => (preg_ne (r := .rsp) rfl).symm).trans hsp
  obtain ⟨t₂, L₂, hrip2, hsp2, hm2, hw2, ho2⟩ := run_abiRetTail (oracle := oracle) (ra := ra) (cy := cy +
    (List.map (fun x => Instr.load (preg x) (slotMem x)) (saveList (conv k c mb pl bt lf) P g)).length)
    hsp1 (by omega) (by omega) (by rw [hm1]; exact hra)
    (by rw [hrip1, hm1]; exact hcr) (by rw [hm1]; exact hR) (by rw [hw1]; exact hh)
  -- the loads lie in the tail's first part and the return in the rest
  have hin : Sel.RunBefore (A := arch) linux oracle (Sel.PcIn (A := arch) t.regs.rip
      ((List.map (fun x => Instr.load (preg x) (slotMem x)) (saveList (conv k c mb pl bt lf) P g) ++
        abiRetTail (abiW k c fn)).flatMap encode).length) (t, cy)
      ((List.map (fun x => Instr.load (preg x) (slotMem x)) (saveList (conv k c mb pl bt lf) P g)).length +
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
    fun i _ => ?_, fun y hy => ?_, fun _ hB => KeepsCaller.of_eq (fun y hky hy => by
      rw [ho2 _ (preg_ne (r := .rsp) rfl)]
      refine ho1 _ fun x hx he => ?_
      have hxk := (save_bound hg hx).1
      have := preg_inj hy (by unfold maxK at hy ⊢; omega) he
      omega) hB⟩
  · show t₂.regs.gpr (abiRes i) = t.regs.gpr (abiRes i)
    rw [ho2 _ (abiRes_ne (by decide) i), ho1 _ fun x _ => abiRes_ne_preg i x]
  · show t₂.regs.gpr (loc k y) = if (conv k c mb pl bt lf).saves P g y then _ else t.regs.gpr (loc k y)
    rw [ho2 _ (loc_ne_rsp k y), loc_of_lt (show y < k from hy)]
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
    simp [counts, instrs, hgf, hal, saveList_abi hgf, abiEntry, ops]; omega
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
          (r := r) (q := jc + x - c) (n := (encode (.store (slotMem (x - c)) r)).length) hR hsp
          (slotW_addr (by omega) (by omega)) (by omega)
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
  tail_ne _ _ _ := by simp [abiOps, abiTail, abiRetTail]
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
