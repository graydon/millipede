module

public import Millipede.Target.X64.SelectProof
public import Millipede.Target.SelCall

@[expose] public section

/-!
# x64's call operations

x64 addresses a callee's frame of `W` words below `rsp` before the call, at `[rsp - 8(W - x) - 8]`
for word `x`, because `call` pushes the return address into the word right above that frame. The
entry is `sub rsp, 8W`, followed by `lea r15, [rip + mp_mem]` with the option `memBase`, and a
return ends with `add rsp, 8W; ret`. Returned words travel in `rax rcx rdx rsi rdi r8 r9 r10`, and
the moves of the arguments and of the returned words use `rax` and `r11` as temporaries.

This module gives these pieces as the call operations `calls k c mb` and proves their laws,
`calls_laws`, against the selector's own definitions, so the selected code is the code the shared
proofs of `call` and `ret` speak about.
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

/-- The end of an entry sequence, `entryBase mb`, resolved at `p` to `ie`, runs in `ie.length`
steps from a state at `p`. It keeps memory, the world, `rsp` and every register but `r15`, and
with the option `mb` it leaves `&mp_mem` in `r15`. -/
theorem run_entryBase {mb : Bool} {ω : Oracle} {ρ : Asm.Ref → Option UInt64} {p : UInt64}
    {ie : List Instr} {t : State} (he : Asm.resolveAt arch ρ p (entryBase mb) = some ie)
    (hc : t.mem.CodeAt p (ie.flatMap encode)) (hrip : t.regs.rip = p)
    (hh : t.world.halted = false) (cy : Nat) :
    ∃ t', M.run ω (t, cy) ie.length = some (t', cy + ie.length) ∧
      ie.length = (entryBase mb).length ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.rip = p + UInt64.ofNat (Asm.seqSize arch (entryBase mb)) ∧
      (∀ r, (mb = true → r ≠ baseR) → t'.regs.gpr r = t.regs.gpr r) ∧
      (mb = true → ∀ D, ρ (.sym memSym) = some D → t'.regs.gpr baseR = D) ∧
      RunAll ω (fun x => x.regs.gpr .rsp = t.regs.gpr .rsp) (t, cy) ie.length := by
  cases mb with
  | false =>
    simp only [entryBase, Bool.false_eq_true, ite_false, Asm.resolveAt, Option.some.injEq] at he
    subst he
    exact ⟨t, rfl, rfl, rfl, rfl, by simp [hrip, entryBase, Asm.seqSize], fun _ _ => rfl, nofun,
      RunAll.zero rfl⟩
  | true =>
    simp only [entryBase, ite_true] at he
    cases hD : ρ (.sym memSym) with
    | none =>
      obtain ⟨i', is', h₁, -, -⟩ := Asm.resolveAt_cons_inv he
      simp [SI.resolve, hD] at h₁
    | some D =>
      obtain ⟨i', is', h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv he
      cases h₂
      obtain ⟨d, rfl, hd⟩ := resolve_lea_sym hD h₁
      have e7 : (encode (Instr.lea baseR (.rip d))).length = 7 := by
        simp [encode, encW, encModRM, le32]
      have hx : exec (linux.trap ω) (.lea baseR (.rip d)) (encode (.lea baseR (.rip d))).length t =
          some (t.withRegs { t.regs.set baseR (p + 7 + sext32 d) with
            rip := t.regs.rip + UInt64.ofNat 7 }) := by
        rw [exec_lea, e7]; simp [Mem.addr, hrip, UInt64.add_assoc]
      have hst := step_exec (c := cy) hh (by rw [hrip]; simpa using hc) hx
      have e7' : (encode (Instr.lea baseR (.rip 0))).length = 7 := by
        simp [encode, encW, encModRM, le32]
      refine ⟨_, Sem.run_one hst, rfl, rfl, rfl,
        by simp [hrip, entryBase, Asm.seqSize, arch, SI.size, e7'],
        fun r hr => by simp [hr rfl],
        fun _ D' hD' => ?_, RunAll.one rfl hst (by simp)⟩
      cases hD'; simp [hd]

/-! ## The call operations -/

/-- x64's call operations with `k` preserved and `c` caller-saved register locations. -/
def calls (k c : Nat) (mb : Sel.Flags) : CallOps arch (selOps k c mb) where
  pre _ := []
  stC W x r := [.store (calleeMem W x) r]
  ldC W x r := [.load r (calleeMem W x)]
  ldF x r := [.load r (slotMem x)]
  srcA := src k c .rax
  xfer g := .call (.sym (fnSym g))
  entry W := [SI.op (.aluRI .sub .rsp (UInt32.ofNat (8 * W)))] ++ entryBase mb
  tail := retTail
  resR := retReg
  maxRet := 8
  tmpA := .rax
  tmpR := .r11
  resPre _ := []
  stR _ x r := [.store (slotMem (x - c)) r]
  CBase lo j' W r := r.gpr .rsp = wa lo (j' + W + 1) ∧ 8 * (W + 1) ≤ 2 ^ 31
  cbRegs := []
  RaAt lo j' W t ra :=
    t.regs.gpr .rsp = wa lo (j' + W) ∧ word t.mem lo (j' + W) = ra ∧ 8 * (W + 1) ≤ 2 ^ 31
  RBase _ _ _ _ := True

section Eq
variable (k c : Nat) (mb : Sel.Flags)

theorem calls_saves (W : Nat) (keep : Nat → Bool) :
    ∀ x n, x + n ≤ k → (calls k c mb).saves W keep x n = saves W keep x n
  | _, 0, _ => rfl
  | x, n + 1, h => by
    simp only [CallOps.saves, saves, calls_saves W keep (x + 1) n (by omega)]
    show (if keep x then [Instr.store (calleeMem W x) (loc k x)] else []) ++ _ = _
    rw [loc_of_lt (by omega)]

theorem calls_argMems (G : Nat) (ent : Nat → Bool) :
    ∀ (l : Nat) (os : List Operand),
      (calls k c mb).argMems c (Sel.frameW k c G) ent l os = argMems k c G ent l os
  | _, [] => rfl
  | l, o :: os => by
    simp only [CallOps.argMems, argMems, calls_argMems G ent (l + 1) os]; rfl

theorem calls_argReg (G n x : Nat) (o : Operand) :
    (calls k c mb).argReg k c (Sel.frameW k c G) n x o = argReg k c G n x o := by
  cases o with
  | imm w => rfl
  | slot y =>
    simp only [CallOps.argReg, argReg]
    by_cases hy : y < k
    · have e : (selOps k c mb).preg y = preg y := loc_of_lt hy
      simp only [hy, ite_true, e]; rfl
    · simp only [hy, ite_false]; rfl

theorem calls_argRegs (G : Nat) (ent : Nat → Bool) :
    ∀ (l : Nat) (os : List Operand),
      (calls k c mb).argRegs k c (Sel.frameW k c G) ent l os = argRegs k c G ent l os
  | _, [] => rfl
  | l, o :: os => by
    simp only [CallOps.argRegs, argRegs, calls_argRegs G ent (l + 1) os, calls_argReg]

theorem calls_cLoads (G n : Nat) (ent : Nat → Bool) :
    ∀ (l : Nat) (os : List Operand),
      (calls k c mb).cLoads k c (Sel.frameW k c G) n ent l os = cLoads k c G n ent l os
  | _, [] => rfl
  | l, o :: os => by
    simp only [CallOps.cLoads, cLoads, calls_cLoads G n ent (l + 1) os, calls_argReg]

theorem calls_callOps (G : Nat) (args : List Operand) (keep ent : Nat → Bool) :
    (calls k c mb).callOps k c G args keep ent = callOps k c G args keep ent := by
  simp only [CallOps.callOps, callOps, calls_saves k c mb _ keep 0 (min k G) (by omega), calls_argMems,
    calls_argRegs, calls_cLoads, List.map_eq_flatMap]
  rfl

theorem calls_callIs (g G : Nat) (args : List Operand) (keep ent : Nat → Bool) :
    (calls k c mb).callIs k c g G args keep ent = callIs k c g G args keep ent := by
  simp only [CallOps.callIs, callIs, calls_callOps]; rfl

theorem calls_cSeq (G : Nat) (args : List Operand) (ent : Nat → Bool) :
    ((calls k c mb).cSeq k c G args ent).isSome = (cSeq k c G args ent).isSome := rfl

theorem calls_emitW (d : Nat) : (calls k c mb).emitW d = emitW c := by
  funext p
  rcases p with ⟨r | o, r' | o'⟩
  · rfl
  · rfl
  · rcases o with x | w <;> rfl
  · rcases o with x | w <;> rfl

theorem calls_emit : (selOps k c mb).emit = emit k c := by
  funext p
  rcases p with ⟨r | o, r' | o'⟩ <;> rfl

theorem calls_retW (d n : Nat) : (calls k c mb).retW k c d n = retW k c d n := by
  simp only [CallOps.retW, retW, calls_emitW, CallOps.resFuel, resFuel]
  rfl

theorem calls_retLd (os : List Operand) : (calls k c mb).retLd k c os = retLd k c os := by
  simp only [CallOps.retLd, retLd, calls_emit]
  rfl

theorem calls_restores : ∀ x n, x + n ≤ k → (calls k c mb).restores x n = restores x n
  | _, 0, _ => rfl
  | x, n + 1, h => by
    simp only [CallOps.restores, restores, calls_restores (x + 1) n (by omega)]
    show [Instr.load (loc k x) (slotMem x)] ++ _ = _
    rw [loc_of_lt (by omega)]; rfl

end Eq

/-- An instruction that does not branch, is no `syscall` and writes only registers `ld` may
load is straight-line code of the convention. -/
theorem sc1 {k c : Nat} {mb : Bool} {ω : Oracle} {i : Instr} (h1 : i ≠ .syscall)
    (h2 : i.branches = false) (h3 : ∀ r ∈ i.writes, r ≠ .rsp ∧ (mb = true → r ≠ baseR)) :
    ∀ i' ∈ [i], Sel.StraightC (conv k c mb) linux ω i' :=
  scw fun i' hi => by rw [List.mem_singleton.1 hi]; exact ⟨h1, h2, h3⟩

section Laws
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog}

/-- `add rsp, 8W; ret` frees a frame of `W` words and returns to the address in the word above
it. -/
theorem run_retTail {ω : Oracle} {lo N j W cy : Nat} {ra : UInt64} {code : List UInt8} {t : State}
    (hsp : t.regs.gpr .rsp = wa lo j) (hjN : j + W + 1 ≤ N) (hW : 8 * W < 2 ^ 31)
    (hra : word t.mem lo (j + W) = ra) (he : Asm.encodeAll isa (retTail W) = some code)
    (hc : t.mem.CodeAt t.regs.rip code) (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', Sel.Leg (A := arch) linux ω (SpFrom lo N j) t cy (retTail W).length t' ∧
      t'.regs.rip = ra ∧ t'.regs.gpr .rsp = wa lo (j + W + 1) ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ ∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r := by
  rw [encodeAll_eq] at he
  cases he
  obtain ⟨t3, e3, hmem3, hw3, hsp3, hrip3, hoth3⟩ := exec_addSp (trap := linux.trap ω)
    (G := W) (n := (encode (Instr.aluRI .add .rsp (UInt32.ofNat (8 * W)))).length) hsp hW
  obtain ⟨t4, e4, hmem4, hw4, hsp4, hrip4, hoth4⟩ := exec_ret (trap := linux.trap ω)
    (n := (encode Instr.ret).length) hsp3 (by rw [hmem3]; exact load_wa hR (by omega))
  have hst3 := step_exec (c := cy) hh (by simpa [retTail] using (codeAt_append _ _ _ _ hc).1) e3
  have hst4 := step_exec (c := cy + 1) (by rw [hw3]; exact hh)
    (by rw [hrip3, hmem3]; simpa [retTail, UInt64.add_assoc] using (codeAt_append _ _ _ _ hc).2) e4
  refine ⟨t4, (Sel.Leg.one hst3 ⟨j, Nat.le_refl _, by omega, hsp⟩
      ⟨j + W, by omega, by omega, hsp3⟩).trans (Sel.Leg.one hst4 ⟨j + W, by omega, by omega, hsp3⟩
        ⟨j + W + 1, by omega, by omega, hsp4⟩), hrip4.trans hra, hsp4,
    by rw [hmem4, hmem3], by rw [hw4, hw3], fun r hr => by rw [hoth4 r hr, hoth3 r hr]⟩

/-- x64's call operations satisfy the call laws when `r15` is no location's register under the
option `memBase`. -/
theorem calls_laws (hb : mb.memBase = true → k < maxK) :
    (calls k c mb).Laws linux (conv k c mb) (selector k c mb (RegAlloc.Live.of P)) P
      ((counts k c mb (RegAlloc.Live.of P)).ins P) where
  sel_call i pc fn g args d := by
    simp only [selector, selInstr]
    cases P.funs[g]? with
    | none => rfl
    | some gf =>
      simp only [callBlock, CallOps.callBlock, conv_k, conv_c, calls_retW, calls_callIs, calls_cSeq]
      split
      · cases (cSeq k c gf.frame args (RegAlloc.Live.liveIn (RegAlloc.Live.of P) g 0)).isSome <;>
          cases retW k c d gf.ret.length <;> rfl
      · rfl
  sel_ret i pc fn := by
    simp only [selector, selInstr, CallOps.retBlock, conv_k, conv_c, calls_retLd,
      calls_restores k c mb 0 (min k fn.frame) (by omega)]
    cases retLd k c fn.ret <;> rfl
  sel_entry _ := rfl
  cnt_call i pc fn g args d gf hgf := by
    simp only [counts, instrs, conv_k, conv_c, calleeFrame_eq hgf, calls_callOps]
    simp [calls]
    omega
  cnt_ret i pc fn rl d hrl := by
    simp only [conv_k, conv_c, calls_retLd] at hrl ⊢
    simp only [counts, instrs, hrl, Option.getD_some, calls_restores k c mb 0 (min k fn.frame) (by omega)]
    simp [calls, CallOps.resFuel, resFuel]
  retOff i pc g args d := by
    simp only [conv, calls_callIs, callIs]
    rw [Asm.seqSize_append]
    rfl
  phi_next _ := by simp [conv, φ, FrameModel.words]
  ok_call _ _ _ := trivial
  ok_ret _ _ := trivial
  ok_pc _ _ := trivial
  kill_call g args d x h1 h2 := by
    simp only [conv_k, conv_c] at h1 h2
    simp [conv, RegAlloc.Alloc.Classes.across, cls]; omega
  fnOk_ret fn h := (fnOk_iff.1 h).1.2
  tmpA_ld := ⟨show Reg.rax ≠ .rsp by decide, fun _ => show Reg.rax ≠ baseR by decide⟩
  tmpA_ne x _ := loc_ne_rax k x
  tmpR_ld := ⟨show Reg.r11 ≠ .rsp by decide, fun _ => show Reg.r11 ≠ baseR by decide⟩
  tmpR_st := trivial
  tmpR_ne x _ := loc_ne (r := .r11) rfl
  resR_ld i _ := ⟨retReg_ne_rsp i, fun _ => retReg_ne_base i⟩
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
    exact wr1 ⟨show Reg.rax ≠ .rsp by decide, fun _ => show Reg.rax ≠ baseR by decide⟩⟩
  straight_resPre _ _ := by simp [calls]
  straight_stR _ _ _ _ _ := sc1 (by nofun) rfl (fun r h => by simp [Instr.writes] at h)
  len_mv _ _ := by simp [selOps]
  len_stR _ _ _ := by simp [calls]
  run_pre {ω lo N j' gf t} hok hsp _ _ _ _ :=
    ⟨t, rfl, rfl, rfl, rfl, trivial, ⟨hsp, by
      have := (fnOk_iff.1 hok).1.1; have := Sel.frameW_le k c gf.frame
      show 8 * (frameW k c gf.frame + 1) ≤ 2 ^ 31; omega⟩, fun _ _ => rfl⟩
  cbase_keep h hsp _ := ⟨hsp.trans h.1, h.2⟩
  rbase_keep _ _ _ := trivial
  run_stC {ω lo N j' W x r t} hB hx hjN hR hh _ _ := by
    obtain ⟨t', e1, hw1, hg1, -, hR1, hF1, hl1, hv1⟩ := exec_store_word (trap := linux.trap ω)
      (r := r) (q := j' + x) (n := (encode (.store (calleeMem W x) r)).length) hR hB.1
      (by rw [calleeMem_addr hB.2 (by omega) hx]; congr 1; omega) (by omega)
    exact ⟨t', runIs_one hh e1, hw1, hF1, hl1, hR1, hv1, congrFun hg1 _, trivial,
      ⟨(congrFun hg1 _).trans hB.1, hB.2⟩, fun y _ => congrFun hg1 _⟩
  run_ldC {ω lo N j' W x r t} hB hx hjN hR hh _ hr := by
    have e := exec_load_word (trap := linux.trap ω) (r := r) (q := j' + x)
      (n := (encode (.load r (calleeMem W x))).length) hR hB.1
      (by rw [calleeMem_addr hB.2 (by omega) hx]; congr 1; omega) (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts hr.1 (word t.mem lo (j' + x))
      (encode (.load r (calleeMem W x))).length
    exact ⟨_, runIs_one hh e, h1, h2, h3, trivial, h4, h5⟩
  run_ldF {ω lo N j x r _ fn t} hok hx hsp _ hjN hR hh _ hr := by
    have := (fnOk_iff.1 hok).1.1
    have e := exec_load_word (trap := linux.trap ω) (r := r) (q := j + x)
      (n := (encode (.load r (slotMem x))).length) hR hsp (slot_addr (by omega)) (by omega)
    obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts hr.1 (word t.mem lo (j + x))
      (encode (.load r (slotMem x))).length
    exact ⟨_, runIs_one hh e, h1, h2, h3, trivial, h4, h5⟩
  run_ldI {ω r w t} hr hh _ := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := upd_facts hr.1 w (encode (.movRI r w)).length
    exact ⟨_, runIs_one hh (show exec _ (.movRI r w) _ t = some (State.upd t r w _) from rfl), h1, h2,
      h3, trivial, h4, h5⟩
  run_srcA {ω AP σ lo N s m fn f a j t o} hM hok ho hR hw hsp hh _ hK := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_src (ω := ω) hM (fnOk_iff.1 hok).1.1
      ⟨hR, hw, hsp, hh⟩ (show Reg.rax ≠ .rsp by decide) ho hK
    exact ⟨t', h1, h2, h3, h4, trivial, h5, h6⟩
  run_resPre {ω lo N jc d _ fa t} _ _ _ _ _ _ _ _ :=
    ⟨t, rfl, rfl, rfl, rfl, trivial, trivial, fun _ _ => rfl, fun _ _ => rfl⟩
  run_stR {ω lo N jc d x r fa t} _ hok _ hsp hkx _ _ hx hN hR hh _ _ := by
    simp only [conv_k, conv_c] at hkx hN
    have := (fnOk_iff.1 hok).1.1
    have hxW := Sel.slot_lt_frameW (k := k) (c := c) hx hkx
    obtain ⟨t', e1, hw1, hg1, -, hR1, hF1, hl1, hv1⟩ := exec_store_word (trap := linux.trap ω)
      (r := r) (q := jc + x - c) (n := (encode (.store (slotMem (x - c)) r)).length) hR hsp
      (slotW_addr (by omega) (by omega)) (by omega)
    exact ⟨t', runIs_one hh e1, hw1, hF1, hl1, hR1, hv1, congrFun hg1 _, trivial, trivial,
      fun r' => congrFun hg1 _⟩
  run_xfer {ω lo N j' W F g cy ag p ρ t} hB hc hag hpc hFW hjN' hR hwx hh _ := by
    have hjN : j' + W < N := by
      simp only [conv_k, conv_c] at hFW; subst hFW; simp only [conv] at hjN'; omega
    obtain ⟨ins, hr, hcode⟩ := seqAt_x64 hc
    obtain ⟨ic, isc, hc₁, hc₂, rfl⟩ := Asm.resolveAt_cons_inv hr
    cases hc₂
    simp only [calls, SI.resolve, hag, Option.bind_some] at hc₁
    obtain ⟨r, hrel, rfl⟩ := Option.map_eq_some_iff.1 hc₁
    obtain ⟨m₂, hst₂, hR₂, hF₂, hv₂, hrest₂⟩ := writeWord_wa hR (show j' + W < N by omega)
      (t.regs.rip + UInt64.ofNat (encode (Instr.call r)).length)
    obtain ⟨t', e2, hmem2, hw2, hsp2, hrip2⟩ := exec_call (trap := linux.trap ω) (r := r) hB.1
      (by omega) (by rw [show j' + W + 1 - 1 = j' + W by omega, store64_wa hR hjN]; exact hst₂)
    have hst := step_exec (c := cy) hh (by rw [show t.regs.rip = p from hpc]; simpa using hcode) e2
    have hsz : Asm.seqSize arch [(calls k c mb).xfer g] = 5 := rfl
    rw [show j' + W + 1 - 1 = j' + W by omega] at hsp2
    refine ⟨t', Sel.Leg.one hst ⟨j' + W + 1, by omega, by omega, hB.1⟩ ⟨j' + W, by omega, by omega,
        hsp2⟩, by
        show t'.regs.rip = ag
        rw [hrip2, show t.regs.rip = p from hpc, ← rel32_spec hrel]; rfl,
      ⟨hsp2, by rw [hmem2, hv₂, show t.regs.rip = p from hpc, hsz]; rfl, hB.2⟩,
      hw2, hmem2 ▸ hF₂, hmem2 ▸ writeWord_wa_low hR (by omega) hst₂, hmem2 ▸ hR₂,
      fun q hq hne => by rw [hmem2]; exact hrest₂ q hq hne, fun y _ => ?_, fun σ hB' hm D hD => ?_⟩
    · exact exec_gpr (by nofun) e2 _ (fun h => loc_ne_rsp k y (List.mem_singleton.1 h))
    · rw [exec_gpr (by nofun) e2 _ (by simp [Instr.writes])]; exact hB' hm D hD
  run_entry {ω lo N j' W F cy σ ra p ρ t} hra hc hρ hpc _ _ hFW hjN' hR hwx hh := by
    have hjN : j' + W < N := by
      simp only [conv_k, conv_c] at hFW; subst hFW; simp only [conv] at hjN'; omega
    obtain ⟨ie, he, hecode⟩ := seqAt_x64 hc
    obtain ⟨ie₀, ieb, rfl, he₀, heb⟩ := resolveAt_append (A := arch) _ _ _ _ he
    obtain rfl := resolveAt_ops_inv (is := [Instr.aluRI .sub .rsp (UInt32.ofNat (8 * W))]) he₀
    rw [List.flatMap_append] at hecode
    obtain ⟨hec₀, hecb⟩ := codeAt_append _ _ _ _ hecode
    have hW : 8 * W < 2 ^ 31 := by have := hra.2.2; omega
    obtain ⟨t₁, e1, hmem1, hw1, hsp1, hrip1⟩ := exec_subSp (trap := linux.trap ω) (G := W)
      (n := (encode (Instr.aluRI .sub .rsp (UInt32.ofNat (8 * W)))).length) hra.1 hW (by omega)
    have hst := step_exec (c := cy) hh (by rw [show t.regs.rip = p from hpc]; simpa using hec₀) e1
    rw [show j' + W - W = j' by omega] at hsp1
    obtain ⟨t', r2, hlen2, hmem2, hw2, hrip2, hk2, hb2, hall2⟩ := run_entryBase (ω := ω)
      (mb := mb.memBase) heb (by rw [hmem1]; simpa [Asm.seqSize, SI.size] using hecb)
      (by rw [hrip1, show t.regs.rip = p from hpc]; simp [Asm.seqSize, SI.size]) (by rw [hw1]; exact hh) (cy + 1)
    have hsp' : t'.regs.gpr .rsp = wa lo j' := by rw [hk2 _ (fun _ => by decide), hsp1]
    have hlenE : ((calls k c mb).entry W).length = 1 + ieb.length := by
      simp [calls, hlen2]; omega
    refine ⟨t', ⟨?_, ?_⟩, by
        show t'.regs.rip = _
        rw [hrip2, show (calls k c mb).entry W =
          [SI.op (.aluRI .sub .rsp (UInt32.ofNat (8 * W)))] ++ entryBase mb from rfl,
          Asm.seqSize_append, UInt64.ofNat_add, UInt64.add_assoc], hsp', by rw [hmem2, hmem1]; exact hra.2.1, by rw [hw2, hw1],
      by rw [hmem2, hmem1]; exact Memory.Frame.refl _, by rw [hmem2, hmem1]; exact LowSame.refl _ _,
      by rw [hmem2, hmem1]; exact hR, fun q _ _ => by rw [hmem2, hmem1], fun y _ => ?_,
      fun hm D hD => hb2 hm D (by rw [hρ]; exact hD)⟩
    · rw [hlenE, Sem.run_add_of (Sem.run_one hst), r2, Nat.add_assoc]
    · rw [hlenE]
      exact RunAll.add (RunAll.one ⟨j' + W, by omega, by omega, hra.1⟩ hst ⟨j', by omega, by omega,
        hsp1⟩) (Sem.run_one hst) (hall2.mono fun x hx => ⟨j', by omega, by omega, hx.trans hsp1⟩)
    · show t'.regs.gpr (loc k y) = t.regs.gpr (loc k y)
      rw [hk2 _ (fun hm => loc_ne_base (hb hm) y),
        exec_gpr (by nofun) e1 _ (by simp [Instr.writes, Alu.writes])]
  tail_ne _ := by simp [calls, retTail]
  run_tail {ω lo N j cy ra fn code t _} hok hsp _ hjN hra he hc _ hR hh _ := by
    have := (fnOk_iff.1 hok).1.1
    have := Sel.frameW_le k c fn.frame
    obtain ⟨t', L, h1, h2, h3, h4, h5⟩ := run_retTail (ω := ω) (cy := cy) hsp hjN (by omega) hra he hc
      hR hh
    exact ⟨t', L, h1, h2, h3, h4, fun i _ => h5 _ (retReg_ne_rsp i),
      fun y _ => h5 _ (loc_ne_rsp k y), fun σ hB hm D hD => by
        rw [h5 _ (by decide)]; exact hB hm D hD⟩

end Laws

end Millipede.X64
