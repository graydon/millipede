module

public import Millipede.Link.X64Abi
public import Millipede.Target.X64.SelectProof

@[expose] public section

/-!
# The contract of an entry stub

C calls a function of a module through its entry stub `X64.cStub`, because the function takes its
region base as a hidden argument word after its word parameters. The stub puts the address `D` of
the data region in that argument's register and jumps to the function. Its contract is the
function's with one argument word fewer: the region base is `D`, so the stub owns the bytes of the
function's memory need from `D` as data it may write, and its meaning, bound and precondition are
the function's at the arguments followed by `D`, the bound plus the stub's two instructions.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-- The signature of the stub of a function with signature `sg`, whose region base is the last of
its argument words, when the data region is at `D`. -/
def Sig.stub (sg : Sig) (D : UInt64) : Sig :=
  { args := sg.args - 1, rets := sg.rets, stack := sg.stack, memNeed := 0,
    data := fun vs => (D, sg.memNeed) :: sg.data (vs ++ [D]),
    cost := fun oracle _ vs h w => sg.cost oracle D (vs ++ [D]) h w + 2, low := fun _ => sg.low D,
    reads := sg.reads, pre := fun oracle _ vs h w => sg.pre oracle D (vs ++ [D]) h w }

/-- The meaning of the stub of a function with meaning `F` when the data region is at `D`. -/
def stubMeaning (F : Meaning) (D : UInt64) : Meaning :=
  fun oracle _ vs h w => F oracle D (vs ++ [D]) h w

/-- The register in which the module compile's stub of a function with `q` word parameters puts
the region base is the register of argument word `q`. -/
theorem stub_reg {q : Nat} (hq : q < 6) :
    Millipede.X64.creg (Compile.x64Args.getD q 0) = argReg q := by
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- A run counted from clock `c₀ + d` is the run counted from `c₀`, `d` ticks later. -/
theorem run_clock {oracle : Oracle} (d : Nat) : ∀ (n : Nat) (t t' : Millipede.X64.M.State),
    Millipede.X64.M.run oracle t n = some t' →
      Millipede.X64.M.run oracle (t.1, t.2 + d) n = some (t'.1, t'.2 + d)
  | 0, _, _, h => by cases h; rfl
  | n + 1, t, t', h => by
    change (Millipede.X64.M.step oracle t).bind (fun x => Millipede.X64.M.run oracle x n) = _ at h
    change (Millipede.X64.M.step oracle (t.1, t.2 + d)).bind (fun x => Millipede.X64.M.run oracle x n) = _
    by_cases hh : t.1.world.halted = true
    · have e1 : Millipede.X64.M.step oracle t = some t := by simp [Millipede.X64.M, Asm.msem, hh]
      have e2 : Millipede.X64.M.step oracle (t.1, t.2 + d) = some (t.1, t.2 + d) := by
        simp [Millipede.X64.M, Asm.msem, hh]
      simp only [e1, e2, Option.bind_some] at h ⊢
      exact run_clock d n t t' h
    · cases hs : Isa.step Millipede.X64.isa (Millipede.X64.linux.trap oracle) t.1 with
      | none =>
        have e : Millipede.X64.M.step oracle t = none := by simp [Millipede.X64.M, Asm.msem, hh, hs]
        simp [e] at h
      | some x' =>
        have e1 : Millipede.X64.M.step oracle t = some (x', t.2 + 1) := by
          simp [Millipede.X64.M, Asm.msem, hh, hs]
        have e2 : Millipede.X64.M.step oracle (t.1, t.2 + d) = some (x', t.2 + 1 + d) := by
          simp [Millipede.X64.M, Asm.msem, hh, hs]; omega
        simp only [e1, e2] at h ⊢
        exact run_clock d n _ t' h

/-- No argument register is `rsp`. -/
theorem argReg_ne_rsp (i : Nat) : argReg i ≠ .rsp := by
  unfold argReg argRegs
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _ + 6 => simp

/-- Distinct argument words below six are in distinct registers. -/
theorem argReg_ne {i j : Nat} (hi : i < 6) (hj : j < 6) (h : i ≠ j) : argReg i ≠ argReg j := by
  unfold argReg argRegs
  match i, j, hi, hj with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ | 4, 4, _, _ | 5, 5, _, _ => exact absurd rfl h
  | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 0, 4, _, _ | 0, 5, _, _ => decide
  | 1, 0, _, _ | 1, 2, _, _ | 1, 3, _, _ | 1, 4, _, _ | 1, 5, _, _ => decide
  | 2, 0, _, _ | 2, 1, _, _ | 2, 3, _, _ | 2, 4, _, _ | 2, 5, _, _ => decide
  | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ | 3, 4, _, _ | 3, 5, _, _ => decide
  | 4, 0, _, _ | 4, 1, _, _ | 4, 2, _, _ | 4, 3, _, _ | 4, 5, _, _ => decide
  | 5, 0, _, _ | 5, 1, _, _ | 5, 2, _, _ | 5, 3, _, _ | 5, 4, _, _ => decide

/-- No preserved register is the register of an argument word below six. -/
theorem saved_ne_argReg {r : Reg} (hr : r ∈ savedRegs) {i : Nat} (hi : i < 6) : r ≠ argReg i := by
  unfold argReg argRegs
  simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- From the stub's address, its `lea` and `jmp` run in two machine steps to the function's
address with the data region's address in `r`, and memory, the world and every other register
unchanged. The state after the `lea` has `rsp` unchanged too. -/
theorem stub_run {symTab : String → Option UInt64} {name body : String} {r : Reg} (hr : r ≠ .rsp)
    {m b D : UInt64} {oracle : Oracle} {s : Millipede.X64.State}
    (hL : ({ funs := [Millipede.X64.cStub name body r], data := [], main := 0, bss := [] } :
      Asm.Prog Millipede.X64.arch).Loaded symTab s.mem)
    (hm : symTab name = some m) (hb : symTab body = some b) (hD : symTab Sel.memSym = some D)
    (hpc : s.regs.rip = m) (hh : s.world.halted = false) :
    ∃ s₂ : Millipede.X64.State, Millipede.X64.M.run oracle (s, 0) 2 = some (s₂, 2) ∧ s₂.mem = s.mem ∧
      s₂.world = s.world ∧ s₂.regs.rip = b ∧ s₂.regs.gpr r = D ∧
      (∀ r', r' ≠ r → s₂.regs.gpr r' = s.regs.gpr r') ∧
      ∀ t, Millipede.X64.M.run oracle (s, 0) 1 = some t → t.1.regs.gpr .rsp = s.regs.gpr .rsp := by
  obtain ⟨a, ha, hseq, -⟩ := Sel.fn_code Millipede.X64.asmLaws hL (List.mem_singleton_self _) hm
  rw [show (Millipede.X64.cStub name body r).name = name from rfl, hm] at ha
  cases ha
  obtain ⟨ins, hres, hcode⟩ := Millipede.X64.seqAt_x64 hseq
  obtain ⟨i₁, is₁, h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv hres
  obtain ⟨d, rfl, hd⟩ := Millipede.X64.resolve_lea_sym (by simpa [Asm.Fn.refAddr] using hD) h₁
  obtain ⟨i₂, is₂, h₃, h₄, rfl⟩ := Asm.resolveAt_cons_inv h₂
  simp only [Asm.resolveAt, Option.some.injEq] at h₄
  subst h₄
  have e7 : ∀ x, (Millipede.X64.encode (.lea r (.rip x))).length = 7 := fun _ => by
    simp [Millipede.X64.encode, Millipede.X64.encW, Millipede.X64.encModRM, Millipede.X64.le32]
  obtain ⟨j, hj, rfl⟩ : ∃ j, Millipede.X64.rel32 b (m + 7 + 5) = some j ∧ i₂ = .jmp j := by
    simp only [Millipede.X64.arch, Millipede.X64.SI.resolve, Asm.Fn.refAddr, hb,
      Option.bind_some] at h₃
    obtain ⟨j, h1, h2⟩ := Option.map_eq_some_iff.mp h₃
    exact ⟨j, by simpa [Millipede.X64.SI.size, e7] using h1, h2.symm⟩
  have hcode' : s.mem.CodeAt m
      (Millipede.X64.encode (.lea r (.rip d)) ++ Millipede.X64.encode (.jmp j)) := hcode
  obtain ⟨hc1, hc2⟩ := Sel.codeAt_append _ _ _ _ hcode'
  rw [e7] at hc2
  have hpc' : Millipede.X64.arch.isa.pc s.regs = m := hpc
  let s₁ : Millipede.X64.State := Millipede.X64.State.withRegs s
    { s.regs.set r ((Millipede.X64.Mem.rip d).addr s.regs (s.regs.rip + 7)) with
      rip := s.regs.rip + 7 }
  have hst1 : Millipede.X64.M.step oracle (s, 0) = some (s₁, 1) :=
    Sel.step_exec (A := Millipede.X64.arch) Millipede.X64.linux Millipede.X64.laws (oracle := oracle)
      (c := 0) (i := .lea r (.rip d)) hh rfl (by rw [hpc']; exact hc1)
      (by rw [e7]; exact Millipede.X64.exec_lea (trap := Millipede.X64.linux.trap oracle) _)
  have hadr : s.regs.rip + 7 + UInt64.ofNat (Millipede.X64.encode (.jmp j)).length +
      Millipede.X64.sext32 j = b := by
    rw [hpc, ← Millipede.X64.rel32_spec hj]; rfl
  have hst2 : Millipede.X64.M.step oracle (s₁, 1) = some (Millipede.X64.State.jump s₁ b, 2) := by
    have := Sel.step_exec (A := Millipede.X64.arch) Millipede.X64.linux Millipede.X64.laws (oracle := oracle)
      (c := 1) (s := s₁) (i := .jmp j) hh rfl
      (by show s.mem.CodeAt (s.regs.rip + 7) _; rw [hpc]; exact hc2) rfl
    rw [← hadr]; exact this
  refine ⟨Millipede.X64.State.jump s₁ b, (Sem.run_add_of (Sem.run_one hst1) 1).trans (Sem.run_one hst2),
    rfl, rfl, rfl, ?_, fun r' h' => ?_, fun t ht => ?_⟩
  · show (s.regs.set r _).gpr r = D
    simp [Millipede.X64.Mem.addr, hpc, ← hd]
  · show (s.regs.set r _).gpr r' = _
    simp [h']
  · rw [Sem.run_one hst1] at ht
    cases ht
    show (s.regs.set r _).gpr .rsp = _
    simp [Ne.symm hr]

/-- The stub of a function that meets the contract with signature `sg` and meaning `F`, whose
region base is its last argument word, meets the contract with `sg.stub D` and `stubMeaning F D`
when it is loaded at `m`, the function at `b` and the data region at `D`. -/
theorem stub_spec {Ctx : Memory → Prop} {sg : Sig} {F : Meaning} {name body : String}
    {symTab : String → Option UInt64} {m b D : UInt64}
    (h0 : 0 < sg.args) (h6 : sg.args ≤ 6) (hbase : sg.base = .arg (sg.args - 1))
    (hm : symTab name = some m) (hb : symTab body = some b) (hD : symTab Sel.memSym = some D)
    (hL : ∀ mem, Ctx mem →
      ({ funs := [Millipede.X64.cStub name body (argReg (sg.args - 1))], data := [], main := 0,
         bss := [] } : Asm.Prog Millipede.X64.arch).Loaded symTab mem)
    (H : Spec Ctx sg b F) : Spec Ctx (sg.stub D) m (stubMeaning F D) := by
  intro oracle vs s hc hp hpre
  have hr := argReg_ne_rsp (sg.args - 1)
  obtain ⟨s₂, hrun2, hmem, hw, hpc, hrD, hother, hmid⟩ :=
    stub_run (oracle := oracle) hr (hL _ hc) hm hb hD hp.pc hp.running
  have hsp : s₂.regs.gpr .rsp = s.regs.gpr .rsp := hother _ hr.symm
  have hvs : vs.length = sg.args - 1 := hp.len
  have hbase2 : sg.baseOf s₂.regs (vs ++ [D]) = D := by
    simp [Sig.baseOf, hbase, ← hvs]
  have hown : ∀ a, sg.Owned D (vs ++ [D]) a →
      (sg.stub D).Owned ((sg.stub D).baseOf s.regs vs) vs a := by
    intro a h
    right
    rcases h with h | ⟨q, hq, h⟩
    · exact ⟨(D, sg.memNeed), by simp [Sig.stub], h⟩
    · exact ⟨q, by simp [Sig.stub, hq], h⟩
  have hp2 : Pre sg b (vs ++ [D]) s₂ :=
    { pc := hpc
      align := by rw [hsp]; exact hp.align
      len := by simp only [List.length_append, List.length_singleton, hvs]; omega
      argv := fun i hi hr => by
        by_cases hiv : i < vs.length
        · rw [List.getElem_append_left hiv, hother _ (argReg_ne (by omega) (by omega) (by omega))]
          exact hp.argv i hiv hr
        · have hiv' : i = vs.length := by simp at hi; omega
          subst hiv'
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          rw [hvs]; exact hrD
      ret := by rw [hmem, hsp]; exact hp.ret
      retW := by rw [hmem, hsp]; exact hp.retW
      top := by rw [hsp]; exact hp.top
      low := by rw [hbase2, hsp]; exact hp.low
      rw := fun a ha => by
        rw [hmem]
        rw [hbase2, hsp] at ha
        rcases ha with h | h
        · exact hp.rw a (Or.inl (hown a h))
        · exact hp.rw a (Or.inr h)
      apart := fun a ha ho => by
        rw [hbase2] at ho; rw [hsp] at ha
        exact hp.apart a ha (hown a ho)
      retApart := fun i hi => by
        rw [hbase2, hsp]
        exact ⟨fun ho => (hp.retApart i hi).1 (hown _ ho), (hp.retApart i hi).2⟩
      running := by rw [hw]; exact hp.running }
  obtain ⟨n, s', c, hrun, hcost, hstk, hpost⟩ := H oracle (vs ++ [D]) s₂ (by rw [hmem]; exact hc) hp2
    (by rw [hbase2, hmem, hw]; exact hpre)
  rw [hbase2, hmem, hw] at hcost hpost
  rw [hsp] at hstk
  have hrun' : Millipede.X64.M.run oracle (s₂, 0) n = some (s', c) := hrun
  have hself : (s.regs.gpr .rsp + 8 - s.regs.gpr .rsp).toNat = 8 := by
    rw [show s.regs.gpr .rsp + 8 - s.regs.gpr .rsp = 8 by grind]; rfl
  -- the function's run takes a step, so its bound covers the return address
  have h8 : 8 ≤ sg.stack := by
    cases n with
    | zero =>
      cases hrun'
      split at hpost
      · rename_i hh; rw [← hpost, hw, hp.running] at hh; cases hh
      · have h2 := congrArg UInt64.toNat (hpost.sp.trans (by rw [hsp]))
        simp only [UInt64.toNat_add] at h2
        have := (s.regs.gpr .rsp).toNat_lt
        have e8 : (8 : UInt64).toNat = 8 := rfl
        rw [hsp] at h2
        omega
    | succ n =>
      obtain ⟨t, ht, hle⟩ := hstk 0 (Nat.zero_le _)
      cases ht
      rw [hsp, hself] at hle
      exact hle
  refine ⟨2 + n, s', c + 2, ?_, ?_, fun i hi => ?_, ?_⟩
  · exact (Sem.run_add_of hrun2 n).trans (run_clock (oracle := oracle) 2 n _ _ hrun')
  · show c + 2 ≤ sg.cost oracle D (vs ++ [D]) s.mem.bytes s.world + 2
    omega
  · rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨_, rfl, by rw [hself]; exact h8⟩
      · obtain ⟨t, ht⟩ : ∃ t, Millipede.X64.M.run oracle (s, 0) 1 = some t := by
          have := Sem.run_isSome_of_le (S := Millipede.X64.M) (oracle := oracle) (s := (s, 0))
            (show 1 ≤ 2 by omega) (by rw [hrun2]; rfl)
          exact Option.isSome_iff_exists.1 this
        exact ⟨t, ht, by rw [hmid t ht, hself]; exact h8⟩
    · obtain ⟨t, ht, hle⟩ := hstk (i - 2) (by omega)
      refine ⟨(t.1, t.2 + 2), ?_, hle⟩
      rw [show i = 2 + (i - 2) by omega]
      exact (Sem.run_add_of hrun2 (i - 2)).trans (run_clock (oracle := oracle) 2 (i - 2) (s₂, 0) t ht)
  · show if (F oracle D (vs ++ [D]) s.mem.bytes s.world).world.halted then _ else _
    split
    · rename_i hh
      simp only [hh, ite_true] at hpost
      exact hpost
    · rename_i hh
      simp only [hh, Bool.false_eq_true, ite_false] at hpost
      exact
        { pc := by rw [← hmem, ← hsp]; exact hpost.pc
          sp := by rw [hpost.sp, hsp]
          saved := fun r' hr' => by
            rw [hpost.saved r' hr', hother _ (saved_ne_argReg hr' (by omega))]
          len := hpost.len
          rets := hpost.rets
          frame := by rw [← hmem]; exact hpost.frame
          owned := fun a ha => by
            rcases ha with h0 | ⟨q, hq, h⟩
            · exact absurd h0 (Nat.not_lt_zero _)
            · apply hpost.owned
              rw [hbase2]
              simp only [Sig.stub, List.mem_cons] at hq
              rcases hq with rfl | hq
              · exact Or.inl h
              · exact Or.inr ⟨q, hq, h⟩
          other := fun a hno hns => by
            rw [hpost.other a (fun ho => hno (hown a (by rw [hbase2] at ho; exact ho))) (by rw [hsp]; exact hns), hmem]
          world := hpost.world }

end Millipede.Comp.X64
