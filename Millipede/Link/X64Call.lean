module

public import Millipede.Link.X64Link
public import Millipede.Link.X64Stub
public import Millipede.Target.X64.AbiFoot

@[expose] public section

/-!
# A function of a selected program called from outside it

A caller outside the program calls a function of the selected program by the System V call. The
entry state that the contract's `Pre` describes is then an entry of the run that
`Millipede.X64.call_ext_foot` simulates, with a stack region of the function's stack need, a whole
number of words, that ends after the return address. The end of that run gives the contract's `Post`,
so each function of a program compiled as a whole meets the contract, as `selectAbi` proves.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-! ## Stack needs are whole words -/

/-- Code that x64 selects on Linux has no call of a C function, because the platform refuses them,
so every instruction of it declares no C stack. -/
theorem cStack_of_selCode {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {ms : String}
    {Ps P : Lin.Prog} {i : Nat} {fn : Lin.Fn} {pc0 : Nat} {code : List Lin.Instr}
    {bs : List (List Millipede.X64.SI)} {ds : List (String × List UInt8)}
    (h : Sel.selCode (Millipede.X64.selector k c mb lvo {} ms Ps) P i fn pc0 code = .ok (bs, ds)) :
    ∀ ins ∈ code, ins.cStack = 0 := by
  intro ins hins
  obtain ⟨pc, hpc⟩ := List.mem_iff_getElem?.1 hins
  obtain ⟨_, _, _, hi, _⟩ := (Sel.selCode_spec code pc0 _ _ h).2 pc ins hpc
  cases ins with
  | ext sym nr x args cs =>
    obtain ⟨rfl, -⟩ := Millipede.X64.selInstr_ext (pl := {}) rfl hi
    rfl
  | _ => rfl

/-- An accepted x64 selection on Linux has no call of a C function, so every instruction of the
program declares no C stack. -/
theorem cStack_of_select {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog}
    {A : Asm.Prog Millipede.X64.arch} (hA : Millipede.X64.select k c P mb = .ok A) :
    ∀ fn ∈ P.funs, ∀ ins ∈ fn.code, ins.cStack = 0 := by
  intro fn hfn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  obtain ⟨-, -, -, hf, -⟩ := Sel.select_spec (Millipede.X64.select_ok hA)
  obtain ⟨f, -, hsf⟩ := hf g fn hg
  obtain ⟨d, hc, -⟩ := hsf.code
  exact cStack_of_selCode hc

theorem callMax_dvd (acc : List Nat) (h : ∀ x ∈ acc, 8 ∣ x) :
    ∀ code : List Lin.Instr, (∀ ins ∈ code, 8 ∣ ins.cStack) → 8 ∣ Lin.callMax acc code
  | [], _ => Nat.dvd_zero 8
  | i :: is, hcs => by
    have ih := callMax_dvd acc h is fun ins hm => hcs ins (List.mem_cons_of_mem _ hm)
    have hi := hcs i List.mem_cons_self
    cases i with
    | call g _ _ =>
      have hg : 8 ∣ acc.getD g 0 := by
        rw [List.getD_eq_getElem?_getD]
        cases hx : acc[g]? with
        | none => exact Nat.dvd_zero 8
        | some x => exact h x (List.mem_of_getElem? hx)
      simp only [Lin.callMax]
      rcases Nat.le_total (acc.getD g 0) (Lin.callMax acc is) with hle | hle
      · rw [Nat.max_eq_right hle]; exact ih
      · rw [Nat.max_eq_left hle]; exact hg
    | ext _ _ _ _ cs =>
      simp only [Lin.callMax]
      rcases Nat.le_total (cs.getD 0) (Lin.callMax acc is) with hle | hle
      · rw [Nat.max_eq_right hle]; exact ih
      · rw [Nat.max_eq_left hle]; simpa [Lin.Instr.cStack] using hi
    | _ => exact ih

theorem needsFrom_dvd (frameModel : FrameModel) (hφ : ∀ w, 8 ∣ frameModel.frame w) :
    ∀ (fs : List Lin.Fn) (acc : List Nat), (∀ f ∈ fs, ∀ ins ∈ f.code, 8 ∣ ins.cStack) →
      (∀ x ∈ acc, 8 ∣ x) → ∀ x ∈ Lin.needsFrom frameModel acc fs, 8 ∣ x
  | [], _, _, h => h
  | f :: fs, acc, hcs, h =>
    needsFrom_dvd frameModel hφ fs _ (fun f' hf' => hcs f' (List.mem_cons_of_mem _ hf')) fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · rw [List.mem_singleton.1 hx]
      exact Nat.dvd_add (hφ _) (callMax_dvd acc h f.code (hcs f List.mem_cons_self))

/-- The x64 stack need of every function of a program without calls of C functions is a whole
number of words. -/
theorem needs_dvd (k c : Nat) (P : Lin.Prog) (hcs : ∀ fn ∈ P.funs, ∀ ins ∈ fn.code, ins.cStack = 0)
    (g : Nat) : 8 ∣ (Lin.needs (Millipede.X64.frameModel.words k c) P.funs).getD g 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : (Lin.needs (Millipede.X64.frameModel.words k c) P.funs)[g]? with
  | none => exact Nat.dvd_zero 8
  | some x =>
    exact needsFrom_dvd _ (fun _ => ⟨_, rfl⟩) _ [] (fun f hf ins hi => by rw [hcs f hf ins hi]; exact Nat.dvd_zero 8)
      (by simp) x (List.mem_of_getElem? hx)

/-! ## The entry -/

section Entry
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64}

/-- The stack need of function `g` of `P`. -/
abbrev needOf (k c : Nat) (P : Lin.Prog) (g : Nat) : Nat :=
  (Lin.needs (Millipede.X64.frameModel.words k c) P.funs).getD g 0

/-- An address `i` bytes above `lo`, with `lo = rsp - S`, is `i` bytes above `rsp - S`. -/
theorem sub_ofNat_lo {sp : UInt64} {S i : Nat} (hS : S ≤ sp.toNat) :
    UInt64.ofNat (sp.toNat - S + i) - (sp - UInt64.ofNat S) = UInt64.ofNat i := by
  apply UInt64.toNat_inj.mp
  have := sp.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat']
  omega

/-- The entry state of a call of function `g` with a signature `sg` whose stack is `w + 1` words
is an `ExtEntry` state with the stack region of those words, which ends after the return address,
when the call owns the data region at `D` and that region lies below the call's stack bytes. -/
theorem extEntry_of_pre {sg : Sig} {w g : Nat} (hw : sg.stack = 8 * (w + 1)) {D a : UInt64}
    (hD : symTab Sel.memSym = some D) {args : List UInt64} {s : MState Regs}
    (hC : A.Loaded symTab s.mem ∧ s.mem.WxorX) (ha : symTab (Sel.fnSym g) = some a) (hp : Pre sg a args s)
    (hown : ∀ i, i < P.mem → sg.Owned (sg.baseOf s.regs args) args (D + UInt64.ofNat i))
    (hlow : D.toNat + P.mem + sg.stack ≤ (s.regs.gpr .rsp).toNat + 8) :
    Millipede.X64.ExtEntry k c mb P A symTab ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) g s := by
  have htop := hp.top
  have hsp := (s.regs.gpr .rsp).toNat_lt
  have hS : sg.stack - 8 = 8 * w := by omega
  refine ⟨hC.1, hC.2, by rw [hp.pc]; exact ha, ?_, ⟨fun i hi => ?_, by omega⟩, ?_, hp.running⟩
  · apply UInt64.toNat_inj.mp
    simp only [Sel.wa, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases hiS : i < 8 * w
    · -- a byte below the return address is a stack byte of the call
      refine hp.rw _ (Or.inr ?_)
      simp only [Sig.Scratch, Memory.InRange, hS]
      rw [sub_ofNat_lo (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hiS
    · -- a byte of the return address
      have he : UInt64.ofNat ((s.regs.gpr .rsp).toNat - 8 * w + i) =
          s.regs.gpr .rsp + UInt64.ofNat (i - 8 * w) := by
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (a := i - 8 * w) (by omega)]
        congr 1; omega
      obtain ⟨ra, hra⟩ := hp.ret
      simp only [Memory.readWord, Option.map_eq_some_iff] at hra
      obtain ⟨bs, hbs, -⟩ := hra
      rw [he]
      exact ⟨Memory.read_readable 8 _ _ _ hbs _ (by omega), hp.retW _ (by omega)⟩
  · refine ⟨D, hD, by omega, fun i hi => ?_⟩
    have hbase : (Millipede.X64.conv k c mb).base symTab = D := by
      rw [Sel.Conv.base_of hD, Millipede.X64.conv_absData]; rfl
    obtain ⟨h1, h2⟩ := hp.rw (D + UInt64.ofNat i) (Or.inl (hown i hi))
    exact ⟨h1, h2, by rw [hbase]; rfl⟩

/-- The stack need of a function of a program without calls of C functions is one word or more,
and a whole number of words, because its frame holds at least the return address. -/
theorem needOf_words (hcs : ∀ fn ∈ P.funs, ∀ ins ∈ fn.code, ins.cStack = 0) {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) : ∃ w, needOf k c P g = 8 * (w + 1) := by
  obtain ⟨w, hw⟩ := needs_dvd k c P hcs g
  have h := Lin.needs_get (Millipede.X64.frameModel.words k c) P.funs g fn hg
  have hge : 8 ≤ needOf k c P g := by
    simp only [needOf, List.getD_eq_getElem?_getD, h, Option.getD_some, Lin.fnNeed]
    have : 8 ≤ (Millipede.X64.frameModel.words k c).frame fn.frame := by
      simp only [Millipede.X64.frameModel, FrameModel.words]; omega
    omega
  exact ⟨w - 1, by simp only [needOf] at hw hge ⊢; omega⟩

/-- The entry state of a call of function `g` under signature `linSig` is an `ExtEntry` state
with the stack region of `g`'s stack need, `w + 1` words, which ends after the return address. -/
theorem extEntry_of_linSig {g w : Nat} (hw : needOf k c P g = 8 * (w + 1)) {fn : Lin.Fn} {D a : UInt64}
    (hD : symTab Sel.memSym = some D) {q : Nat} {cost : Cost} {args : List UInt64} {s : MState Regs}
    (hC : A.Loaded symTab s.mem ∧ s.mem.WxorX) (ha : symTab (Sel.fnSym g) = some a)
    (hp : Pre (linSig k c P fn g q D cost) a args s) :
    Millipede.X64.ExtEntry k c mb P A symTab ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) g s :=
  extEntry_of_pre (k := k) (c := c) (mb := mb) hw hD hC ha hp (fun i hi => by
      refine Or.inr ⟨(D, P.mem), by simp [linSig], ?_⟩
      simp only [Memory.InRange]
      rw [show D + UInt64.ofNat i - D = UInt64.ofNat i by grind, UInt64.toNat_ofNat']
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi)
    (by have := hp.low (D, P.mem) (by simp [linSig]); simpa [linSig] using this)

end Entry

/-! ## The contract -/

/-- The register of returned word `i < 2` is the standard convention's. -/
theorem resReg_eq {i : Nat} (hi : i < 2) : resReg i = Millipede.X64.abiRes i := by
  match i, hi with
  | 0, _ | 1, _ => rfl

/-- The preserved registers are the registers of the preserved locations `0 … 5`. -/
theorem savedRegs_eq : savedRegs = (List.range Millipede.X64.maxK).map Millipede.X64.preg := rfl

/-- The top of the stack region of `extEntry_of_pre` is the caller's `rsp` before the call. -/
theorem wa_top {sp : UInt64} {w : Nat} (h : 8 * w ≤ sp.toNat) (h' : sp.toNat + 8 ≤ 2 ^ 47) :
    Sel.wa (sp.toNat - 8 * w) (w + 1) = sp + 8 := by
  apply UInt64.toNat_inj.mp
  simp only [Sel.wa, UInt64.toNat_ofNat', UInt64.toNat_add]
  have := sp.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Each function of a program compiled as a whole meets the contract with the meaning of its Lin
code, as `SelectAbi.Statement` says. The entry state is an `ExtEntry` state, the argument
registers hold the Lin frame's live entry locations, and the end of the run that
`Millipede.X64.call_ext_foot` gives is the contract's return. -/
theorem selectAbi : SelectAbi.Statement := by
  intro p fp k c P' mb A C ha hm hl hs hk ⟨L⟩ hA hb g fn hg hmain hr hC
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hC
  have hwf := L.wf (Lin.lower_linearize_wf hl p.memBytes)
  have hent : RegAlloc.Live.entryIn k c (RegAlloc.Live.of P') = true := by
    have := Millipede.X64.abiArgs_of_select hA ha
    simp only [Millipede.X64.abiArgs, Bool.and_eq_true] at this
    exact this.1
  refine ⟨(Millipede.X64.entrySub k c mb fn).length + (Sel.abiSaveList k P' fn).length + v.toNat + 8,
    ?_⟩
  intro symTab D a q hD ha' hq hq6 hEA oracle args s o clk hctx hp _ hR
  obtain ⟨f, hargs, n, s₁, hrun, hclk, hmem, hwo, hend⟩ := hR
  have hcs := cStack_of_select hA
  obtain ⟨w, hw⟩ := needOf_words hcs hg
  have hw' : (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD g 0 = 8 * (w + 1) := hw
  have hE := extEntry_of_linSig (mb := mb) hw hD hctx ha' hp
  have htop : 8 * w ≤ (s.regs.gpr .rsp).toNat ∧ (s.regs.gpr .rsp).toNat + 8 ≤ 2 ^ 47 := by
    have := hp.top; simp only [linSig] at this; rw [hw'] at this
    omega
  -- the frame agrees with the argument registers on the locations live at the entry
  have hfr : ∀ x, RegAlloc.Live.liveIn (RegAlloc.Live.of P') g 0 x = true →
      x < k + c ∧ f x = s.regs.gpr (Millipede.X64.loc k x) := by
    intro x hx
    obtain ⟨-, hxk⟩ := RegAlloc.Live.liveIn_entry hent hx
    obtain ⟨j, hj, rfl⟩ := hEA x hx
    have hjl : j < args.length := by rw [hp.len]; exact hj
    refine ⟨hxk, ?_⟩
    rw [hargs j hjl, ← hp.argv j hjl rfl, Millipede.X64.loc, ite_eq_right_iff.2 (by omega), Nat.add_sub_cancel_left,
      stub_reg (by simp only [linSig] at hjl hp; omega)]
  have hbase : (Millipede.X64.conv k c mb).base symTab = D := by
    rw [Sel.Conv.base_of hD, Millipede.X64.conv_absData]; rfl
  have hrun' : (Lin.sem Millipede.X64.costModel ((Millipede.X64.conv k c mb).base symTab) P').run oracle
      ⟨g, 0, f, [], s.mem.bytes, s.world, 0⟩ n = some s₁ := by rw [hbase]; exact hrun
  obtain ⟨e, t, hrt, hcost, hall, hend', hfoot⟩ := Millipede.X64.call_ext_foot (costModel := Millipede.X64.costModel)
    ha hk (.of_select hA) hwf (Millipede.X64.select_code hA) hb hg (by rw [hw']; omega) hv hE hfr hrun'
    (hend.imp id fun ⟨fn', h1, h2, h3, _⟩ => ⟨fn', h1, h2, h3⟩) 0
  have hwa := wa_top htop.1 htop.2
  have hrt : msem.run oracle (s, 0) e = some t := hrt
  refine ⟨e, t.1, t.2, hrt, ?_, fun i hi => ?_, ?_⟩
  · have := Int.self_le_toNat v
    subst hclk
    omega
  · obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := msem) (oracle := oracle) (s := (s, 0)) hi (by rw [hrt]; rfl))
    refine ⟨t', ht', ?_⟩
    have hb' : (Sel.wa ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) - t'.1.regs.gpr .rsp).toNat ≤
        (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD g 0 + 0 :=
      hall i hi t' ht'
    rw [hwa] at hb'
    simpa [linSig] using hb'
  · split
    · rename_i hh
      rw [← hwo] at hh
      simp only [Millipede.X64.ExtEnd, hh, ite_true] at hend'
      rw [hend', hwo]
    · rename_i hh
      rw [← hwo] at hh
      simp only [Millipede.X64.ExtEnd, hh, Bool.false_eq_true, ite_false] at hend'
      obtain ⟨fn', hfg, hfn', hrip, hsp, hwt, hres, hregs, -, D', hD', -, hrel⟩ := hend'
      rw [hfg, hg] at hfn'; cases hfn'
      obtain ⟨fn'', -, hfn'', -, hrets⟩ := hend.resolve_left hh
      rw [hfg, hg] at hfn''; cases hfn''
      rw [hD] at hD'; cases hD'
      have hfoot' := hfoot (by rw [hwt]; exact Bool.eq_false_iff.mpr hh)
      refine ⟨?_, ?_, ?_, ?_, ?_, Millipede.X64.run_frame e _ _ hrt, ?_, ?_, by rw [hwt, hwo]⟩
      · rw [hE.sp, Sel.readWord_wa hE.region (by omega), hrip]
      · rw [hsp, hwa]
      · intro r hr
        rw [savedRegs_eq, List.mem_map] at hr
        obtain ⟨y, hy, rfl⟩ := hr
        rw [List.mem_range] at hy
        exact hregs y hy
      · rw [hrets, List.length_map]; rfl
      · intro i hi
        have hi' : i < fn.ret.length := by simpa [hrets] using hi
        rw [resReg_eq (by omega)]
        refine (hres i hi').trans ?_
        simp [hrets, List.getElem?_eq_getElem hi']
      · intro x hx
        rcases hx with h0 | ⟨r, hr, hin⟩
        · exact absurd h0 (Nat.not_lt_zero _)
        · simp only [linSig, List.mem_singleton] at hr
          subst hr
          have hx := (hrel _ hin).2.2
          rw [UInt64.ofNat_toNat, show D + (x - D) = x by grind] at hx
          rw [hx, ← hmem]
          simp only [Sel.hshift]
          congr 1; grind
      · intro x hno hns
        refine hfoot' D hD x (fun hin => hno (Or.inr ⟨(D, P'.mem), by simp [linSig], hin⟩)) ?_
        refine Classical.or_iff_not_imp_left.2 fun hlo => Classical.byContradiction fun hhi => hns ?_
        simp only [Sig.Scratch, Memory.InRange, linSig, hw]
        have hsp := (s.regs.gpr .rsp).toNat_lt
        have hx := x.toNat_lt
        simp only [UInt64.toNat_sub, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (a := 8 * (w + 1) - 8) (by omega)]
        omega

/-- Each function of a program compiled as a whole meets the contract with the meaning of its Lin
call wherever that call returns from every entry. -/
theorem SelectAbi.spec {p : Program} {fp : Flat.Prog} {k c : Nat}
    {P' : Lin.Prog} {mb : Sel.Flags} {A : Asm.Prog Millipede.X64.arch} {C : Sel.Cert}
    (ha : mb.abi = true) (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : Millipede.X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : Millipede.X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.costModel P' C = true)
    {g : Nat} {fn : Lin.Fn} (hg : P'.funs[g]? = some fn) (hmain : g ≠ P'.main)
    (hr : fn.ret.length ≤ 2) (hC : (C g 0).isSome = true) : ∃ cg : Nat,
    ∀ (symTab : String → Option UInt64) (D a : UInt64) (q : Nat), symTab Sel.memSym = some D →
    symTab (Sel.fnSym g) = some a → 0 < q → q ≤ 6 → EntryArgs k P' g q →
    (linAnswers k D P' g).Total (fun m => A.Loaded symTab m ∧ m.WxorX)
      (linSig k c P' fn g q D ((linAnswers k D P' g).cost cg)) a →
    Spec (fun m => A.Loaded symTab m ∧ m.WxorX) (linSig k c P' fn g q D ((linAnswers k D P' g).cost cg))
      a (linAnswers k D P' g).mean := by
  obtain ⟨cg, hcg⟩ := selectAbi p fp k c P' mb A C ha hm hl hs hk ⟨L⟩ hA hb g fn hg hmain hr hC
  exact ⟨cg, fun symTab D a q hD ha' hq hq' he ht => (hcg symTab D a q hD ha' hq hq' he).spec rfl ht⟩

end Millipede.Comp.X64
