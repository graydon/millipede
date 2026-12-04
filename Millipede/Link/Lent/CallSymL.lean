module

public import Millipede.Link.Lent.OpenRun

@[expose] public section

/-!
# A call of an import keeps the memory outside the stack region

A function entered with lent memory calls an import as `callSymAt` describes. The relation of the
lent blocks to the machine then needs two more facts about the call, which this module proves.
`callSymAtL` is `callSymAt` with the machine's bytes outside the stack region kept when the import
returns: the argument moves touch no memory, the `call` stores its return address inside the
region, the import writes only the bytes it owns, which lie in live blocks, and its scratch below
the stack pointer, and the result moves store into the caller's frame. `callSym_place` says that
the block Lin pushes for the import lies in the stack region, so it is apart from every lent
block.

Theorem map: `callSymAtL_at` follows `callSymAt_at` and adds the bytes outside the region, the
result moves' by running them again from the memory with write permission kept only on the region
(`run_narrow`); `callSym_place` follows `callSym_push`.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- `CallSymAt.At` with, when the import returns, the machine's bytes outside the stack region of
`N` words from `lo` kept. -/
def CallSymAtL.At (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (AP : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (Ctx : Memory → Prop) (es : List Export)
    (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) (avoid : UInt64 → Bool) : Prop :=
    Millipede.X64.KC k c → Stable Ctx → Millipede.X64.SelectedWith k c mb lf P AP → P.Wf →
    let C := Millipede.X64.conv k c mb {} bt lf
    let I := es.map (Export.imp k)
    (needsOpen C.frameModel I P).getD (C.root P) 0 ≤ 8 * N →
    (∀ g e, es[g]? = some e → ImpOk P lf symTab Ctx lo k g e) →
    (∀ g e, es[g]? = some e →
      ∀ a, symTab (Sel.fnSym g) = some a →
        QuietAt a Ctx (fun x => avoid x.regs.rip || Sel.ownSite P AP symTab x.regs.rip) e) →
    Sel.CodeSized P AP → (∀ (g : Nat) (gf : Lin.Fn), P.funs[g]? = some gf → gf.code = [] → gf.data = 0) →
    ∀ (oracle : Oracle) (costModel : CostModel) (m₀ : MState Regs) (s s' : Lin.State) (m : MState Regs)
      (t : Nat) (fn : Lin.Fn) (f : Asm.Fn Millipede.X64.arch) (a : UInt64) (j g : Nat)
      (args : List Flat.Operand) (d : Nat) (e : Export),
      let vs := args.map (Flat.Operand.eval s.frame)
      let run := Sel.ownRun Millipede.X64.linux C P AP symTab oracle m₀
      Ctx m.mem → Sel.MatchAt C P AP symTab lo N s m fn f a j → Sel.RunAt Millipede.X64.linux run s (m, t) →
      (m.regs.gpr .rsp).toNat % 16 = 0 →
      fn.code[s.pc]? = some (.call g args d) → es[g]? = some e →
      (∀ y, e.sig.Owned (argWords k e.sig vs) y →
        ∃ blk ∈ s.blocks.live, Memory.InRange blk.base blk.size y) →
      (e.imp k).pre oracle vs s.mem s.world →
      odepth C.frameModel P I s ≤ (needsOpen C.frameModel I P).getD (C.root P) 0 →
      ostep costModel P I oracle s = some s' →
      ∃ n m', (Sel.M (A := Millipede.X64.arch) Millipede.X64.linux).run oracle (m, t) n = some (m', t + n) ∧
        0 < n ∧ n + (Millipede.X64.fpEntry.length + 1 + min k (Sel.calleeFrame P g)) ≤
          (Millipede.X64.counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) +
          Sel.CallOps.resFuel e.sig.rets + (e.imp k).cost oracle vs s.mem s.world + e.over ∧
        ((∃ s'', (C.flex P).R s' s'' ∧ Sel.RunAt Millipede.X64.linux run s'' (m', t + n) ∧
            ∃ fn' f' a' j', Sel.MatchAt C P AP symTab lo N s'' m' fn' f' a' j') ∧
          ((e.imp k).mean oracle vs s.mem s.world).rets.length = e.sig.rets ∧
          (∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m'.mem.bytes y = m.mem.bytes y) ∨
          (s'.world.halted = true ∧ m'.world = s'.world ∧
            n + (Millipede.X64.fpEntry.length + 1 + min k (Sel.calleeFrame P g)) ≤
              (Millipede.X64.counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) +
              (e.imp k).cost oracle vs s.mem s.world + e.over)) ∧
        Sel.RunAll (A := Millipede.X64.arch) Millipede.X64.linux oracle
          (fun x : MState Regs => (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
            (needsOpen C.frameModel I P).getD (C.root P) 0) (m, t) n ∧
        run.state (t + n) = some (m', t + n) ∧ s.blocks.calls < run.entryCount (t + n) ∧
        Sel.RunBefore (A := Millipede.X64.arch) Millipede.X64.linux oracle
          (fun x : MState Regs => Sel.ownSite P AP symTab x.regs.rip = true ∨ avoid x.regs.rip = false) (m, t) n


open Millipede.X64 in
/-- `CallSymAtL.At` holds for one module and convention, as `callSymAt_at` proves `CallSymAt.At`. -/
theorem callSymAtL_at {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {AP : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} {Ctx : Memory → Prop} {es : List Export}
    {bt : Sel.Bottom} {lf : RegAlloc.LiveFn} {avoid : UInt64 → Bool} :
    CallSymAtL.At k c mb P AP symTab lo N Ctx es bt lf avoid := by
  intro hk hCtx hsel hwf C I hNB hImp hQuiet hsized hstub
  intro oracle costModel m₀ s s' m t fn f a j g args d e vs run hc hM hR hal16 hi he hown hpreL hdep hstep
  have hL := abiOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf) (P := P)
    (ms := Sel.fnSym P.main)
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk
  have hE := selOps_extP (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk platOk_linux
  have hok := hImp g e he
  -- the open step runs the import's meaning
  have himp : impAt P I s = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn, g, hM.hfn, hi, by simp [I, he]⟩
  simp only [ostep, hM.run, Bool.false_eq_true, ite_false, himp, Option.some.injEq] at hstep
  subst hstep
  -- the call block: argument moves, `call`, result moves
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨hg, hargs, gf, hgf, -, hdst⟩ := hC.wf
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_call, hgf] at hsi
  simp only [Sel.AbiOps.callBlock] at hsi
  split at hsi
  rotate_left
  · cases hsi
  rename_i hlen
  split at hsi
  rotate_left
  · cases hsi
  rename_i al rw hal' hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hok' := hC.sel.ok
  obtain ⟨_, _, _, hk', -⟩ := Sel.select_spec hsel.sel
  obtain ⟨fg, hfg, hsfg⟩ := hk' g gf hgf
  have hnr : ¬ (abiOps k c mb {}).maxRet < gf.ret.length := Nat.not_lt.2 (hL.fnOk_ret gf hsfg.ok)
  obtain ⟨t₁, hrun1, hst1, hmem1, hw1, hsp1, hOk1, hother1, hargv1⟩ := hL.run_argLd (oracle := oracle) hO hE hM
    hok' (fun x hx => hargs x (List.mem_of_mem_drop hx))
    (by simp only [List.length_drop, Nat.zero_add]; have := hlen.2; omega) hal'
  have hcode := hC.code
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil, List.append_assoc] at hcode
  obtain ⟨hc₁, hc₂⟩ := Sel.seqAt_append asmLaws hcode
  obtain ⟨hc₂, hc₃⟩ := Sel.seqAt_append asmLaws hc₂
  obtain ⟨hrunA, -, hpcA, hallA⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws t hc₁ hM.rip hM.wx hst1 hrun1
  -- the import's stack, its return address included, lies below the running frame
  have hdep' : s.depth C.frameModel P + (e.imp k).stack ≤ (needsOpen C.frameModel I P).getD (C.root P) 0 := by
    simpa only [odepth, himp] using hdep
  have hdl := hM.depth_le
  have htop := hM.region.top
  have hjN := (Sel.matchAt_room hM).1
  have hj8 : e.sig.stack ≤ 8 * j := by simp only [Export.imp] at hdep'; omega
  have hj0 : 0 < j := by simp only [Export.imp] at hdep'; omega
  have hN64 : lo + 8 * N < 2 ^ 64 := by omega
  -- the transfer
  obtain ⟨ag, hag'⟩ := seqAt_callSym hc₂
  have hagS : symTab (Sel.fnSym g) = some ag := hag'
  obtain ⟨t₂, hst2, hrip2, hsp2, hra2, hw2, hF2, hl2, hR2, hq2, hby2, hg2⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := t + al.length) (lo := lo) (N := N) (i := j - 1)
      (hmem1 ▸ hc₂) hag' hpcA (by rw [show j - 1 + 1 = j by omega]; exact hsp1.trans hM.sp) (by omega)
      (hmem1 ▸ hM.region) (by rw [hw1]; exact hM.halted)
  have hcallAt : arch.isa.callAt t₁ = some ag := callAt_callSym (hmem1 ▸ hc₂) hag' hpcA
  -- the state at the `call` is the leg's counted entry
  have hsite : Sel.ownSite P AP symTab (arch.isa.pc t₁.regs) = true := by
    rw [hpcA]; refine Sel.ownSite_of_block hM.hfn hM.hf hM.addr hC.blk ?_
    have h1 := hL.xfer_len g; have := hL.xfer_pos
    simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
    rw [Asm.seqSize_append, Asm.seqSize_append, h1]; omega
  have hentry1 : Sel.ownEntry P AP symTab t₁ = true := by
    simp only [Sel.ownEntry, hcallAt, hsite, List.any_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true', show t₁.world.halted = false by rw [hw1]; exact hM.halted, true_and]
    exact ⟨fg, List.mem_iff_getElem?.2 ⟨g, by
      rw [List.getElem?_take, ite_eq_left (List.getElem?_eq_some_iff.1 hgf).1]; exact hfg⟩,
      by rw [hsfg.name]; exact hagS⟩
  -- the import's contract run from `ag`, which passes no counted entry
  obtain ⟨-, -, hquiet⟩ := hQuiet g e he ag hagS
  -- the callee's entry meets the import's precondition
  have hcov : Sel.AbiOps.ArgsCover (lf.live P) P := by
    have h := hsel.args
    simp only [abiArgs, Bool.and_eq_true] at h
    exact Sel.AbiOps.argsCover_of h.2
  have hfits := hok.fits
  have hargv : ∀ i (h : i < (argWords k e.sig vs).length), e.sig.reads i = true →
      t₂.regs.gpr (argReg i) = (argWords k e.sig vs)[i] := by
    intro i h hrd
    have hi6 : i < 6 := by simp [argWords_length] at h; have := hfits.1; omega
    have hil : i < e.sig.args := by simpa [argWords_length] using h
    rw [argWords_getElem, ite_eq_left hrd, hg2 _ (argReg_ne_rsp i), ← stub_reg hi6]
    have hlive := hok.reads i hil hrd
    have hq := hcov s.fn fn s.pc g args d hM.hfn hi _ hlive
    have := hargv1 (Compile.x64Args.getD i 0) (by simp only [List.length_drop, conv_k]; omega)
      (by simpa using hlive)
    simp only [Nat.zero_add] at this
    refine this.trans ?_
    simp only [vs, conv_k, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  have hpl := Sel.framesB_blocks hN64 hM.frames
  have hBk := Sel.framesB_live hM.frames
  have hF02 : Memory.Frame m.mem t₂.mem := hmem1 ▸ hF2
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
  have hwaj1 : (Sel.wa lo (j - 1)).toNat = lo + 8 * (j - 1) := wa_toNat (by omega)
  -- the bytes from the caller's frame up are as before the call
  have hup2 : ∀ y : UInt64, lo + 8 * j ≤ y.toNat → t₂.mem.bytes y = m.mem.bytes y := fun y h1 => by
    rw [hby2 y (fun hin => by
      have := toNat_inRange (by omega) hin; unfold Memory.InRange at hin; omega), hmem1]
  have hpre : Pre e.sig ag (argWords k e.sig vs) t₂ :=
    importPre hrip2 hsp2 hj0 hjN hR2
      (by have h16 := hal16; rw [show m.regs.gpr .rsp = Sel.wa lo j from hM.sp, hwaj] at h16; exact h16)
      hj8 (argWords_length _ _ _) hargv hown hpl
      (fun blk hb y hy => by
        obtain ⟨r, w, -⟩ := blockOk_at (hBk blk hb) hy
        refine ⟨?_, by rw [Sel.writable_frame hF02]; exact w⟩
        simp only [Memory.readable, Memory.permAt, Memory.page] at r ⊢
        rw [hF02.1, hF02.2.1]; exact r)
      (by rw [hw2, hw1]; exact hM.halted) (hok.sharesNone _)
  have hagree : ∀ y, e.sig.Owned (argWords k e.sig vs) y → t₂.mem.bytes y = s.mem y := fun y hy => by
    obtain ⟨blk, hb, hin⟩ := hown y hy
    have := hpl blk hb
    have := toNat_inRange (by omega) hin
    unfold Memory.InRange at hin
    rw [hup2 y (by omega)]; exact (blockOk_at (hBk blk hb) hin).2.2
  have hw2' : t₂.world = s.world := by rw [hw2, hw1, hM.world]
  have hpreM : e.sig.pre oracle (argWords k e.sig vs) t₂.mem.bytes t₂.world := by
    rw [hw2', hok.preOnOwned oracle _ t₂.mem.bytes s.mem s.world (argWords_length _ _ _) hagree]
    exact hpreL
  obtain ⟨n₃, t₃, c₃, hrun3, ⟨hcost3, hstk3, hpost3⟩, hq3A⟩ :=
    hquiet oracle _ t₂ (hCtx _ _ hF02 hc) hpre hpreM
  have hq3S : ∀ i (z : MState Regs × Nat), i < n₃ → msem.run oracle (t₂, 0) i = some z →
      Sel.ownSite P AP symTab z.1.regs.rip = false := fun i z hi hz =>
    (Bool.or_eq_false_iff.1 (hq3A i z hi hz)).2
  have hq3 : ∀ i (z : MState Regs × Nat), i < n₃ → msem.run oracle (t₂, 0) i = some z →
      Sel.ownEntry P AP symTab z.1 = false := fun i z hi hz => by
    simp only [Sel.ownEntry, Bool.and_eq_false_iff]; exact .inl (.inr (hq3S i z hi hz))
  -- the `call` is the leg's first counted entry
  have hst1R : run.state (t + al.length) = some (t₁, t + al.length) :=
    Sel.machRun_state_add hR.state hrunA
  have hent1 : run.entryAt (t + al.length) = true := by
    exact (Sel.machRun_entryAt hst1R).trans hentry1
  have hcnt1 : run.entryCount (t + al.length) = s.blocks.calls := by
    rw [hR.calls]
    exact Sel.entryCount_none run fun i hi => by
      obtain ⟨y, hy⟩ := Sel.M_run_mid hrunA (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add hR.state hy)).trans
        (Sel.quiet_of_keep laws hrunA hallA i hi _ hy)
  have hcntN : ∀ n', al.length + 1 ≤ n' → s.blocks.calls < run.entryCount (t + n') := fun n' h => by
    have := run.entryCount_mono (show t + al.length + 1 ≤ t + n' by omega)
    rw [run.entryCount_succ_of_entry hent1, hcnt1] at this; omega
  -- the legs: argument moves, `call`, the callee's run; every state within the open bound
  let Q : MState Regs → Prop := fun x => (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
    (needsOpen C.frameModel I P).getD (C.root P) 0
  have hspm : m.regs.gpr .rsp = Sel.wa lo j := hM.sp
  have hsp28 : t₂.regs.gpr .rsp + 8 = Sel.wa lo j := by
    rw [hsp2]; apply UInt64.toNat_inj.1
    rw [UInt64.toNat_add, hwaj1, hwaj]; simp; omega
  have hwaN : (Sel.wa lo N - Sel.wa lo j).toNat = 8 * (N - j) := by
    rw [UInt64.toNat_sub_of_le, hwaj, wa_toNat (by omega)]
    · omega
    · rw [UInt64.le_iff_toNat_le, hwaj, wa_toNat (by omega)]; omega
  have hQ : ∀ x : MState Regs, (Sel.wa lo j - x.regs.gpr .rsp).toNat ≤ (e.imp k).stack → Q x :=
    fun x hx => by
      have := toNat_sub_le (Sel.wa lo N) (Sel.wa lo j) (x.regs.gpr .rsp)
      show _ ≤ _; omega
  have hQj : ∀ x : MState Regs, x.regs.gpr .rsp = Sel.wa lo j → Q x := fun x hx =>
    hQ x (by rw [hx]; simp)
  have hstkI : e.sig.stack ≤ (e.imp k).stack := by simp only [Export.imp]; omega
  have L1 : Sel.Leg (A := arch) linux oracle Q m t al.length t₁ :=
    Sel.Leg.of_run hrunA (hallA.mono fun x hx => hQj x (hx.trans hM.sp))
  have L2 : Sel.Leg (A := arch) linux oracle Q t₁ (t + al.length) 1 t₂ :=
    Sel.Leg.one hst2 (hQj _ (hsp1.trans hM.sp)) (hQ _ (by
      rw [← hsp28, show t₂.regs.gpr .rsp + 8 - t₂.regs.gpr .rsp = 8 by grind]
      simp only [Export.imp]; show 8 ≤ _; omega))
  obtain ⟨hc3n, L3⟩ := calleeLeg (Q := Q) (t + al.length + 1) hrun3 hstk3
    (fun y hy => hQ y (by rw [← hsp28]; omega))
  have L123 := (L1.trans L2).trans L3
  -- every state before the end runs the call block or is a state of the import's run
  have hEA : Sel.RunBefore (A := arch) linux oracle
      (fun x => Sel.ownSite P AP symTab x.regs.rip = true ∨ avoid x.regs.rip = false) (m, t) al.length :=
    (Sel.Ops.run_ops_pcIn (oracle := oracle) hO asmLaws laws t hc₁ hM.rip hM.wx hst1 hrun1).mono
      fun x hx => .inl (ownSite_of_pcIn hM.hfn hM.hf hM.addr hC.blk (o := 0)
        (len := Asm.seqSize arch (al.map (selOps k c mb {}).op)) (by
        have h1 := hL.xfer_len g; have := hL.xfer_pos
        simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
        rw [Asm.seqSize_append, Asm.seqSize_append]; omega) (by simpa using hx))
  have hE123 : Sel.RunBefore (A := arch) linux oracle
      (fun x => Sel.ownSite P AP symTab x.regs.rip = true ∨ avoid x.regs.rip = false) (m, t)
      (al.length + 1 + c₃) :=
    (hEA.add hrunA (Sel.RunBefore.one (.inl hsite))).add (L1.trans L2).run fun r hr y hy => by
      obtain ⟨z, hz, hz1⟩ := run_shift_fst hy
      rw [hz1]; exact .inr (Bool.or_eq_false_iff.1 (hq3A r z (by omega) hz)).1
  have hcnt : (counts k c mb (lf.live P)).ins P s.fn s.pc fn (.call g args d) =
      ((abiOps k c mb {}).callOps c d gf.ret.length al).length + 1 + (fpEntry.length + 1 + min k gf.frame) := by
    have h := hal'
    simp only [conv_k, conv_c, conv_live] at h
    simp only [counts, instrs, hgf, h]
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil] at hcnt
  have hcf : Sel.calleeFrame P g = gf.frame := by simp [Sel.calleeFrame, hgf]
  rw [hcf]
  -- the import's outcome in Lin is the machine's, because both read the same owned bytes
  have hon := hok.onOwned oracle _ t₂.mem.bytes s.mem s.world (argWords_length _ _ _) hagree
    (hw2' ▸ hpreM) hpreL
  have hov := hok.overLe oracle (argWords k e.sig vs) s.mem s.world
  rw [hw2'] at hpost3 hcost3
  rw [hon.2.2.2] at hcost3
  simp only [Imp.exec, Export.imp]
  split at hpost3
  · -- the callee halted
    rename_i hh
    refine ⟨al.length + 1 + c₃, t₃, L123.run, by omega, by omega, Or.inr ⟨by rw [← hon.2.1]; exact hh,
      by rw [hpost3, hon.2.1], by omega⟩, L123.all,
      Sel.machRun_state_add hR.state L123.run, hcntN _ (by omega), hE123⟩
  · -- the callee returned to the end of the `call` with its results in `rax` and `rdx`
    rename_i hh
    have hP := hpost3
    have hsp3 : t₃.regs.gpr .rsp = Sel.wa lo j := hP.sp.trans hsp28
    have hF03 : Memory.Frame m.mem t₃.mem := hF02.trans hP.frame
    have hwx3 : t₃.mem.WxorX := hF03.wxorx hM.wx
    have hR3 : Sel.Region t₃.mem lo N := Sel.region_frame hM.region hF03
    have hh3 : t₃.world.halted = false := by rw [hP.world]; simpa using hh
    have hrip3 := hP.pc
    rw [hsp2, Sel.readWord_wa hR2 (by omega), hra2, Option.some.injEq] at hrip3
    have hrets : ∃ gf', P.funs[g]? = some gf' ∧ gf'.ret.length = e.sig.rets := hok.rets
    obtain ⟨gf', hgf', hgr⟩ := hrets
    rw [hgf] at hgf'; cases hgf'
    -- the preserved registers below `k` hold what they held before the call
    have hc := hL.nArg_le
    have hCk : C.k = k := rfl
    have hCc : C.c = c := rfl
    have hCk' : (conv k c mb {} bt lf).k = k := rfl
    have hCc' : (conv k c mb {} bt lf).c = c := rfl
    have hCw : (conv k c mb {} bt lf).fw fn = C.fw fn := rfl
    have hCo : (conv k c mb {} bt lf).off fn = C.off fn := rfl
    have hreg₀ := hL.argLd_keeps hO
      (by simp only [List.length_drop, Nat.zero_add]; have := hlen.2; omega) hother1
    have hkeep3 : ∀ y, y < C.k → C.reg t₃.regs y = C.reg m.regs y := fun y hy => by
      rw [← hreg₀ y hy]
      show t₃.regs.gpr (loc k y) = t₁.regs.gpr (loc k y)
      rw [show loc k y = preg y from ite_eq_left hy]
      exact (hP.saved _ (preg_mem_saved (by have := hk.1; simp only [maxK] at this; omega))).trans
        (hg2 _ (preg_ne_rsp y))
    have hB1 := Sel.runIs_regOk hst1 hrun1 hM.regOk
    have hB3 : C.regOk symTab t₃.regs := KeepsCaller.of_eq (fun y _ h2 =>
      (hP.saved _ (preg_mem_saved (by simp only [maxK] at h2; omega))).trans
        (hg2 _ (preg_ne_rsp y))) hB1
    -- the result moves
    obtain ⟨m₄, hr₄, hs₄, hlen₄, hS₄, hsp₄, hslot₄, hq₄, hp₄⟩ := hL.res.run_retW (oracle := oracle) (a := a) hO hE
      (List.mem_of_getElem? hM.hfn) hok'
      (Nat.le_trans (Nat.add_le_add_left (C.fw_call fn _ _ _ (List.mem_of_getElem? hi)) j) hM.room) hdst
      (Nat.le_of_not_lt hnr) hrw hR3 hsp3 trivial hh3 trivial
    dsimp only [Sel.AbiOps.res] at hp₄ hslot₄ hlen₄
    obtain ⟨hrunS, -, hpcS, hallS⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws
      (t + (al.length + 1 + c₃))
      (by obtain ⟨i1, i2, i3, i4, i5⟩ := hc₃; exact ⟨i1, i2, i3, i4, Sel.codeAt_frame hM.wx hF03 _ _ i5⟩)
      hrip3.symm hwx3 hs₄ hr₄
    have L4 : Sel.Leg (A := arch) linux oracle Q t₃ (t + (al.length + 1 + c₃)) rw.length m₄ :=
      Sel.Leg.of_run hrunS (hallS.mono fun x hx => hQj x (hx.trans hsp3))
    have L := L123.trans L4
    have hES := (Sel.Ops.run_ops_pcIn (oracle := oracle) hO asmLaws laws
      (t + (al.length + 1 + c₃))
      (by obtain ⟨i1, i2, i3, i4, i5⟩ := hc₃; exact ⟨i1, i2, i3, i4, Sel.codeAt_frame hM.wx hF03 _ _ i5⟩)
      hrip3.symm hwx3 hs₄ hr₄).mono (E' := fun x : MState Regs =>
        Sel.ownSite P AP symTab x.regs.rip = true ∨ avoid x.regs.rip = false)
      fun x hx => .inl (ownSite_of_pcIn hM.hfn hM.hf hM.addr hC.blk
        (o := Asm.seqSize arch (al.map (selOps k c mb {}).op) + Asm.seqSize arch [(abiOps k c mb {}).xfer g])
        (len := Asm.seqSize arch (rw.map (selOps k c mb {}).op))
        (by
          simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
          rw [Asm.seqSize_append, Asm.seqSize_append]; omega)
        (by simp only [UInt64.ofNat_add, UInt64.add_assoc] at hx ⊢; exact hx))
    -- the memory after the call holds Lin's heap after the call
    obtain ⟨hblk₁, hkeep₁⟩ := importHeap (owned := e.sig.Owned (argWords k e.sig vs))
      (h' := (e.mean oracle (argWords k e.sig vs) s.mem s.world).bytes) hN64 hF03 hBk hpl hown
      (fun y hy => (hP.owned y hy).trans (hon.2.2.1 y hy))
      (fun y hno hy => by
        rw [hP.other y hno (fun hs => by
          have := scratch_range hsp2 (by omega) hN64 (by omega) y hs; omega)]
        exact hup2 y hy)
      (fun y hno => hok.keeps oracle _ s.mem s.world y hno)
    have hM₁ := matchAt_heap
      (s' := { s with mem := (e.mean oracle (argWords k e.sig vs) s.mem s.world).bytes
                      blocks := { s.blocks with calls := s.blocks.calls + 1 } })
      (m' := { m with mem := t₃.mem })
      hM rfl rfl rfl rfl rfl rfl rfl rfl rfl hwx3 hF03 hblk₁ hkeep₁
    have hsv := hL.saves_result hgf hM.hfn hi hdst
    have hroom := hM.room
    have hod := C.off_data fn
    have hres : ∀ i, i < gf.ret.length → (selOps k c mb {}).get t₃.regs (abiRes i) =
        (e.mean oracle (argWords k e.sig vs) s.mem s.world).rets.getD i 0 := fun i hi => by
      have h2 : i < 2 := by have := hok.fits.2; omega
      have hl := hP.len
      have := hP.rets i (by omega)
      rw [← hon.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        ← this]
      match i, h2 with
      | 0, _ => rfl
      | 1, _ => rfl
    have hlo : (e.mean oracle (argWords k e.sig vs) s.mem s.world).rets.length = gf.ret.length := by
      rw [← hon.1, hP.len, hgr]
    -- the call block's result moves leave the next frame in every location the call does not kill
    let sN : Lin.State :=
      { s with pc := s.pc + 1
               frame := s.frame.writes d (e.mean oracle (argWords k e.sig vs) s.mem s.world).rets
               mem := (e.mean oracle (argWords k e.sig vs) s.mem s.world).bytes
               world := (e.mean oracle (argWords k e.sig vs) s.mem s.world).world
               clock := s.clock + (e.sig.cost oracle (argWords k e.sig vs) s.mem s.world - e.over)
               blocks := { s.blocks with calls := s.blocks.calls + 1 } }
    obtain ⟨s'', hRR, hM''⟩ := Sel.sim_leg_kill (s' := sN) hM₁ hi hsel.clobOk hC.blk
      (hsp₄.trans (hsp3.trans hM.sp.symm)) hS₄.frame
      (by
        rw [hpcS]
        simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
        rw [Asm.seqSize_append, Asm.seqSize_append]
        simp only [UInt64.ofNat_add, UInt64.add_assoc]
        rfl)
      (Sel.runIs_regOk hs₄ hr₄ hB3) (by rw [hS₄.world, hP.world, hon.2.1])
      (by simp only [sN]; rw [← hon.2.1]; simpa using hh) rfl rfl rfl rfl rfl
      (fun i h1 h2 => hq₄ i (by omega) fun x h1' _ _ e => by
        have := C.fw_slot fn x (by omega) h1'; omega)
      (fun y hy hky => by
        have hcl := hM₁.locs y hy
        simp only [Sel.locVal, sN]
        rw [Sel.writes_apply, hlo]
        by_cases hyc : y < C.k + C.c
        · rw [ite_eq_left hyc] at hcl ⊢
          rw [hO.reg_get _ _ hyc, hp₄ y hyc]
          by_cases hd : d ≤ y ∧ y < d + gf.ret.length
          · rw [ite_eq_left hd, ite_eq_left hd]; exact hres _ (by omega)
          · rw [ite_eq_right hd, ite_eq_right hd]
            have hyk : y < C.k := by
              rcases hky with h | h
              · refine Nat.lt_of_not_le fun hky => ?_
                rw [hL.kill_call _ _ _ y hky hyc] at h
                cases h
              · simp [RegAlloc.Live.defs, RegAlloc.retLen, hgf] at h; omega
            rw [← hO.reg_get _ _ (by omega), hkeep3 y hyk]; exact hcl
        · rw [ite_eq_right hyc] at hcl ⊢
          have hyN : j + y - C.c < N := by
            have := C.fw_slot fn y hy (by omega); omega
          by_cases hd : d ≤ y ∧ y < d + gf.ret.length
          · rw [ite_eq_left hd, hslot₄ y (by omega) hd.1 hd.2]; exact hres _ (by omega)
          · rw [ite_eq_right hd, hq₄ _ hyN fun x h1 h2 h3 e => hd ⟨by omega, by omega⟩]; exact hcl)
      (fun x h1 h2 => hq₄ _ (by omega) fun x' h1' _ _ e => by omega)
      (fun i h1 h2 => hq₄ i h2 fun x h1' _ _ e => by have := C.fw_slot fn x (by omega) h1'; omega)
      (fun x hx hs => by
        have hd : ¬ (d ≤ x ∧ x < d + gf.ret.length) := fun hd => by
          rw [hsv x hx hd.1 hd.2] at hs; cases hs
        rw [hO.reg_get _ _ (by omega), hp₄ x (by omega), ite_eq_right hd, ← hO.reg_get _ _ (by omega)]
        exact hkeep3 x hx)
      (fun h => by rw [C.lra_call _ _ _ _ (List.mem_of_getElem? hi)] at h; cases h)
    -- the run counts one entry, the `call`
    have hRA := runAt_oneEntry (s' := sN) (n₁ := al.length) hR L.run (by omega) hrunA hentry1
      (fun i y hi hne hy => by
        by_cases h1 : i < al.length
        · exact Sel.quiet_of_keep laws hrunA hallA i h1 _ hy
        by_cases h2 : i < al.length + 1 + c₃
        · obtain ⟨r, rfl⟩ : ∃ r, i = al.length + 1 + r := ⟨i - al.length - 1, by omega⟩
          rw [Sem.run_add_of (L1.trans L2).run] at hy
          obtain ⟨z, hz, hz1⟩ := run_shift_fst hy
          have := hq3 r z (by omega) hz
          simp only at hz1; rw [hz1]; exact this
        · obtain ⟨r, rfl⟩ : ∃ r, i = al.length + 1 + c₃ + r := ⟨i - al.length - 1 - c₃, by omega⟩
          rw [Sem.run_add_of L123.run] at hy
          exact Sel.quiet_of_keep laws hrunS hallS r (by omega) _ hy)
      rfl rfl
    have hb := (C.flex P).blocks hRR
    have hpre0 : ((abiOps k c mb {}).resPre d).length = 0 := rfl
    have hlen₅ : rw.length ≤ Sel.CallOps.resFuel e.sig.rets := by rw [← hgr]; omega
    refine ⟨al.length + 1 + c₃ + rw.length, m₄, L.run, by omega, by omega,
      Or.inl ⟨⟨s'', hRR, ⟨hRA.state, hb ▸ hRA.oracle, hb ▸ hRA.calls⟩, fn, f, a, j, hM''⟩, ?_, ?_⟩, L.all,
      Sel.machRun_state_add hR.state L.run, hcntN _ (by omega), hE123.add L123.run hES⟩
    · rw [← hon.1]; exact hP.len
    -- the bytes outside the region: kept by the `call`, by the import, which owns only bytes of
    -- live blocks, and by the result moves, which store only inside the region
    intro y hy
    have hyo : y.toNat < lo ∨ lo + 8 * N ≤ y.toNat := by
      refine Classical.byContradiction fun hc => hy ?_
      simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat']
      have := y.toNat_lt; rw [Nat.mod_eq_of_lt (a := lo) (by omega)]; omega
    have h2 : t₂.mem.bytes y = m.mem.bytes y := by
      rw [hby2 y (fun hin => by
        have := toNat_inRange (by omega) hin; unfold Memory.InRange at hin; omega), hmem1]
    have h3 : t₃.mem.bytes y = m.mem.bytes y := by
      rw [hP.other y (fun ho => by
          obtain ⟨blk, hb, hin⟩ := hown y ho
          have := hpl blk hb
          have := toNat_inRange (by omega) hin
          unfold Memory.InRange at hin; omega)
        (fun hs => by have := scratch_range hsp2 (by omega) hN64 (by omega) y hs; omega)]
      exact h2
    -- the result moves run from the memory with write permission kept only on the region too
    have hnR := Memory.restrict_narrow t₃.mem (footW lo N)
    have hR3N : Sel.Region (t₃.mem.restrict (footW lo N)) lo N := by
      refine ⟨fun i hi => ⟨by rw [hnR.readable]; exact (hR3.rw i hi).1, ?_⟩, hR3.top⟩
      simp only [Memory.restrict_writable, (hR3.rw i hi).2, Bool.true_and, footW,
        decide_eq_true_eq, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨m₄N, hr₄N, hs₄N, -⟩ := hL.res.run_retW (oracle := oracle) (a := a) hO hE
      (List.mem_of_getElem? hM.hfn) hok'
      (Nat.le_trans (Nat.add_le_add_left (C.fw_call fn _ _ _ (List.mem_of_getElem? hi)) j) hM.room) hdst
      (Nat.le_of_not_lt hnr) hrw (t := { t₃ with mem := t₃.mem.restrict (footW lo N) }) hR3N hsp3
      trivial hh3 trivial
    obtain ⟨hrunSN, -⟩ := Sel.Ops.run_ops (oracle := oracle) (t := { t₃ with mem := t₃.mem.restrict (footW lo N) })
      hO asmLaws laws (t + (al.length + 1 + c₃))
      (by obtain ⟨i1, i2, i3, i4, i5⟩ := hc₃
          exact ⟨i1, i2, i3, i4, hnR.codeAt _ _ (Sel.codeAt_frame hM.wx hF03 _ _ i5)⟩)
      hrip3.symm (Memory.restrict_wx hwx3 _) hs₄N hr₄N
    obtain ⟨m', hrw', hn'⟩ := run_narrow _ hnR hrunSN
    have heq := hrunS.symm.trans hrw'
    have h4 : m₄.mem = m' := by
      injection heq with h; injection h with h1; rw [h1]
    rw [h4]
    show m'.bytes y = m.mem.bytes y
    rw [← congrFun hn'.bytes y, (run_frame _ _ _ hrunSN).2.2 y (by
      simp only [Memory.restrict_writable, footW, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inr (by omega))]
    exact h3


open Millipede.X64 in
/-- At a call of an import from a Lin state related to the module's machine run, the block Lin
pushes for the import, of any size no larger than the import's stack, lies in the stack region.
The proof is `callSym_push`'s: the fill read at the call has gap 0, so the block ends at the
running block's `below`, and the open stack bound puts its start inside the region. -/
theorem callSym_place {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {AP : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} {es : List Export} {bt : Sel.Bottom}
    {lf : RegAlloc.LiveFn} (hk : KC k c) (hsel : SelectedWith k c mb lf P AP) (hwf : P.Wf)
    (hNB : (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
      ((conv k c mb {} bt lf).root P) 0 ≤ 8 * N)
    (hsiteI : ∀ g e, es[g]? = some e → ∀ a, symTab (Sel.fnSym g) = some a →
      Sel.ownSite P AP symTab a = false)
    (hsized : Sel.CodeSized P AP)
    (hstub : ∀ (g : Nat) (gf : Lin.Fn), P.funs[g]? = some gf → gf.code = [] → gf.data = 0)
    {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State} {m : MState Regs} {t : Nat} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j g : Nat} {args : List Flat.Operand} {d : Nat} {e : Export}
    (hM : Sel.MatchAt (conv k c mb {} bt lf) P AP symTab lo N s m fn f a j)
    (hR : Sel.RunAt linux (Sel.ownRun linux (conv k c mb {} bt lf) P AP symTab oracle m₀) s (m, t))
    (hi : fn.code[s.pc]? = some (.call g args d)) (he : es[g]? = some e)
    (hdep : odepth (conv k c mb {} bt lf).frameModel P (es.map (Export.imp k)) s ≤
      (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
        ((conv k c mb {} bt lf).root P) 0) :
    ∀ dr, dr ≤ (e.imp k).stack →
      lo ≤ (s.blocks.calleeBase dr).toNat ∧ (s.blocks.calleeBase dr).toNat + dr ≤ lo + 8 * N := by
  have hL := abiOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf) (P := P)
    (ms := Sel.fnSym P.main)
  have hO := selOps_laws (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk
  have hE := selOps_extP (k := k) (c := c) (mb := mb) (pl := {}) (bt := bt) (lf := lf)
    (lvo := lf.live P) (ms := Sel.fnSym P.main) (Ps := P) hk platOk_linux
  have himp : impAt P (es.map (Export.imp k)) s = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn, g, hM.hfn, hi, by simp [he]⟩
  -- the call block's argument moves reach the `call`
  obtain ⟨b, hC⟩ := Sel.ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨hg, hargs, gf, hgf, -, hdst⟩ := hC.wf
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_call, hgf] at hsi
  simp only [Sel.AbiOps.callBlock] at hsi
  split at hsi
  rotate_left
  · cases hsi
  rename_i hlen
  split at hsi
  rotate_left
  · cases hsi
  rename_i al rw hal' hrw
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hok' := hC.sel.ok
  obtain ⟨_, _, _, hk', -⟩ := Sel.select_spec hsel.sel
  obtain ⟨fg, hfg, hsfg⟩ := hk' g gf hgf
  have hnr : ¬ (abiOps k c mb {}).maxRet < gf.ret.length := Nat.not_lt.2 (hL.fnOk_ret gf hsfg.ok)
  obtain ⟨t₁, hrun1, hst1, hmem1, hw1, hsp1, -, -, -⟩ := hL.run_argLd (oracle := oracle) hO hE hM
    hok' (fun x hx => hargs x (List.mem_of_mem_drop hx))
    (by simp only [List.length_drop, Nat.zero_add]; have := hlen.2; omega) hal'
  have hcode := hC.code
  simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil, List.append_assoc] at hcode
  obtain ⟨hc₁, hc₂⟩ := Sel.seqAt_append asmLaws hcode
  obtain ⟨hc₂, -⟩ := Sel.seqAt_append asmLaws hc₂
  obtain ⟨hrunA, -, hpcA, hallA⟩ := Sel.Ops.run_ops (oracle := oracle) hO asmLaws laws t hc₁ hM.rip hM.wx hst1 hrun1
  -- the import's stack lies below the running frame's word
  have hdep' : s.depth (conv k c mb {} bt lf).frameModel P + (e.imp k).stack ≤
      (needsOpen (conv k c mb {} bt lf).frameModel (es.map (Export.imp k)) P).getD
        ((conv k c mb {} bt lf).root P) 0 := by
    simpa only [odepth, himp] using hdep
  have hdl := hM.depth_le
  have htop := hM.region.top
  have hjN := (Sel.matchAt_room hM).1
  have hjS : (e.imp k).stack ≤ 8 * j := by omega
  have hj0 : 0 < j := by simp only [Export.imp] at hdep'; omega
  have hN64 : lo + 8 * N < 2 ^ 64 := by omega
  -- the `call` is a counted entry, whose fill has gap 0
  obtain ⟨ag, hag'⟩ := seqAt_callSym hc₂
  have hagS : symTab (Sel.fnSym g) = some ag := hag'
  obtain ⟨t₂, hst2, -⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := t + al.length) (lo := lo) (N := N) (i := j - 1)
      (hmem1 ▸ hc₂) hag' hpcA (by rw [show j - 1 + 1 = j by omega]; exact hsp1.trans hM.sp) (by omega)
      (hmem1 ▸ hM.region) (by rw [hw1]; exact hM.halted)
  have hcallAt : arch.isa.callAt t₁ = some ag := callAt_callSym (hmem1 ▸ hc₂) hag' hpcA
  have hsite : Sel.ownSite P AP symTab (arch.isa.pc t₁.regs) = true := by
    rw [hpcA]; refine Sel.ownSite_of_block hM.hfn hM.hf hM.addr hC.blk ?_
    have h1 := hL.xfer_len g; have := hL.xfer_pos
    simp only [Sel.AbiOps.callOps, ite_eq_right hnr, List.append_nil]
    rw [Asm.seqSize_append, Asm.seqSize_append, h1]; omega
  have hentry1 : Sel.ownEntry P AP symTab t₁ = true := by
    simp only [Sel.ownEntry, hcallAt, hsite, List.any_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true', show t₁.world.halted = false by rw [hw1]; exact hM.halted, true_and]
    exact ⟨fg, List.mem_iff_getElem?.2 ⟨g, by
      rw [List.getElem?_take, ite_eq_left (List.getElem?_eq_some_iff.1 hgf).1]; exact hfg⟩,
      by rw [hsfg.name]; exact hagS⟩
  let run := Sel.ownRun linux (conv k c mb {} bt lf) P AP symTab oracle m₀
  have hst1R : run.state (t + al.length) = some (t₁, t + al.length) :=
    Sel.machRun_state_add hR.state hrunA
  have hent1 : run.entryAt (t + al.length) = true := (Sel.machRun_entryAt hst1R).trans hentry1
  have hcnt1 : run.entryCount (t + al.length) = s.blocks.calls := by
    rw [hR.calls]
    exact Sel.entryCount_none _ fun i hi => by
      obtain ⟨y, hy⟩ := Sel.M_run_mid hrunA (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add hR.state hy)).trans
        (Sel.quiet_of_keep laws hrunA hallA i hi _ hy)
  have hgap : (s.blocks.oracle s.blocks.calls).gap = 0 := by
    rw [hR.oracle, ← hcnt1, MachineRun.oracle_at _ hent1 hst1R]
    exact ownFill_gap_zero hcallAt (hsiteI g e he ag hagS) hsized hstub
  -- the pushed block ends at the running block's `below`
  obtain ⟨blk, rest, hbs, hbelow⟩ := Sel.framesB_head hM.frames
  have hcur : s.blocks.cur = blk := (List.cons.inj hbs).1
  have hwaj : (Sel.wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
  -- with gap 0 the block starts `dr` below the running block's `below`, the running frame's word
  intro dr hdr
  have hbel : s.blocks.cur.below.toNat = lo + 8 * j := by rw [hcur, hbelow, hwaj]
  have hcb : (s.blocks.calleeBase dr).toNat = lo + 8 * j - dr := by
    simp only [Blocks.calleeBase, Fill.calleeBase, clampGap, gapCap, hgap]
    rw [UInt64.toNat_sub_of_le, UInt64.toNat_ofNat_of_lt'] <;>
      first | omega | (simp only [UInt64.size] at *; omega) |
        (rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt'] <;>
          first | omega | (simp only [UInt64.size] at *; omega))
  omega

end Millipede.Comp.X64
