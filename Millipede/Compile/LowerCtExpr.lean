module

public import Millipede.Compile.LowerCtStep
import Millipede.Meta.ProofTactics

/-!
# Constant-time leakage-equivalence lemmas for Core expressions

Proves `lowerExp_sameLeak` by structural induction over Core expressions using the symmetric
`Side`-indexed relational step calculus, paired scope brackets, `CtTagChain`, and `SafeFlat`
combinators from `Millipede.Compile.LowerCtBase` and `Millipede.Compile.LowerCtStep`.

## Theorem map

* Pure `SafeFlat` leaves: `leaf_sf` covering `.brk`, `.cont`, `.atom`, `.ret`, `.un`, `.len`,
  `.mk`, and `.ctor`.
* Operations, reads, and `refBound`: `bin_sameLeak`, `checked_sameLeak`, `read_sameLeak`,
  `refBound_sameLeak`.
* Structured control flow: `seq_sameLeak`, `ite_sameLeak`, `assign_sameLeak`, `letIn_sameLeak`.
* Multi-way branches: `switch_sameLeak`, `matchEnum_sameLeak`.
* Loops: `loop_sameLeak` using `Lower.Sim.LoopRun`.
* Calls and top-level dispatch: `call_sameLeak`, `lowerExp_sameLeak`.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## Pure `SafeFlat` leaf cases -/

/-- Pure leaf expressions whose evaluation preserves cells and whose lowered code is `SafeFlat`
for any 64-bit scope and bounded `ctPub` satisfy `SameLeakHyp`. -/
private theorem leaf_sf {pe : PairEnv} {e : Exp}
    (hc : ∀ {ctx st out}, e.eval ctx st = some out → out.state.cells = st.cells)
    (hs :
      ∀ {scope alloc after dest code},
        scope.width = .w64 →
          (ctPub scope dest).Bounded alloc.nextSlot →
          lowerExp scope e dest alloc = .ok (code, after) →
          ∃ post, SafeFlat (ctPub scope dest) code post) :
    SameLeakHyp pe e := fun _ hg =>
  ⟨leaf_refAgree hg.ct fun s => hc (hg.run s).eval,
    let ⟨_, sf⟩ :=
      hs (hg.ct.inv .left).scopeWidth (ctPub_bounded (hg.ct.inv .left).allocated hg.hd)
        (hg.run .left).before.lowered
    of_safeFlat hg sf⟩

/-- Lowered code of `.atom a` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_atom_code {cs : CtState} {low : Lowered} {a : Atom} (ct : CtInv cs)
    (hlow : lowerExp cs.scope (.atom a) low.dest cs.alloc = .ok (low.code, low.after))
    (hd : DestAgree cs.alloc low.dest cs.fst) :
    SafeFlat (ctPub cs.scope low.dest) low.code
      ((ctPub cs.scope low.dest).clear (destWrites low.dest)) := by
  obtain ⟨rS, a₁, hsrc⟩ := mBind_ok (by simpa only [lowerExp_atom] using hlow)
  rcases rS with ⟨c₁, src, ty⟩
  obtain ⟨c₂, a₂, hcp⟩ := mBind_ok hsrc.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  have hso :=
    safe_atomSrc_step (pub := ctPub cs.scope low.dest) (ctPub_bounded (ct.inv .left).allocated hd)
      hsrc.1
  have hcp64 : Lower.copy .w64 ty src low.dest a₁ = .ok (c₂, a₂) := by
    rw [← (ct.inv .left).scopeWidth]
    exact hcp.1
  rw [← hcode]
  exact
    (SafeFlatBr.seq .tick
          (.seq hso.safe
            (safe_copy
              ⟨hso.bounded, fun _ _ h => by
                cases h
                simp, fun _ _ hdp => hso.le _ (by simp [hdp]), fun _ _ g h hdg => by
                have := hso.memSlot _ _ h
                have := hd.2 g hdg
                omega⟩
              hcp64))).weaken_post
      fun k ⟨hk, hne⟩ => ⟨hso.le k hk, hne⟩

/-- Lowered code of `.ret a` is `SafeFlat` into `ctPub`. -/
private theorem safe_ret_code {scope alloc after dest code a} (hsw : scope.width = .w64)
    (hb : (ctPub scope dest).Bounded alloc.nextSlot)
    (hlow : lowerExp scope (.ret a) dest alloc = .ok (code, after)) :
    SafeFlat (ctPub scope dest) code (ctPub scope dest) := by
  obtain ⟨rS, _, hsrc⟩ := mBind_ok (by simpa only [lowerExp_ret] using hlow)
  obtain ⟨_, _, hret⟩ := mBind_ok hsrc.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hret.2
  have hso := safe_atomSrc_step (pub := ctPub scope dest) hb hsrc.1
  rw [← hcode]
  exact
    .seq .tick
      (.seq hso.safe
        (safe_emitReturn (post := ctPub scope dest) (src := rS.2.1)
          ⟨hsw, hso.bounded, fun _ hr => hso.le _ (by simp [hr]), fun _ _ hs => by simp [hs]⟩
          hret.1))

/-- Lowered code of `.un op ty a` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_un_code {scope alloc after dest code op ty atom} (hsw : scope.width = .w64)
    (hb : (ctPub scope dest).Bounded alloc.nextSlot)
    (hlow : lowerExp scope (.un op ty atom) dest alloc = .ok (code, after)) :
    SafeFlat (ctPub scope dest) code ((ctPub scope dest).clear (destWrites dest)) := by
  have hnw64 : ∀ sc : Core.Scalar, ¬(Width.w64.bytes < sc.bytes .w64) := fun sc => by
    cases sc <;> decide
  have hnw : ¬(scope.width.bytes < ty.bytes scope.width) := by
    rw [hsw]
    exact hnw64 ty
  obtain ⟨r, _, hop⟩ := mBind_ok (by simpa only [lowerExp_un, lowerUn, hnw, ↓reduceIte] using hlow)
  have htail := hop.2
  rw [hsw] at htail
  have hc := safe_atomOperand hsw hb hop.1
  have hbm := SlotSet.bounded_mono hb (grows_atomOperand' hop.1).slots
  have hmov := fun t =>
    SafeFlatBr.mov (pub := ctPub scope dest) (brs := noBr) (dst := t) (src := r.2) |>.set_false
  cases op with
  | not =>
    simp only [hnw64, ↓reduceIte] at htail
    cases ty <;> exact safe_tick_toDest hc hbm (fun _ => SafeFlatBr.bin_nvl rfl) htail
  | toU8W =>
    exact
      safe_tick_toDest hc hbm (fun _ => SafeFlatBr.bin_nvl rfl)
        (by simpa only [hnw64, ↓reduceIte] using htail)
  | toU8
  | conv _ => exact safe_tick_toDest hc hbm hmov (by simpa only [hnw64, ↓reduceIte] using htail)
  | convW target =>
    exact
      safe_tick_toDest hc hbm (fun t => (safe_convWNarrow target t r.2).set_false)
        (by simpa only [hnw64 target, ↓reduceIte] using htail)
  | toU64
  | toUsize =>
    simp only [hnw64, ↓reduceIte] at htail
    cases ty <;>
      first
      | exact safe_tick_toDest hc hbm hmov htail
      |
        exact
          safe_tick_toDest hc hbm
            (fun _ => by
              simpa [show Width.w64.bits = 64 from rfl] using SafeFlatBr.bin_nvl (op := .band) rfl)
            htail

/-- Lowered code of `.len p` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_len_code {scope alloc after dest code p} (hsw : scope.width = .w64)
    (hb : (ctPub scope dest).Bounded alloc.nextSlot)
    (hlow : lowerExp scope (.len p) dest alloc = .ok (code, after)) :
    SafeFlat (ctPub scope dest) code ((ctPub scope dest).clear (destWrites dest)) := by
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_len, lowerLen] using hlow)
  have htail := hres.2
  have hbm := SlotSet.bounded_mono hb (grows_resolvePlace' hres.1).slots
  have hcopy :
    ∀ {src : Src},
      (do
              return seqs [.tick 1, ← copy scope.width (.scalar .usize) src dest] : M Flat.Stmt)
            mid =
          .ok (code, after) →
        (∀ a o, src ≠ .mem a o) →
        SafeFlat (ctPub scope dest) code ((ctPub scope dest).clear (destWrites dest)) := by
    intro src h hnm
    obtain ⟨_, _, hcp⟩ := mBind_ok h
    obtain ⟨hcd, _⟩ := M.pure_ok.1 hcp.2
    rw [← hcd]
    exact
      .seq .tick
        (safe_copy_nonMem hbm hnm (fun _ _ h => by simp [ctPub, h])
          (by
            rw [← hsw]
            exact hcp.1))
  cases hty : r.ty with
  | slice _ _ =>
    cases hloc : r.loc with
    | pair _ => exact hcopy (by simpa only [hty, hloc] using htail) (by rintro _ _ ⟨⟩)
    | _ => exact (M.refuse_ok.1 (by simpa only [hty, hloc] using htail)).elim
  | arr _ n =>
    by_cases hbig : 2 ^ scope.width.bits ≤ n
    · exact (mRefuse_bind_ok (by simpa only [hty, hbig, ↓reduceIte] using htail)).elim
    · exact hcopy (by simpa only [hty, hbig, ↓reduceIte] using htail) (by rintro _ _ ⟨⟩)
  | _ => exact (M.refuse_ok.1 (by simpa only [hty] using htail)).elim

/-- Lowered code of `.mk ty args` is `SafeFlat` into `ctPub`. -/
private theorem safe_mk_code {scope alloc after dest code ty args} (hsw : scope.width = .w64)
    (hb : (ctPub scope dest).Bounded alloc.nextSlot)
    (hlow : lowerExp scope (.mk ty args) dest alloc = .ok (code, after)) :
    SafeFlat (ctPub scope dest) code (ctPub scope dest) := by
  simp only [lowerExp_mk, lowerMk] at hlow
  cases dest with
  | none =>
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
    rw [← hcode]
    exact .tick
  | mem a o =>
    have ha_pub : ctPub scope (.mem a o) a := by simp
    obtain ⟨_, _, hmd⟩ := mBind_ok (by simpa only [memDest] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
    have ⟨parts, hrest⟩ :
      ∃ parts : List (Ty × Nat),
        (do
              let zero ← zeroBytes scope.width.bytes (ty.size scope.width) a o
              let writes ←
                (parts.zip args).mapM fun ((pty, poff), arg) => do
                    let (c, src, _) ← atomSrc scope arg
                    return Flat.Stmt.seq c (← copy scope.width pty src (.mem a (o + poff)))
              return seqs ([Flat.Stmt.tick 1, zero] ++ writes))
            alloc =
          .ok (code, after) :=
      by
      have hr := hmd.2
      cases ty <;> try exact (mRefuse_bind_ok hr).elim
      all_goals
        have hp2 := mPure_bind_ok hr
        split at hp2
        · exact (mRefuse_bind_ok hp2).elim
        · exact ⟨_, hp2⟩
    obtain ⟨zero, _, hzero⟩ := mBind_ok hrest
    obtain ⟨_, _, hwrites⟩ := mBind_ok hzero.2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hwrites.2
    rw [← hcode]
    exact
      SafeFlatBr.seqs_cons .tick
        (SafeFlatBr.seqs_cons
          (safe_zeroBytes ha_pub (by simpa [hsw, show Width.w64.bytes = 8 by rfl] using hzero.1))
          (safe_mapM (SlotSet.bounded_mono hb (grows_zeroBytes' hzero.1).slots)
            (fun _ a₁ _ _ hbi hw => safe_atomSrc_copy hsw hbi ha_pub hw) hwrites.1))
  | _ => exact (mRefuse_bind_ok (by simpa only [memDest] using hlow)).elim

/-- Lowered code of `.ctor ty tag pay` is `SafeFlat` into `ctPub`. -/
private theorem safe_ctor_code {scope alloc after dest code ty tag pay} (hsw : scope.width = .w64)
    (hb : (ctPub scope dest).Bounded alloc.nextSlot)
    (hlow : lowerExp scope (.ctor ty tag pay) dest alloc = .ok (code, after)) :
    SafeFlat (ctPub scope dest) code (ctPub scope dest) := by
  simp only [lowerExp_ctor, lowerCtor] at hlow
  cases dest with
  | none =>
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
    rw [← hcode]
    exact .tick
  | mem a o =>
    have ha_pub : ctPub scope (.mem a o) a := by simp
    obtain ⟨_, _, hmd⟩ := mBind_ok (by simpa only [memDest] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
    cases ty with
    | enum payloads _ =>
      have hr := mPure_bind_ok hmd.2
      cases hget : payloads.get? tag with
      | none => exact (mRefuse_bind_ok (by simpa only [hget] using hr)).elim
      | some _ =>
        have hr2 := mPure_bind_ok (by simpa only [hget] using hr)
        split at hr2
        · exact (mRefuse_bind_ok hr2).elim
        · obtain ⟨_, _, hzero⟩ := mBind_ok hr2
          obtain ⟨tw, _, hacc⟩ := mBind_ok hzero.2
          obtain ⟨_, a₄, hsrc⟩ := mBind_ok hacc.2
          obtain ⟨wr, a₅, hwr⟩ := mBind_ok hsrc.2
          obtain ⟨hcode, _⟩ := M.pure_ok.1 hwr.2
          obtain ⟨_, ha₃⟩ := accessOf_ok hacc.1
          rw [ha₃] at hsrc
          have hsc :=
            (safe_atomSrc_copy hsw (SlotSet.bounded_mono hb (grows_zeroBytes' hzero.1).slots) ha_pub
                (M.bind_ok.2
                  ⟨_, a₄, hsrc.1, M.bind_ok.2 ⟨wr, a₅, hwr.1, M.pure_ok.2 ⟨rfl, rfl⟩⟩⟩)).1
          rw [← hcode]
          exact
            .seq .tick
              (.seq
                (safe_zeroBytes ha_pub
                  (by simpa [hsw, show Width.w64.bytes = 8 by rfl] using hzero.1))
                (.seq (.store (w := tw) ha_pub) hsc))
    | _ => exact (mRefuse_bind_ok hmd.2).elim
  | _ => exact (mRefuse_bind_ok (by simpa only [memDest] using hlow)).elim

/-- Lowered code of `.brk` or `.cont` is `SafeFlat` into `ctPub`. -/
private theorem safe_jump_code {scope alloc after dest code e} (hj : e = .brk ∨ e = .cont)
    (hlow : lowerExp scope e dest alloc = .ok (code, after)) :
    SafeFlat (ctPub scope dest) code (ctPub scope dest) := by
  rcases hj with rfl | rfl <;>
    ( simp only [lowerExp_brk, lowerExp_cont] at hlow
      split at hlow
      · obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
        rw [← hcode]
        exact .seq .tick (.br fun _ => False.elim)
      · exact (M.refuse_ok.1 hlow).elim)

/-! ## Binary, checked, read, and `refBound` expressions -/

/-- Normal-reaching witness for binary scalar expressions `.bin` and `.checked` whose operands
evaluate to scalars in `.w64`. -/
private theorem scalar_bin_reaches {pe e} {g : ExpCtx pe e} (hg : g.Ok)
    (hev : ∀ s, ∃ v, g.out s = ⟨.normal v, (g.st s).tick⟩) :
    ∀ s, ∃ f, Reaches (pe.lctx s).ctx g.low.code (g.fst s) f := fun s => by
  obtain ⟨_, hout⟩ := hev s
  exact (hg.run s).reachesNormal hout (hg.ct.ctx s)

/-- Binary scalar operations `.bin op ty lhs rhs` preserve `RefAgree` and `SameLeak`. -/
private theorem bin_sameLeak {pe : PairEnv} {op : Core.BinOp} {ty : Core.Scalar} {lhs rhs : Atom} :
    SameLeakHyp pe (.bin op ty lhs rhs) := fun g hg => by
  refine ⟨leaf_refAgree hg.ct fun s => (Exp.eval_leaf trivial (hg.run s).eval).1, ?_⟩
  have hsw := (hg.ct.inv .left).scopeWidth
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨r1, a₁, h1⟩ :=
    mBind_ok
      (by simpa only [lowerExp_bin, lowerBin, hnw, ↓reduceIte] using (hg.run .left).before.lowered)
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  obtain ⟨c3, _, h3⟩ := mBind_ok h2.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 h3.2
  have h3_64 := h3.1
  rw [hsw] at h3_64
  by_cases hvl : LabelCheck.isVarLatencyOp op = true
  · obtain ⟨ll, hll, hchk⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
    obtain ⟨lr, hlr, hchk⟩ := exBind_ok hchk
    simp only [hvl, Bool.true_and] at hchk
    split at hchk
    · simp [LabelCheck.refuse] at hchk
    rename_i hns
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
    have ev₁ := (hg.run .left).eval
    simp only [Exp.eval, hg.width .left] at ev₁
    cases ha₁ : lhs.evalScalar .w64 (g.st .left).cells ty <;> simp [ha₁] at ev₁
    cases hb₁ : rhs.evalScalar .w64 (g.st .left).cells ty <;> simp [hb₁] at ev₁
    obtain ⟨_, _, tao⟩ :=
      twoAtom_pub_reaches hg.ct.tick hg.hd ⟨h1.1, h2.1⟩ ⟨hll, hlr, hns.1, hns.2, ha₁, hb₁⟩
    have hsf :=
      safe_toDest (pub := twoAtomPub g.low.dest r1.2 r2.2) (dest := g.low.dest)
        ⟨tao.bounded, fun _ _ h => by simp [twoAtomPub, h], fun t =>
          (safe_binCode (op := op) (ty := ty) (t := t) r1.2 r2.2 (fun _ => tao.readsA)
              (fun _ => tao.readsB)).set_false⟩
        h3_64
    exact
      CtTail.runTick hcode.symm
        (scalar_bin_reaches hg fun s => by
          have ev := (hg.run s).eval
          simp only [Exp.eval, hg.width s] at ev
          cases ha : lhs.evalScalar .w64 (g.st s).cells ty <;> simp [ha] at ev
          cases hb : rhs.evalScalar .w64 (g.st s).cells ty <;> simp [hb] at ev
          obtain ⟨_, _, hout⟩ := ev
          exact ⟨_, hout.symm⟩)
        fun _ =>
        CtTail.seq_step tao.step₁ (CtTail.seq_step tao.step₂ (CtTail.of_safeFlat hsf tao.agree))
  · have hb := ctPub_bounded (hg.ct.inv .left).allocated hg.hd
    have hb₁ := SlotSet.bounded_mono hb (grows_atomOperand' h1.1).slots
    exact
      of_safeFlat hg
        (by
          rw [← hcode]
          exact
            .seq .tick
              (.seq (safe_atomOperand hsw hb h1.1)
                (.seq (safe_atomOperand hsw hb₁ h2.1)
                  (safe_toDest
                    ⟨SlotSet.bounded_mono hb₁ (grows_atomOperand' h2.1).slots, fun _ _ h => by
                      simp [h], fun t =>
                      (safe_binCode (op := op) (ty := ty) (t := t) r1.2 r2.2
                          (fun hv => absurd hv hvl) (fun hv => absurd hv hvl)).set_false⟩
                    h3_64))))

/-- Shared zero-tag-copy tail for `checked_mem_sameLeak` once the computation block is `SafeFlat`. -/
private theorem checked_mem_tail {pe op ty lhs rhs addr off c1 c2 a b a₂ d comp m1 m2}
    {g : ExpCtx pe (.checked op ty lhs rhs)} (hg : g.Ok)
    (tao :
      TwoAtomOut g.ctState.tick.pr g.ctState.tick.alloc a₂ (.mem addr off) c1 c2 a b
        g.ctState.tick.fst m1 m2)
    (hcompSf :
      SafeFlat (twoAtomPub (.mem addr off) a b) comp
        (((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1)))
    (hcont :
      (do
            let zero ← zeroBytes Width.w64.bytes ((Ty.unit.result (.scalar ty)).size .w64) addr off
            let tagW ← accessOf Width.w64.bytes
            let copyOk ←
              copy .w64 (.scalar ty) (.word (.slot a₂.nextSlot))
                  (.mem addr
                    (off +
                      Layout.payloadOffset .w64
                        (TyList.shapes .w64 (.cons (.scalar ty) (.cons .unit .nil)))))
            pure
                (seqs
                  [.tick 1, c1, c2, comp, zero,
                    .ite (.slot (a₂.nextSlot + 1)) (.store tagW (.slot addr) off (.imm 1))
                      (seqs [.store tagW (.slot addr) off (.imm 0), copyOk])]))
          { a₂ with nextSlot := a₂.nextSlot + 2 + d } =
        .ok (g.low.code, g.low.after)) :
    SameLeak pe.lctx g.low.code g.fst := by
  obtain ⟨zero, _, hzero⟩ := mBind_ok hcont
  obtain ⟨tw, _, hacc⟩ := mBind_ok hzero.2
  obtain ⟨cp, _, hcp⟩ := mBind_ok hacc.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
  let pub' := ((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1)
  have hb' : pub'.Bounded (a₂.nextSlot + 2 + d) :=
    SlotSet.bounded_mono
      (SlotSet.bounded_add (SlotSet.bounded_add tao.bounded (Nat.le_refl _)) (Nat.le_refl _))
      (by omega)
  have haddr' : pub' addr := by simp [pub', twoAtomPub]
  have hsf :
    SafeFlat (twoAtomPub (.mem addr off) a b)
      (seqs
        [comp, zero,
          .ite (.slot (a₂.nextSlot + 1)) (.store tw (.slot addr) off (.imm 1))
            (seqs [.store tw (.slot addr) off (.imm 0), cp])])
      pub' :=
    hcompSf.seq
      ((safe_zeroBytes haddr' (by simpa [show Width.w64.bytes = 8 by rfl] using hzero.1)).seq
        (.ite (by simp [pub']) (.store (show Operand.readsIn pub' (.slot addr) from haddr'))
          (.seq (.store (show Operand.readsIn pub' (.slot addr) from haddr'))
            ((safe_copy_nonMem (SlotSet.bounded_mono hb' (grows_zeroBytes' hzero.1).slots)
                  (by rintro _ _ ⟨⟩)
                  (by
                    rintro _ _ ⟨⟩
                    exact haddr')
                  hcp.1).weaken_post
              fun _ h' => ⟨h', by simp [destWrites]⟩))))
  exact
    CtTail.runTick hcode.symm
      (scalar_bin_reaches hg fun s => by
        have ev := (hg.run s).eval
        simp only [Exp.eval, hg.width s] at ev
        cases ha : lhs.evalScalar .w64 (g.st s).cells ty <;> simp [ha] at ev
        cases hb : rhs.evalScalar .w64 (g.st s).cells ty <;> simp [hb] at ev
        obtain ⟨_, _, hout⟩ := ev
        exact ⟨_, hout.symm⟩)
      fun _ =>
      CtTail.seq_step tao.step₁ (CtTail.seq_step tao.step₂ (CtTail.of_safeFlat hsf tao.agree))

/-- Checked-multiplication overflow computation is `SafeFlatBr` when both inputs are public. -/
private theorem checked_mul_wide_sf {pub : SlotSet} {a b : Flat.Operand} {n : Nat} {op : Flat.BinOp}
    (ha : Operand.readsIn pub a) (hb : Operand.readsIn pub b) :
    SafeFlatBr pub noBr
      (seqs
        [.bin n .mul a b, .bin (n + 2) op (.slot n) a, .bin (n + 1) .ne (.slot (n + 2)) b,
          .bin (n + 2 + 1) .ne a (.imm 0), .bin (n + 1) .band (.slot (n + 1)) (.slot (n + 2 + 1))])
      (pub.add n |>.add (n + 1)) := by
  have ha1 := Operand.readsIn_add n ha
  exact
    (SafeFlatBr.seq (SafeFlatBr.bin_pub ha hb)
          (.seq (SafeFlatBr.bin_pub (by simp) ha1)
            (.seq (SafeFlatBr.bin_pub (by simp) (Operand.readsIn_add _ (Operand.readsIn_add _ hb)))
              (.seq
                (SafeFlatBr.bin_pub (Operand.readsIn_add _ (Operand.readsIn_add _ ha1)) (by simp))
                (SafeFlatBr.bin_pub (by simp) (by simp)))))).weaken_post
      fun _ hk =>
      hk.elim Or.inl fun h =>
        h.elim (fun h => .inr (.inr (.inr (.inr (.inl h))))) fun h =>
          .inr (.inr (.inr (.inr (.inr h))))

/-- Extracts `TwoAtomOut` for a memory-destination `.checked` expression from `ctLowerOk` and left
evaluation. -/
private theorem checked_pub_atoms {pe op ty lhs rhs addr off c1 c2 a b a₁ a₂}
    {g : ExpCtx pe (.checked op ty lhs rhs)} (hg : g.Ok) (hdest : g.low.dest = .mem addr off)
    (h1 : Lower.atomOperand g.low.scope lhs g.low.before = .ok ((c1, a), a₁))
    (h2 : Lower.atomOperand g.low.scope rhs a₁ = .ok ((c2, b), a₂)) :
    ∃ m1 m2,
      TwoAtomOut g.ctState.tick.pr g.ctState.tick.alloc a₂ (.mem addr off) c1 c2 a b
        g.ctState.tick.fst m1 m2 := by
  have hlowOk := hg.hlow
  simp only [ctLowerOk] at hlowOk
  cases hll : atomLabel g.cells lhs <;> cases hlr : atomLabel g.cells rhs <;>
    simp [hll, hlr] at hlowOk
  have ev₁ := (hg.run .left).eval
  simp only [Exp.eval, hg.width .left] at ev₁
  cases ha₁ : lhs.evalScalar .w64 (g.st .left).cells ty <;> simp [ha₁] at ev₁
  cases hb₁ : rhs.evalScalar .w64 (g.st .left).cells ty <;> simp [hb₁] at ev₁
  exact
    twoAtom_pub_reaches hg.ct.tick
      (show DestAgree g.low.before (.mem addr off) g.fst
        by
        rw [← hdest]
        exact hg.hd)
      ⟨h1, h2⟩ ⟨hll, hlr, hlowOk.1, hlowOk.2, ha₁, hb₁⟩

/-- Memory-destination branch of `checked_sameLeak`, where both operands are public. -/
private theorem checked_mem_sameLeak {pe op ty lhs rhs addr off}
    {g : ExpCtx pe (.checked op ty lhs rhs)} (hg : g.Ok) (hdest : g.low.dest = .mem addr off) :
    SameLeak pe.lctx g.low.code g.fst := by
  have hsw := (hg.ct.inv .left).scopeWidth
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨r1, a₁, h1⟩ :=
    mBind_ok
      (by
        simpa only [lowerExp_checked, lowerChecked, hnw, ↓reduceIte] using
          (hg.run .left).before.lowered)
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  simp only [hdest] at h2
  obtain ⟨_, _, hmd⟩ := mBind_ok (by simpa only [memDest, hsw] using h2.2)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
  have hr1 := freshSlot_bind_ok hmd.2
  dsimp only at hr1
  have hcomp := freshSlot_bind_ok hr1
  rw [hsw] at hcomp
  dsimp only at hcomp
  rw [Nat.add_assoc, show (1 : Nat) + 1 = 2 from rfl] at hcomp
  obtain ⟨_, _, tao⟩ := checked_pub_atoms hg hdest h1.1 h2.1
  have ha1 := Operand.readsIn_add a₂.nextSlot tao.readsA
  cases op with
  | add =>
    refine
      checked_mem_tail (d := 0) hg tao (.seq (SafeFlatBr.bin_pub tao.readsA tao.readsB) ?_)
        (mPure_bind_ok hcomp)
    split
    · exact SafeFlatBr.bin_pub (by simp) ha1
    · exact SafeFlatBr.bin_pub (by simp) (by simp)
  | sub =>
    exact
      checked_mem_tail (d := 0) hg tao
        (.seq (SafeFlatBr.bin_pub tao.readsA tao.readsB)
          (SafeFlatBr.bin_pub ha1 (Operand.readsIn_add _ tao.readsB)))
        (mPure_bind_ok hcomp)
  | mul =>
    dsimp only at hcomp
    split at hcomp
    · have hq := freshSlot_bind_ok hcomp
      dsimp only at hq
      have hnz := freshSlot_bind_ok hq
      dsimp only at hnz
      rw [show a₂.nextSlot + 2 + 1 + 1 = a₂.nextSlot + 2 + 2 by omega] at hnz
      exact
        checked_mem_tail (d := 2) hg tao (checked_mul_wide_sf tao.readsA tao.readsB)
          (mPure_bind_ok hnz)
    · exact
        checked_mem_tail (d := 0) hg tao
          (.seq (SafeFlatBr.bin_pub tao.readsA tao.readsB) (SafeFlatBr.bin_pub (by simp) (by simp)))
          (mPure_bind_ok hcomp)

/-- Checked arithmetic `.checked op ty lhs rhs` preserves `RefAgree` and `SameLeak`. -/
private theorem checked_sameLeak {pe : PairEnv} {op : CheckedOp} {ty : Core.Scalar}
    {lhs rhs : Atom} : SameLeakHyp pe (.checked op ty lhs rhs) := fun g hg => by
  refine ⟨leaf_refAgree hg.ct fun s => (Exp.eval_leaf trivial (hg.run s).eval).1, ?_⟩
  have hsw := (hg.ct.inv .left).scopeWidth
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨_, a₁, h1⟩ :=
    mBind_ok
      (by
        simpa only [lowerExp_checked, lowerChecked, hnw, ↓reduceIte] using
          (hg.run .left).before.lowered)
  obtain ⟨_, _, h2⟩ := mBind_ok h1.2
  cases hdest : g.low.dest with
  | none =>
    simp only [hdest] at h2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 h2.2
    have hb := ctPub_bounded (hg.ct.inv .left).allocated hg.hd
    exact
      of_safeFlat hg
        (by
          rw [← hcode]
          exact
            .seq .tick
              (.seq (safe_atomOperand hsw hb h1.1)
                (safe_atomOperand hsw (SlotSet.bounded_mono hb (grows_atomOperand' h1.1).slots)
                  h2.1)))
  | mem _ _ => exact checked_mem_sameLeak hg hdest
  | _ =>
    simp only [hdest] at h2
    exact (mRefuse_bind_ok (by simpa only [memDest] using h2.2)).elim

/-- Proof-only public place-label and destination agreement premises for `read_core_sameLeak`. -/
private structure ReadPlaceOk (cs : CtState) (low : Lowered) (place : Core.Place) (pl : PlaceLabel)
    (path : Path) : Prop where
  /-- lowered scope matches `cs.scope` -/
  scopeEq : low.scope = cs.scope
  /-- initial allocator matches `cs.alloc` -/
  beforeEq : low.before = cs.alloc
  /-- `viewPlace` assigns label `pl` to `place` -/
  viewOk : viewPlace cs.cells place = .ok pl
  /-- all indices in `place` are public -/
  pubIdx : pl.index = false
  /-- `place` resolves to `path` in the first state -/
  resolve₁ : place.resolve .w64 (cs.st .left) = some path
  /-- destination agrees before the read -/
  destAgree : DestAgree cs.alloc low.dest cs.fst

/-- Reading a place with a public index path emits equal leakage traces. -/
private theorem read_core_sameLeak {cs low chk place pl path} {v : Side → Val} (ct : CtInv cs)
    (hruns :
      ∀ s,
        OneRun
          ⟨cs.pr.run s, low, chk, .read place, cs.st s, cs.fst s, ⟨.normal (v s), (cs.st s).tick⟩⟩)
    (hpl : ReadPlaceOk cs low place pl path) : SameLeak cs.pr.lctx low.code cs.fst := by
  have hlow := (hruns .left).before.lowered
  rw [hpl.scopeEq, hpl.beforeEq] at hlow
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_read] using hlow)
  obtain ⟨cp, a₂, hcp⟩ := mBind_ok hres.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using (hruns .left).before.typed)
  have hag_s : Agrees cs.scope chk.ctx := by simpa [← hpl.scopeEq] using (hruns .left).before.agrees
  obtain ⟨m, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨chk.ctx, place, r, mid, pty, path⟩) place ct.tick
      ⟨⟨hag_s, hres.1, hpty,
          (Core.Place.resolve_addSteps _ (cs.st .left) 1 place).trans hpl.resolve₁⟩,
        rfl, hpl.viewOk, hpl.pubIdx⟩
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct hpl.destAgree (grows_resolvePlace' hres.1) pok
  have hcp64 : Lower.copy .w64 r.ty r.loc.src low.dest mid = .ok (cp, a₂) := by
    have hc := hcp.1
    rw [(ct.inv .left).scopeWidth] at hc
    cases hloc : r.loc <;> simpa [hloc, Loc.src, not_isWide_w64] using hc
  let pub := (SlotSet.ofDest low.dest).or (.ofLoc r.loc)
  have hsf :=
    safe_copy (pub := pub)
      ⟨hb_pub, fun a o hs => by
        cases hloc : r.loc <;> simp [hloc, Loc.src] at hs
        simp [pub, hloc, hs.1], fun _ _ h' => by simp [pub, h'], fun a o g hs hdg => by
        cases hloc : r.loc <;> simp [hloc, Loc.src] at hs
        have hfits :=
          ((hruns .left).before.dest pty
              (by
                simpa only [Check.typeOf, hpty, bind, Except.bind, pure, Except.pure,
                  Except.ok.injEq] using (hruns .left).before.typed.symm)).fits
        rw [hdg] at hfits
        have ⟨ex, el, hsp⟩ : ∃ ex el, pty = .slice ex el := by
          cases pty <;>
            first
            | exact ⟨_, _, rfl⟩
            | simp [destFits, not_isWide_w64] at hfits
        subst hsp
        obtain ⟨_, hh, hty_h⟩ := by simpa only [hloc] using (pok.found .left).at_
        obtain ⟨_, v', hpv⟩ :=
          Inv.pathValue (c := ⟨cs.pr.run .left, cs.scope, cs.alloc, cs.st .left, cs.fst .left⟩)
            (ct.inv .left) hh
        obtain ⟨_, bytes, henc⟩ := hpv
        have :
          Ty.encodeIn .w64 (homeIn (cs.pr.run .left) cs.scope) (.slice ex el) v' = some bytes := by
          simpa [hty_h.1, resolvePlace_ty hag_s place hres.1 hpty] using henc.1
        simp [Ty.encodeIn] at this⟩
      hcp64
  exact
    CtTail.runTick hcode.symm (fun s => (hruns s).reachesNormal rfl (ct.ctx s)) fun _ =>
      CtTail.seq_step (pok.step ct.tick) (CtTail.of_safeFlat hsf hag)

/-- Place reads `.read p` preserve `RefAgree` and `SameLeak`. -/
private theorem read_sameLeak {pe : PairEnv} {p : Core.Place} : SameLeakHyp pe (.read p) :=
  fun g hg => by
  refine ⟨leaf_refAgree hg.ct fun s => (Exp.eval_leaf trivial (hg.run s).eval).1, ?_⟩
  obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hpl_idx
  obtain ⟨v, hv⟩ :=
    Side.choose fun s => by
      have ev := (hg.run s).eval
      simp only [Exp.eval, hg.width s] at ev
      cases hp : p.resolve .w64 (g.st s) <;> simp [hp] at ev
      obtain ⟨v, _, hout⟩ := ev
      exact ⟨v, hout.symm⟩
  have ev₁ := (hg.run .left).eval
  simp only [Exp.eval, hg.width .left] at ev₁
  cases hp₁ : p.resolve .w64 (g.st .left) <;> simp [hp₁] at ev₁
  exact
    read_core_sameLeak hg.ct
      (fun s => by
        have hr := hg.run s
        dsimp only [ExpCtx.spec] at hr
        rwa [hv s] at hr)
      ⟨rfl, rfl, viewPlace_of_placeLabel' hpl, by simpa using hpl_idx, hp₁, hg.hd⟩

/-- Shared inputs and proof assumptions for reference-bound initializer lemmas. This mixes data and
proof evidence. -/
private structure RefBoundIn (cs : CtState) where
  /-- reference-bound initializer expression -/
  bound : Exp
  /-- lowered initializer metadata -/
  low : Lowered
  /-- type-check and borrow-check metadata -/
  chk : Checked
  /-- Core outcome on each side -/
  out : Side → Core.Outcome
  /-- scope matches `cs.scope` -/
  scopeEq : low.scope = cs.scope
  /-- initial allocator matches `cs.alloc` -/
  beforeEq : low.before = cs.alloc
  /-- `OneRun` for `bound` on each side -/
  run : ∀ s, OneRun ⟨cs.pr.run s, low, chk, bound, cs.st s, cs.fst s, out s⟩
  /-- destination agrees before `bound` -/
  destAgree : DestAgree cs.alloc low.dest cs.fst
  /-- `refBound` succeeds on `bound` -/
  rb : ∃ cell direct, refBound cs.cells bound = some (.ok (cell, direct))
  /-- any borrow or slice initializer has a public index path -/
  idxOk :
    ∀ p,
      (bound = .borrow false p ∨ bound = .borrow true p ∨ ∃ ex lo hi, bound = .slice ex p lo hi) →
        ∃ pl, placeLabel cs.cells p = .ok pl ∧ pl.index = false

/-- Outcome of `refBound_sameLeak` carrying equal leakage traces and the shared value.
This is proof-only evidence. -/
private structure RefBoundOut {cs : CtState} (req : RefBoundIn cs) (v : Val) : Prop where
  /-- initializer emits equal Flat leakage traces -/
  sameLeak : SameLeak cs.pr.lctx req.low.code cs.fst
  /-- Core outcome produces `v` on each side -/
  val : ∀ s, req.out s = .value v (cs.st s).tick

/-- Shared slice-tail lowering continuation used by `refBound_slice_tail`. -/
private def sliceTailM (w : Core.Width) (rCode c1 c2 : Flat.Stmt) (l h : Flat.Operand) (dest : Dest)
    (base : Flat.Stmt × Nat × Ty) : M Flat.Stmt := do
  let (ac, ptr) ← indexAddr (.slot base.2.1) l (base.2.2.size w)
  let len ← freshSlot
  let pair ← freshSlot
  let _ ← freshSlot
  let c3 ← copy w (.slice false base.2.2) (.pair pair) dest
  return seqs
      [.tick 1, rCode, c1, c2, base.1, ac, .bin len .sub h l, .mov pair (.slot ptr),
        .mov (pair + 1) (.slot len), c3]

/-- Compact base-pointer and slice-tail bundle for `refBound_slice_tail`. This mixes data and
proof evidence. -/
private structure SliceTail {cs : CtState} (req : RefBoundIn cs) (rCode c1 c2 : Flat.Stmt)
    (l h : Flat.Operand) (a₃ : Alloc) (m0 m1 m2 : Side → Flat.State 64) where
  /-- allocator state after computing the base pointer -/
  a₄ : Alloc
  /-- base-pointer computation statement -/
  bc : Flat.Stmt
  /-- pre-existing public base slot -/
  bSlot : Nat
  /-- output base slot passed to `sliceTailM` -/
  bs : Nat
  /-- slice element type -/
  el : Ty
  /-- post-`bc` public slot set -/
  pub₄ : SlotSet
  /-- resulting Core slice value -/
  val : Val
  /-- `bSlot` lies below `a₃.nextSlot` -/
  bSlotLt : bSlot < a₃.nextSlot
  /-- `bSlot` agrees in `m2` -/
  bSlotEq : (m2 .left).frame.slots bSlot = (m2 .right).frame.slots bSlot
  /-- allocator advances monotonically from `a₃` to `a₄` -/
  aLe : a₃.nextSlot ≤ a₄.nextSlot
  /-- lowering the slice tail yields `(req.low.code, req.low.after)` -/
  lowered :
    sliceTailM cs.scope.width rCode c1 c2 l h req.low.dest (bc, bs, el) a₄ =
      .ok (req.low.code, req.low.after)
  /-- base-pointer computation `bc` is `SafeFlat` into `pub₄` -/
  safeBase : SafeFlat ((twoAtomPub req.low.dest l h).or (.ofSlot bSlot)) bc pub₄
  /-- `pub₄` preserves all previously public slots -/
  le : pub₄.Le ((twoAtomPub req.low.dest l h).or (.ofSlot bSlot))
  /-- resulting base slot `bs` is in `pub₄` -/
  bsPub : pub₄ bs
  /-- both Core runs yield `val` -/
  vals : ∀ s, req.out s = .value val (cs.st s).tick

/-- Once the slice base pointer is established public, the shared slice tail emits equal leakage
traces and identical values. -/
private theorem refBound_slice_tail {cs req rCode c1 c2 l h a₁ a₃ m0 m1 m2} (ct : CtInv cs)
    (hstep :
      StepSameLeak cs.pr.lctx rCode (fun s => { cs.fst s with cost := (cs.fst s).cost + 1 }) m0)
    (ta : TwoAtomOut cs.pr a₁ a₃ req.low.dest c1 c2 l h m0 m1 m2)
    (t : SliceTail req rCode c1 c2 l h a₃ m0 m1 m2) : ∃ v', RefBoundOut (cs := cs) req v' := by
  obtain ⟨rA, a₅, hac⟩ := mBind_ok (by simpa only [sliceTailM] using t.lowered)
  rcases rA with ⟨ac, ptr⟩
  have hfs1 := freshSlot_bind_ok hac.2
  dsimp only at hfs1
  have hfs2 := freshSlot_bind_ok hfs1
  dsimp only at hfs2
  have hfs3 := freshSlot_bind_ok hfs2
  dsimp only at hfs3
  obtain ⟨c3, a₉, hc3⟩ := mBind_ok hfs3
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hc3.2
  let pub₃ := (twoAtomPub req.low.dest l h).or (.ofSlot t.bSlot)
  have hb₃ : pub₃.Bounded a₃.nextSlot := fun k hk =>
    hk.elim (ta.bounded k) fun heq => by
      subst heq
      exact t.bSlotLt
  have hmono : ∀ {p q : SlotSet} {op}, p.Le q → Operand.readsIn q op → Operand.readsIn p op :=
    fun {p q op} hle hr =>
    match op, hr with
    | .imm _, _ => trivial
    | .slot _, h => hle _ h
  obtain ⟨hac_sf, _⟩ :=
    safe_indexAddr (pub := t.pub₄) (by simpa using t.bsPub)
      (hmono t.le (hmono (fun _ h => Or.inl h) ta.readsA)) hac.1
  have hc3_64 :
    copy .w64 (.slice false t.el) (.pair (a₅.nextSlot + 1)) req.low.dest
        { a₅ with nextSlot := a₅.nextSlot + 3 } =
      .ok (c3, a₉) := by
    rw [← (ct.inv .left).scopeWidth]
    simpa [Nat.add_assoc] using hc3.1
  have hle5 : a₃.nextSlot ≤ a₅.nextSlot := Nat.le_trans t.aLe (grows_indexAddr' hac.1).slots
  have hsf :
    SafeFlat pub₃
      (seqs
        [t.bc, ac, .bin a₅.nextSlot .sub h l, .mov (a₅.nextSlot + 1) (.slot ptr),
          .mov (a₅.nextSlot + 1 + 1) (.slot a₅.nextSlot), c3])
      (pub₃.clear (destWrites req.low.dest)) :=
    .seq t.safeBase
      (.seq (hac_sf.drop_add.weaken_post t.le)
        (.seq ((SafeFlatBr.bin_nvl rfl).drop_noBr hb₃ hle5)
          (.seq (SafeFlatBr.mov.drop_noBr hb₃ (by omega))
            (.seq (SafeFlatBr.mov.drop_noBr hb₃ (by omega))
              (safe_copy_nonMem
                (SlotSet.bounded_mono hb₃ (Nat.le_trans hle5 (Nat.le_add_right _ 3)))
                (by rintro _ _ ⟨⟩) (fun _ _ h' => by simp [twoAtomPub, h']) hc3_64)))))
  exact
    ⟨t.val,
      CtTail.runTick hcode.symm (fun s => (req.run s).reachesNormal (t.vals s) (ct.ctx s)) fun _ =>
        CtTail.seq_step hstep
          (CtTail.seq_step ta.step₁
            (CtTail.seq_step ta.step₂
              (CtTail.of_safeFlat hsf (ta.agree.or (FrameAgree.ofSlot ta.agree.1 t.bSlotEq))))),
      t.vals⟩

/-- Extracts `SlicePlaceOut` and base-slot bound for a resolved slice-pair place. -/
private theorem slice_sub_vals {cs a₁ rCode sx elem f path v₁ m0} (ct : CtInv cs)
    (hpf :
      PlaceFound (cs.pr.run .left) cs.scope cs.alloc a₁ ⟨rCode, .pair f, .slice sx elem⟩
        { cs.fst .left with cost := (cs.fst .left).cost + 1 } m0 path)
    (hget₁ : (cs.st .left).get path = some v₁) :
    ∃ array start len, SlicePlaceOut cs path f v₁ array start len ∧ f < cs.alloc.nextSlot := by
  obtain ⟨hsel, c, hrc⟩ := hpf.at_
  have cplace := hrc.2.1
  simp only [cellPlaceOf, Option.some.injEq] at cplace
  obtain ⟨array, start, hspo⟩ := slice_place_holds ct ⟨hsel, hrc.1, cplace.symm, hrc.2.2, hget₁⟩
  obtain ⟨len, spo⟩ := hspo
  exact
    ⟨array, start, len, spo,
      ((ct.inv .left).allocated.slots f
          (List.mem_flatMap.2
            ⟨c, List.mem_of_getElem? (cellAt_index hrc.1).2, by
              simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1⟩

/-- Paired place-resolution and bound-evaluation inputs for slice helpers. This is proof-only
evidence. -/
private structure SliceInputs (cs : CtState) (place : Core.Place) (lo hi : Atom) (path : Path)
    (lv hv : Nat) : Prop where
  /-- base place resolves to `path` on both sides -/
  resolve : ∀ s, place.resolve .w64 (cs.st s) = some path
  /-- lower bound evaluates to `lv` on both sides -/
  loVal : ∀ s, lo.evalScalar .w64 (cs.st s).cells .usize = some lv
  /-- upper bound evaluates to `hv` on both sides -/
  hiVal : ∀ s, hi.evalScalar .w64 (cs.st s).cells .usize = some hv

/-- Evaluates both sides of a slice-of-slice initializer using their shared slice value. -/
private theorem slice_sub_eval {cs req ex place lo hi path array start len lv hv} (ct : CtInv cs)
    (hb : (req : RefBoundIn cs).bound = .slice ex place lo hi)
    (hget : ∀ s, (cs.st s).get path = some (.slice array start len))
    (si : SliceInputs cs place lo hi path lv hv) :
    ∀ s, req.out s = ⟨.normal (.slice array (start + lv) (hv - lv)), (cs.st s).tick⟩ := by
  have ev₁ := (req.run .left).eval
  have ev₂ := (req.run .right).eval
  simp only [hb, Exp.eval, (ct.inv .left).runOk.coreWidth, si.resolve .left, si.loVal .left,
    si.hiVal .left, hget .left] at ev₁
  simp only [hb, Exp.eval, (ct.inv .right).runOk.coreWidth, si.resolve .right, si.loVal .right,
    si.hiVal .right, hget .right] at ev₂
  split at ev₁ <;> simp only [Option.some.injEq, reduceCtorEq] at ev₁
  rename_i hcond
  simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
  exact Side.both ev₁.symm ev₂.symm

/-- Evaluates both sides of an array-slice initializer into the same slice value. -/
private theorem slice_arr_eval {cs req ex place lo hi rCode elem n a o a₁ path lv hv m0}
    (ct : CtInv cs) (hb : (req : RefBoundIn cs).bound = .slice ex place lo hi)
    (hpf :
      ∀ s,
        PlaceFound (cs.pr.run s) cs.scope cs.alloc a₁ ⟨rCode, .mem a o, .arr elem n⟩
          { cs.fst s with cost := (cs.fst s).cost + 1 } ((m0 : Side → Flat.State 64) s) path)
    (si : SliceInputs cs place lo hi path lv hv) :
    ∀ s, req.out s = ⟨.normal (.slice path lv (hv - lv)), (cs.st s).tick⟩ := fun s => by
  obtain ⟨_, hh, h1⟩ := (hpf s).at_
  obtain ⟨_, gv, hl⟩ := arr_len_eq (ct.inv s) hh h1.1
  have ev := (req.run s).eval
  simp only [hb, Exp.eval, (ct.inv s).runOk.coreWidth, si.resolve s, si.loVal s, si.hiVal s, gv,
    hl] at ev
  split at ev <;> simp only [Option.some.injEq, reduceCtorEq] at ev
  exact ev.symm

/-- Extracts public labels, place type, and paired evaluation for a reference-bound slice. -/
private theorem slice_pub_checks {cs req ex place lo hi} {P : Prop} (ct : CtInv cs)
    (hb : (req : RefBoundIn cs).bound = .slice ex place lo hi)
    (k :
      ∀ (pl : PlaceLabel) (llo lhi : LabelTree) (pty : Ty) (path : Path) (lv hv : Nat),
        placeLabel cs.cells place = .ok pl →
          pl.index = false →
          atomLabel cs.cells lo = .ok llo →
          llo.isSecret = false →
          atomLabel cs.cells hi = .ok lhi →
          lhi.isSecret = false →
          Check.placeTy req.chk.ctx place = .ok pty →
          place.resolve .w64 (cs.st .left) = some path →
          (∀ s, lo.evalScalar .w64 (cs.st s).cells .usize = some lv) →
          (∀ s, hi.evalScalar .w64 (cs.st s).cells .usize = some hv) → P) :
    P := by
  obtain ⟨_, _, hrb'⟩ := req.rb
  rw [hb] at hrb'
  obtain ⟨pl, hpl', hpi⟩ := req.idxOk place (.inr (.inr ⟨ex, lo, hi, hb⟩))
  obtain ⟨_, _, hrb1⟩ := exBind_ok (by simpa only [refBound, Option.some.injEq] using hrb')
  obtain ⟨llo, hllo, hrb2⟩ := exBind_ok hrb1
  obtain ⟨lhi, hlhi, hrb3⟩ := exBind_ok hrb2
  split at hrb3
  · simp [LabelCheck.refuse] at hrb3
  rename_i hnb
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnb
  have htyped := (req.run .left).before.typed
  rw [hb] at htyped
  obtain ⟨_, _, ht1⟩ := exBind_ok (by simpa only [Check.typeOf] using htyped)
  obtain ⟨_, _, ht2⟩ := exBind_ok ht1
  obtain ⟨pty, hpty, _⟩ := exBind_ok ht2
  have ev₁ := (req.run .left).eval
  simp only [hb, Exp.eval, (ct.inv .left).runOk.coreWidth] at ev₁
  cases hp₁ : place.resolve .w64 (cs.st .left) <;> simp [hp₁] at ev₁
  cases hlo₁ : lo.evalScalar .w64 (cs.st .left).cells .usize <;> simp [hlo₁] at ev₁
  cases hhi₁ : hi.evalScalar .w64 (cs.st .left).cells .usize <;> simp [hhi₁] at ev₁
  exact
    k pl llo lhi pty _ _ _ hpl' hpi hllo hnb.1 hlhi hnb.2 hpty hp₁
      (Side.both hlo₁ (by rw [← Rel.atom_scalar (q := ⟨.w64, lo, llo⟩) ct.rel ⟨hllo, hnb.1⟩, hlo₁]))
      (Side.both hhi₁ (by rw [← Rel.atom_scalar (q := ⟨.w64, hi, lhi⟩) ct.rel ⟨hlhi, hnb.2⟩, hhi₁]))

/-- Reference-bound slice initializers emit equal leakage traces and identical slice values. -/
private theorem refBound_slice_sameLeak {cs : CtState} {req : RefBoundIn cs} {ex place lo hi}
    (ct : CtInv cs) (hb : req.bound = .slice ex place lo hi) : ∃ v, RefBoundOut req v :=
  slice_pub_checks ct hb
    fun pl llo lhi pty path lv hv hpl hpi hllo hlo0 hlhi hhi0 hpty hp₁ hloS hhiS => by
    have hlow := (req.run .left).before.lowered
    rw [req.scopeEq, req.beforeEq, hb] at hlow
    obtain ⟨r, a₁, hres⟩ := mBind_ok (by simpa only [lowerExp_slice, lowerSlice] using hlow)
    obtain ⟨r1, a₂, hl_ok⟩ := mBind_ok hres.2
    obtain ⟨r2, a₃, hh_ok⟩ := mBind_ok hl_ok.2
    have hag : Agrees cs.scope req.chk.ctx := by
      simpa only [← req.scopeEq] using (req.run .left).before.agrees
    obtain ⟨m0, pok⟩ :=
      resolvePlace_sameLeak (q := ⟨req.chk.ctx, place, r, a₁, r.ty, path⟩) place ct.tick
        ⟨⟨hag, hres.1, by rwa [resolvePlace_ty hag place hres.1 hpty],
            (Core.Place.resolve_addSteps _ (cs.st .left) 1 place).trans hp₁⟩,
          rfl, viewPlace_of_placeLabel' hpl, hpi⟩
    have hg_r := grows_resolvePlace' hres.1
    have g12 := (grows_atomOperand' hl_ok.1).trans (grows_atomOperand' hh_ok.1)
    obtain ⟨m1, m2, tao⟩ :=
      twoAtom_pub_reaches (ct.tick.ofFresh hg_r fun s => (pok.found s).fresh)
        (DestAgree.of_onlyFresh (fst := fun s => { cs.fst s with cost := (cs.fst s).cost + 1 })
          req.destAgree hg_r fun s => (pok.found s).fresh)
        ⟨hl_ok.1, hh_ok.1⟩ ⟨hllo, hlhi, hlo0, hhi0, hloS .left, hhiS .left⟩
    have hresS : ∀ s, place.resolve .w64 (cs.st s) = some path :=
      Side.both hp₁ ((Core.Place.resolve_addSteps _ (cs.st .right) 1 place).symm.trans pok.resolve₂)
    have hrest := hh_ok.2
    rcases r with ⟨rCode, rLoc, rTy⟩
    cases rTy <;> cases rLoc <;> simp only at hrest
    all_goals try exact (mRefuse_bind_ok hrest).elim
    · rename_i elem n a o
      have ha_lt := ((pok.found .left).below a (by simp [locSlots])).1
      let pub₃ := (twoAtomPub req.low.dest r1.2 r2.2).or (.ofSlot a)
      exact
        refBound_slice_tail ct (pok.step ct.tick) tao
          ⟨_, _, a, a₃.nextSlot, elem, pub₃.add a₃.nextSlot, .slice path lv (hv - lv),
            Nat.lt_of_lt_of_le ha_lt g12.slots, by
            rw [(tao.fresh .left).slots _ ha_lt, (tao.fresh .right).slots _ ha_lt]
            exact pok.memEq _ o rfl, Nat.le_succ _, mPure_bind_ok (freshSlot_bind_ok hrest),
            SafeFlatBr.bin_pub (pub := pub₃) (by simp [pub₃]) (by simp), SlotSet.le_add _, by simp,
            slice_arr_eval ct hb pok.found ⟨hresS, hloS, hhiS⟩⟩
    · rename_i sx elem f
      cases hg₁' : (cs.st .left).get path with
      | none =>
        have ev₁ := (req.run .left).eval
        simp [hb, Exp.eval, (ct.inv .left).runOk.coreWidth, hp₁, hloS .left, hhiS .left,
          hg₁'] at ev₁
      | some v₁ =>
        obtain ⟨_, _, hss⟩ := slice_sub_vals ct (pok.found .left) hg₁'
        obtain ⟨_, spo, hf_lt⟩ := hss
        exact
          refBound_slice_tail ct (pok.step ct.tick) tao
            ⟨a₃, .skip, f, f, elem, (twoAtomPub req.low.dest r1.2 r2.2).or (.ofSlot f), _,
              Nat.lt_of_lt_of_le hf_lt (hg_r.trans g12).slots, by
              rw [(tao.fresh .left).slots f (Nat.lt_of_lt_of_le hf_lt hg_r.slots),
                (tao.fresh .right).slots f (Nat.lt_of_lt_of_le hf_lt hg_r.slots)]
              dsimp only [CtState.tick, CtState.withFresh]
              rw [(pok.found .left).fresh.slots _ hf_lt, (pok.found .right).fresh.slots _ hf_lt]
              exact spo.slotEq, Nat.le_refl _, mPure_bind_ok hrest, .skip, fun _ h => h, by
              simp [twoAtomPub],
              slice_sub_eval ct hb (Side.both (by rwa [spo.val₁] at hg₁') spo.get₂)
                ⟨hresS, hloS, hhiS⟩⟩

/-- Reference-bound variable reads emit equal leakage traces and identical values. -/
private theorem refBound_read_sameLeak {cs : CtState} {req : RefBoundIn cs} {idx} (ct : CtInv cs)
    (hb : req.bound = .read (.var idx)) : ∃ v, RefBoundOut req v := by
  obtain ⟨_, _, hrb'⟩ := req.rb
  simp only [hb, refBound] at hrb'
  cases hc' : cs.cells[idx]? with
  | none => simp [hc'] at hrb'
  | some c =>
    simp only [hc'] at hrb'
    split at hrb' <;> simp at hrb'
    rename_i href
    have hlt := (List.getElem?_eq_some_iff.1 hc').1
    have hlt₁ : idx < (cs.st .left).cells.length := by rwa [ct.rel.holds₁.length]
    have hlt₂ : idx < (cs.st .right).cells.length := by rwa [ct.rel.holds₂.length]
    have ev₁ := (req.run .left).eval
    have ev₂ := (req.run .right).eval
    simp only [hb, Exp.eval, Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
      ct.refAgree idx c hc' href] at ev₁ ev₂
    cases hv : (cs.st .right).cells[idx]? <;> simp [hv] at ev₁ ev₂
    rename_i v
    have hval : ∀ s, req.out s = .value v (cs.st s).tick := Side.both ev₁.symm ev₂.symm
    exact
      ⟨v,
        read_core_sameLeak (pl := ⟨c.label, false, some (idx, [])⟩) (path :=
          ⟨(cs.st .left).cells.length - 1 - idx, []⟩) (v := fun _ => v) ct
          (fun s => by simpa only [hb, hval s, Outcome.value] using req.run s)
          ⟨req.scopeEq, req.beforeEq, by simp [viewPlace, viewLabel, hc'], rfl, by
            simp [Core.Place.resolve, hlt₁], req.destAgree⟩,
        hval⟩

/-- Reference-bound borrows emit equal leakage traces and identical pointer values. -/
private theorem refBound_borrow_sameLeak {cs : CtState} {req : RefBoundIn cs} {ex place}
    (ct : CtInv cs) (hb : req.bound = .borrow ex place) : ∃ v, RefBoundOut req v := by
  obtain ⟨pl, hpl', hpi⟩ := req.idxOk place (by cases ex <;> simp [hb])
  have hlow := (req.run .left).before.lowered
  rw [req.scopeEq, req.beforeEq, hb] at hlow
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_borrow, lowerBorrow] using hlow)
  have htail := hres.2
  cases hloc : r.loc <;> try exact (M.refuse_ok.1 (by simpa only [hloc] using htail)).elim
  rename_i a o
  obtain ⟨c, a₂, htd⟩ := mBind_ok (by simpa only [hloc] using htail)
  obtain ⟨hcode, _⟩ := M.pure_ok.1 htd.2
  have htyped := (req.run .left).before.typed
  rw [hb] at htyped
  obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using htyped)
  have ev₁ := (req.run .left).eval
  have ev₂ := (req.run .right).eval
  simp only [hb, Exp.eval, (ct.inv .left).runOk.coreWidth,
    (ct.inv .right).runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : place.resolve .w64 (cs.st .left) <;> simp [hp₁] at ev₁
  rename_i path
  have hag_s : Agrees cs.scope req.chk.ctx := by
    simpa [← req.scopeEq] using (req.run .left).before.agrees
  obtain ⟨m, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨req.chk.ctx, place, r, mid, pty, path⟩) place ct.tick
      ⟨⟨hag_s, hres.1, hpty, (Core.Place.resolve_addSteps _ (cs.st .left) 1 place).trans hp₁⟩, rfl,
        viewPlace_of_placeLabel' hpl', hpi⟩
  simp only [(Core.Place.resolve_addSteps _ (cs.st .right) 1 place).symm.trans pok.resolve₂,
    Option.map_some, Option.some.injEq] at ev₂
  have hval : ∀ s, req.out s = .value (.ref path) (cs.st s).tick := Side.both ev₁.symm ev₂.symm
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct req.destAgree (grows_resolvePlace' hres.1) pok
  let pub := (SlotSet.ofDest req.low.dest).or (.ofLoc r.loc)
  have hsf :=
    safe_toDest (pub := pub) (dest := req.low.dest)
      ⟨hb_pub, fun _ _ h => by simp [pub, h], fun _ => SafeFlatBr.bin_nvl rfl⟩
      (by
        rw [← (ct.inv .left).scopeWidth]
        exact htd.1)
  exact
    ⟨.ref path,
      CtTail.runTick hcode.symm (fun s => (req.run s).reachesNormal (hval s) (ct.ctx s)) fun _ =>
        CtTail.seq_step (pok.step ct.tick) (CtTail.of_safeFlat hsf hag),
      hval⟩

/-- Any reference-bound initializer produces equal leakage traces and identical values. -/
private theorem refBound_sameLeak {cs : CtState} {req : RefBoundIn cs} (ct : CtInv cs) :
    ∃ v, RefBoundOut req v := by
  cases hbound : req.bound with
  | atom a =>
    obtain ⟨_, _, hrb'⟩ := req.rb
    rw [hbound] at hrb'
    cases a with
    | unit
    | lit _ _ => simp [refBound] at hrb'
    | var idx =>
      simp only [refBound] at hrb'
      cases hc : cs.cells[idx]? with
      | none => simp [hc] at hrb'
      | some c =>
        simp only [hc] at hrb'
        split at hrb' <;> simp at hrb'
        rename_i href
        have ev₁ := (req.run .left).eval
        have ev₂ := (req.run .right).eval
        simp only [hbound, Exp.eval, Atom.eval, ct.refAgree idx c hc href] at ev₁ ev₂
        cases hv : (cs.st .right).cells[idx]? <;> simp [hv] at ev₁ ev₂
        have hlow := (req.run .left).before.lowered
        rw [req.scopeEq, req.beforeEq, hbound] at hlow
        exact
          ⟨_,
            sameLeak_of_safeFlat ct req.destAgree (fun s => (req.run s).execOk (ct.ctx s))
              (safe_atom_code ct hlow req.destAgree),
            Side.both ev₁.symm ev₂.symm⟩
  | read p =>
    cases p with
    | var idx => exact refBound_read_sameLeak ct hbound
    | field _ _
    | index _ _
    | deref _ =>
      obtain ⟨_, _, hrb'⟩ := req.rb
      rw [hbound] at hrb'
      simp [refBound] at hrb'
  | borrow ex p => exact refBound_borrow_sameLeak ct hbound
  | slice ex p lo hi => exact refBound_slice_sameLeak ct hbound
  | _ =>
    obtain ⟨_, _, hrb'⟩ := req.rb
    rw [hbound] at hrb'
    simp [refBound] at hrb'

/-! ## Structured control flow: `seq`, `ite`, `assign`, `letIn` -/

/-- Normal termination of `e₁` in `.seq e₁ e₂` implies `Check.typeOf ctx e₂ = .ok ty`. -/
private theorem seq_snd_typed {pe e₁ e₂ ty₁ v₁ st₁' fst₁' f₁ c₁} {g : ExpCtx pe (.seq e₁ e₂)}
    (hg : g.Ok) (typed₁ : Check.typeOf g.chk.ctx e₁ = .ok ty₁)
    (heq :
      Flat.exec (pe.run .left).flat f₁ c₁ { g.fst .left with cost := (g.fst .left).cost + 1 } =
        .normal fst₁')
    (fin₁ :
      Finish (pe.run .left) g.low.scope g.low.before ty₁ .none
        { g.fst .left with cost := (g.fst .left).cost + 1 } ⟨.normal v₁, st₁'⟩
        (Flat.exec (pe.run .left).flat f₁ c₁ { g.fst .left with cost := (g.fst .left).cost + 1 })) :
    Check.typeOf g.chk.ctx e₂ = .ok g.chk.ty := by
  obtain ⟨ty₁', typed₁', hseq_ty⟩ :=
    exBind_ok (by simpa only [Check.typeOf] using (hg.run .left).before.typed)
  rw [typed₁, Except.ok.injEq] at typed₁'
  subst typed₁'
  rw [heq] at fin₁
  obtain ⟨t₁, ht₁, _⟩ := fin₁.2.1
  rw [ht₁] at hseq_ty
  dsimp only at hseq_ty
  split at hseq_ty
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hseq_ty
  exact hseq_ty

/-- Unpacks paired Core evaluation of the first subexpression in `.seq e₁ e₂`. -/
private theorem seq_eval_fst {pe e₁ e₂} {g : ExpCtx pe (.seq e₁ e₂)} (hg : g.Ok) :
    ∃ out' : Side → Core.Outcome,
      ∀ s,
        e₁.eval (pe.run s).core (g.st s).tick = some (out' s) ∧
          (match some (out' s) with
            | some ⟨.normal _, st⟩ => e₂.eval (pe.run s).core st
            | some ⟨sig, st⟩ => some ⟨sig, st⟩
            | none => none) =
            some (g.out s) :=
  Side.choose (P := fun s o =>
    e₁.eval (pe.run s).core (g.st s).tick = some o ∧
      (match some o with
        | some ⟨.normal _, st⟩ => e₂.eval (pe.run s).core st
        | some ⟨sig, st⟩ => some ⟨sig, st⟩
        | none => none) =
        some (g.out s))
    fun s => by
    have ev := (hg.run s).eval
    simp only [Exp.eval] at ev
    cases h : e₁.eval (pe.run s).core (g.st s).tick <;> simp [h] at ev
    exact ⟨_, rfl, ev⟩

/-- Visits of `e₁` embed into visits of `.seq e₁ e₂`. -/
private theorem seq_visits_left {c e₁ e₂ st x} (mv : x ∈ Borrow.NoAlias.visits c e₁ st.tick) :
    x ∈ Borrow.NoAlias.visits c (.seq e₁ e₂) st := by
  rw [Borrow.NoAlias.visits.eq_def]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ mv)

/-- Visits of `e₂` after normal termination of `e₁` embed into visits of `.seq e₁ e₂`. -/
private theorem seq_visits_right {c e₁ e₂ st v st' x}
    (hev : e₁.eval c st.tick = some ⟨.normal v, st'⟩) (mv : x ∈ Borrow.NoAlias.visits c e₂ st') :
    x ∈ Borrow.NoAlias.visits c (.seq e₁ e₂) st := by
  rw [Borrow.NoAlias.visits.eq_def]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [hev, mv]))

/-- Sequencing `.seq e₁ e₂` preserves `RefAgree` and `SameLeak`. -/
private theorem seq_sameLeak {pe : PairEnv} {e₁ e₂ : Exp} (ih₁ : SameLeakHyp pe e₁)
    (ih₂ : SameLeakHyp pe e₂) : SameLeakHyp pe (.seq e₁ e₂) := fun g hg => by
  obtain ⟨c₁, m₁, h1⟩ := mBind_ok (by simpa only [lowerExp_seq] using (hg.run .left).before.lowered)
  obtain ⟨c₂, a₂, h2⟩ := mBind_ok h1.2
  obtain ⟨hcode, ha₂⟩ := M.pure_ok.1 h2.2
  have h2' : lowerExp g.low.scope e₂ g.low.dest m₁ = .ok (c₂, g.low.after) := by
    simpa only [← ha₂] using h2.1
  have g₁ := grows_lowerExp' h1.1
  have g₂ := grows_lowerExp' h2'
  obtain ⟨ty₁, typed₁, _⟩ :=
    exBind_ok (by simpa only [Check.typeOf] using (hg.run .left).before.typed)
  obtain ⟨_, hb⟩ := (hg.run .left).before.borrowed
  obtain ⟨_, borrow₁, borrow₂⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨o₁', ho₁, hrest⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  obtain ⟨o₂', ho₂, _⟩ :=
    bind_eq_ok (by simpa only [ctCheck_exit_false' ho₁, Bool.or_false] using hrest)
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  obtain ⟨out', hev⟩ := seq_eval_fst hg
  have sw₁ : SitesWithin e₁ (.seq e₁ e₂) := by sites_within
  have sw₂ : SitesWithin e₂ (.seq e₁ e₂) := by sites_within
  have hsub :=
    subExp_seq_sameLeak (low := ⟨g.low.scope, .none, g.low.before, m₁, c₁⟩) (chk :=
      ⟨g.chk.ctx, ty₁, g.chk.loans, g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx e₂⟩) (rest := c₂)
      (fst := fun s => { g.fst s with cost := (g.fst s).cost + 1 }) (charge := fun _ => 0) hg ih₁
      ⟨hg.ct.tick, fun s =>
        (hg.run s).sub
          ⟨h1.1, Nat.le_trans g₂.size (hg.run s).before.fits,
            Nat.le_trans g₂.work (hg.run s).before.workFits, typed₁, ⟨_, borrow₁⟩,
            (hg.run s).before.agrees, sw₁, (hg.run s).before.inv.tick, fun _ _ => destOk_none,
            (hev s).1, fun _ => seq_visits_left⟩,
        fun s sg m => sw₁.1 (s, sg) m, ho₁, hlowOk.1, DestAgree.nonMem (by simp) (by simp),
        fun _ _ => nofun, stopStates_of_match fun s => (hev s).2⟩
      fun n => by
      have ct₂ :=
        hg.ct.update (cs' := ⟨pe.toPairRuns, g.cells, g.low.scope, m₁, n.st', n.fst'⟩) rfl
          (fun s => (n.fn s).inv.realloc ((hg.ct.inv s).allocated.grow g₁)) ⟨n.rel, n.refAgree⟩
      have hKeeps :
        ∀ s, Keeps (pe.run s) g.low.scope g.low.before none .none (g.fst s) (n.fst' s) := fun s =>
        Keeps.then (env := ⟨pe.run s, g.low.scope, g.low.before⟩) Keeps.tick (n.fn s).keeps.weaken
      exact
        ih₂
          ⟨g.retTree, g.cells, o₂', ⟨g.low.scope, g.low.dest, m₁, g.low.after, c₂⟩, g.chk, n.st',
            n.fst', g.out⟩
          ⟨ct₂, hg.rctx.sub fun s sg m => sw₂.1 (s, sg) m, fun s =>
            (hg.run s).sub
              ⟨h2', (hg.run s).before.fits, (hg.run s).before.workFits,
                seq_snd_typed hg typed₁ (n.fn .left).eq (finish_uncharge_exec (n.finC .left)),
                ⟨_, borrow₂⟩, (hg.run s).before.agrees, sw₂, ct₂.inv s, fun t ht =>
                (((hg.run s).before.dest t ht).keep (hKeeps s) g₁).1, by
                simpa [n.eq s] using (hev s).2, fun _ =>
                seq_visits_right ((hev s).1.trans (congrArg some (n.eq s)))⟩,
            ho₂, hlowOk.2, destAgree_of_keeps hg.hd hg.hnc ⟨g₁, hKeeps⟩ (by simp [destWrites]),
            hg.hnc⟩
  exact
    ⟨hsub.1, by
      rw [← hcode]
      exact SameLeak.tick_seq hsub.2⟩

/-- Evaluates a public `.ite` condition atom to the same boolean scalar on both sides. -/
private theorem ite_eval_cond {pe cond tExp eExp lc} {g : ExpCtx pe (.ite cond tExp eExp)}
    (hg : g.Ok) (hlc : atomLabel g.cells cond = .ok lc) (hlc0 : lc.isSecret = false) :
    ∃ b, (b = 0 ∨ b = 1) ∧ ∀ s, cond.evalScalar .w64 (g.st s).cells .bool = some b := by
  have ev₁ := (hg.run .left).eval
  simp only [Exp.eval, hg.width .left] at ev₁
  cases hc₁ : cond.evalScalar .w64 (g.st .left).cells .bool <;> simp [hc₁] at ev₁
  rename_i b
  have hb01 : b = 0 ∨ b = 1 := by
    have :=
      Inv.atom_lt (c :=
        ⟨pe.run .left, g.low.scope, g.low.before, (g.st .left).tick,
          { g.fst .left with cost := (g.fst .left).cost + 1 }⟩)
        (q := ⟨cond, .bool, b⟩) (hg.ct.inv .left).tick (Atom.evalScalar_eval hc₁)
    simp [Scalar.size] at this
    omega
  exact
    ⟨b, hb01,
      Side.both hc₁ (by rw [← Rel.atom_scalar (q := ⟨.w64, cond, lc⟩) hg.ct.rel ⟨hlc, hlc0⟩, hc₁])⟩

/-- Visits of the selected branch embed into visits of `.ite cond tExp eExp`. -/
private theorem ite_visits_branch {c cond tExp eExp st b x} (hw : c.width = .w64)
    (hc : cond.evalScalar .w64 st.cells .bool = some b) (hb01 : b = 0 ∨ b = 1)
    (mv : x ∈ Borrow.NoAlias.visits c (if b ≠ 0 then tExp else eExp) st.tick) :
    x ∈ Borrow.NoAlias.visits c (.ite cond tExp eExp) st := by
  rw [Borrow.NoAlias.visits.eq_def]
  rcases hb01 with rfl | rfl <;> exact List.mem_cons_of_mem _ (by simpa [hw, hc] using mv)

/-- Conditionals `.ite cond tExp eExp` preserve `RefAgree` and `SameLeak`. -/
private theorem ite_sameLeak {pe : PairEnv} {cond : Atom} {tExp eExp : Exp}
    (ihT : SameLeakHyp pe tExp) (ihE : SameLeakHyp pe eExp) :
    SameLeakHyp pe (.ite cond tExp eExp) := fun g hg => by
  obtain ⟨rC, m₁, hC⟩ := mBind_ok (by simpa only [lowerExp_ite] using (hg.run .left).before.lowered)
  obtain ⟨tc, m₂, hT⟩ := mBind_ok hC.2
  obtain ⟨ec, _, hE⟩ := mBind_ok hT.2
  obtain ⟨hcode, haE⟩ := M.pure_ok.1 hE.2
  have hE' : lowerExp g.low.scope eExp g.low.dest m₂ = .ok (ec, g.low.after) := by
    simpa only [← haE] using hE.1
  obtain ⟨_, _, ht1⟩ := exBind_ok (by simpa only [Check.typeOf] using (hg.run .left).before.typed)
  obtain ⟨tyT, typedT, ht2⟩ := exBind_ok ht1
  obtain ⟨tyE, typedE, joined⟩ := exBind_ok ht2
  obtain ⟨_, hb⟩ := (hg.run .left).before.borrowed
  obtain ⟨_, _, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨rT, bT, hb2⟩ := exBind_ok hb1
  obtain ⟨rE, bE, _⟩ := exBind_ok hb2
  obtain ⟨lc, hlc, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  obtain ⟨oT, hoT, hchk2⟩ := exBind_ok hchk
  obtain ⟨oE, hoE, _⟩ := exBind_ok hchk2
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have hlc0 : lc.isSecret = false := Bool.eq_false_iff.2 hns
  obtain ⟨b, hb01, hcS⟩ := ite_eval_cond hg hlc hlc0
  obtain ⟨fst', aout⟩ :=
    atomOperand_pub_eq (req := ⟨cond, rC.1, rC.2, m₁, lc, .bool, b⟩) hg.ct.tick
      ⟨hC.1, hlc, hlc0, Atom.evalScalar_eval (hcS .left)⟩
  have hbr :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx (.ite rC.2 tc ec) fst' := by
    rcases hb01 with rfl | rfl
    · obtain ⟨href, slE⟩ :=
        runBranch hg ihE
          ⟨(grows_atomOperand' hC.1).trans (grows_lowerExp' hT.1), Alloc.Grows.refl _, aout.fresh,
            hoE, hlowOk.2, hE', typedE, (join_some joined).2, ⟨rE, bE⟩, by sites_within, fun s => by
            simpa only [Exp.eval, hg.width s, hcS s, ↓reduceIte] using (hg.run s).eval,
            fun s _ mv => ite_visits_branch (hg.width s) (hcS s) (.inl rfl) (by simpa using mv)⟩
      exact ⟨href, SameLeak.ite_false (fun s => by simp [aout.word s, Scalar.word]) slE⟩
    · obtain ⟨href, slT⟩ :=
        runBranch hg ihT
          ⟨grows_atomOperand' hC.1, grows_lowerExp' hE', aout.fresh, hoT, hlowOk.1, hT.1, typedT,
            (join_some joined).1, ⟨rT, bT⟩, by sites_within, fun s => by
            simpa only [Exp.eval, hg.width s, hcS s, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using
              (hg.run s).eval,
            fun s _ mv => ite_visits_branch (hg.width s) (hcS s) (.inr rfl) (by simpa using mv)⟩
      exact ⟨href, SameLeak.ite_true (fun s => by simp [aout.word s, Scalar.word]) slT⟩
  exact
    ⟨hbr.1, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal aout.step hbr.2)⟩

/-- Unpacked lowering, typing, and constant-time data for `.assign p rhs`. This mixes data and
proof evidence. -/
private structure AssignCtx {pe p rhs} (g : ExpCtx pe (.assign p rhs)) where
  /-- target place type -/
  t : Ty
  /-- public place label for `p` -/
  pl : PlaceLabel
  /-- allocator after initial place check -/
  a₁ : Alloc
  /-- allocator after temporary allocation -/
  a₂ : Alloc
  /-- allocator after lowering `rhs` -/
  a₃ : Alloc
  /-- allocator after resolving `p` -/
  a₄ : Alloc
  /-- temporary setup statement -/
  tc : Flat.Stmt
  /-- lowered `rhs` statement -/
  c : Flat.Stmt
  /-- lowered copy statement -/
  cc : Flat.Stmt
  /-- temporary destination -/
  td : Dest
  /-- temporary source -/
  ts : Src
  /-- resolved target place -/
  r : Resolved
  /-- home assigned to the temporary -/
  home : Home
  /-- allocator grows across initial place check -/
  grows₁ : Alloc.Grows g.low.before a₁
  /-- allocator grows from entry to temporary allocation -/
  grows₂ : Alloc.Grows g.low.before a₂
  /-- `p` has type `t` -/
  placeTy : Check.placeTy g.chk.ctx p = .ok t
  /-- `placeLabel` assigns `pl` to `p` -/
  placeLbl : placeLabel g.cells p = .ok pl
  /-- `pl` has public indices -/
  placeIdx : pl.index = false
  /-- temporary source matches destination -/
  srcIs : TempSrc g.low.scope.width t td ts
  /-- lowering `rhs` succeeds -/
  rhsLow : lowerExp g.low.scope rhs td a₂ = .ok (c, a₃)
  /-- resolving `p` succeeds -/
  resLow : resolvePlace g.low.scope p a₃ = .ok (r, a₄)
  /-- copying temporary to `p` succeeds -/
  copyLow : copy g.low.scope.width r.ty ts r.loc.dest a₄ = .ok (cc, g.low.after)
  /-- full lowered code equals the 5-stage assignment sequence -/
  codeEq : seqs [.tick 1, tc, c, r.code, cc] = g.low.code
  /-- Core outcome of `rhs` on each side -/
  outR : Side → Core.Outcome
  /-- continuing `.assign p rhs` from `outR s` yields `g.out s` on each side -/
  ev :
    ∀ s,
      (match some (outR s) with
        | some ⟨.normal v, st⟩ =>
          match p.resolve .w64 st with
          | some path => (st.set path v).map (Outcome.value .unit)
          | none => none
        | some ⟨sig, st⟩ => some ⟨sig, st⟩
        | none => none) =
        some (g.out s)

/-- `SafeFlat` copy witness for `assign_rhs_norm`. -/
private theorem assign_copy_safe {pe p rhs path stR fstH fstR fstP} {g : ExpCtx pe (.assign p rhs)}
    (hg : g.Ok) (ac : AssignCtx g)
    (hlh : LetHome (pe.run .left) g.low.scope ac.a₁ ac.a₂ ⟨ac.t, ac.home, true⟩ ac.td fstH)
    (hpok :
      PlaceOk ⟨pe.toPairRuns, g.cells, g.low.scope, ac.a₃, stR, fstR⟩
        ⟨g.chk.ctx, p, ac.r, ac.a₄, ac.t, path⟩ fstP) :
    SafeFlat ((SlotSet.ofDest ac.td).or (.ofLoc ac.r.loc)) ac.cc
      (((SlotSet.ofDest ac.td).or (.ofLoc ac.r.loc)).clear (destWrites ac.r.loc.dest)) := by
  have hts_mem : ∀ a o, ac.ts = .mem a o → ac.td = .mem a o := fun a o hs => by
    rcases ac.srcIs with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
      rw [h2] at hs <;>
      cases hs
    exact h1
  exact
    safe_copy (pub := (SlotSet.ofDest ac.td).or (.ofLoc ac.r.loc))
      ⟨fun k hk =>
        hk.elim
          (fun hk' => by
            cases hd : ac.td <;> simp [hd] at hk'
            subst hk'
            exact
              Nat.lt_of_lt_of_le (hlh.dest.below k (by simp [hd, destSlots])).1
                ((grows_lowerExp' ac.rhsLow).trans (grows_resolvePlace' ac.resLow)).slots)
          fun hk' => by
          cases hloc : ac.r.loc <;> simp [hloc] at hk'
          subst hk'
          exact ((hpok.found .left).below _ (by simp [hloc, locSlots])).1,
        fun a o hs => by simp [hts_mem a o hs], fun _ _ hdp => by
        cases hloc : ac.r.loc <;> simp [hloc, Loc.dest] at hdp
        rcases hdp with ⟨rfl, rfl⟩
        simp, fun a o g' hs hdp => by
        have ha_ge := hlh.slotsAbove a (by simp [hts_mem a o hs, destSlots])
        cases hloc : ac.r.loc <;> simp [hloc, Loc.dest] at hdp
        cases hdp
        obtain ⟨_, c', hrest⟩ := by simpa only [hloc] using (hpok.found .left).at_
        have cplace := hrest.2.1
        simp only [cellPlaceOf, Option.some.injEq] at cplace
        have hslot :=
          ((hg.ct.inv .left).allocated.slots g'
              (List.mem_flatMap.2
                ⟨c', List.mem_of_getElem? (cellAt_index hrest.1).2, by
                  simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
        dsimp only [ExpCtx.ctState] at hslot
        have := ac.grows₁.slots
        omega⟩
      (by
        have hcc := ac.copyLow
        rwa [(hg.ct.inv .left).scopeWidth] at hcc)

/-- Combines destination agreement and resolved place agreement into `FrameAgree` for copying. -/
private theorem assign_frameAgree {cs q dest fstP} (hd : DestAgree q.mid dest fstP)
    (hda : (fstP .left).frame.dataAddr = (fstP .right).frame.dataAddr) (pok : PlaceOk cs q fstP) :
    FrameAgree ((SlotSet.ofDest dest).or (.ofLoc q.res.loc)) fstP :=
  (hd.frameAgree hda).or
    ⟨hda, fun _ hk => by
      cases hloc : q.res.loc <;> simp [hloc] at hk
      subst hk
      exact pok.memEq _ _ hloc⟩

/-- Resolving the target place and copying the temporary in `.assign p rhs` after `rhs` terminates
normally preserves `RefAgree` and `SameLeak`. -/
private theorem assign_rhs_norm {pe p rhs fstH tyR oR liveR} {g : ExpCtx pe (.assign p rhs)}
    (hg : g.Ok) (ac : AssignCtx g)
    (hp :
      HomePrep pe.toPairRuns g.low.scope ac.a₁ ac.a₂ ⟨ac.t, ac.home, true⟩ ac.tc ac.td
        (fun s => { g.fst s with cost := (g.fst s).cost + 1 }) fstH)
    (n :
      SubExpNormal pe g.cells oR ⟨g.low.scope, ac.td, ac.a₂, ac.a₃, ac.c⟩
        ⟨g.chk.ctx, tyR, g.chk.loans, liveR⟩ fstH (fun s => (pe.run s).work) ac.outR) :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx (seqs [ac.r.code, ac.cc]) n.fst' := by
  have hevN :
    ∀ s,
      (match p.resolve .w64 (n.st' s) with
        | some path => ((n.st' s).set path (n.v s)).map (Outcome.value .unit)
        | none => none) =
        some (g.out s) :=
    fun s => by simpa [n.eq s] using ac.ev s
  have ev₁ := hevN .left
  cases hp₁ : p.resolve .w64 (n.st' .left) <;> simp [hp₁] at ev₁
  rename_i path
  have g₃ := grows_lowerExp' ac.rhsLow
  have ctR :=
    hg.ct.update (cs' := ⟨pe.toPairRuns, g.cells, g.low.scope, ac.a₃, n.st', n.fst'⟩) rfl
      (fun s => (n.fn s).inv.realloc ((hg.ct.inv s).allocated.grow (ac.grows₂.trans g₃)))
      ⟨n.rel, n.refAgree⟩
  obtain ⟨fstP, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨g.chk.ctx, p, ac.r, ac.a₄, ac.t, path⟩) p ctR
      ⟨⟨(hg.run .left).before.agrees, ac.resLow, ac.placeTy, hp₁⟩, rfl,
        viewPlace_of_placeLabel' ac.placeLbl, ac.placeIdx⟩
  have hres : ∀ s, p.resolve .w64 (n.st' s) = some path := Side.both hp₁ pok.resolve₂
  obtain ⟨stEnd, hset⟩ :=
    Side.choose fun s => by
      have ev := hevN s
      simp only [hres s, Option.map_eq_some_iff] at ev
      exact ev
  have hdP :=
    (destAgree_of_keeps hp.hdA hp.hnc ⟨g₃, fun s => (n.fn s).keeps⟩ fun _ _ heq => by
          simp [heq, destWrites]).of_onlyFresh
      (grows_resolvePlace' ac.resLow) fun s => (pok.found s).fresh
  have hdaP :=
    (pok.found .left).fresh.dataAddr.trans
      (ctR.dataAddrEq.trans (pok.found .right).fresh.dataAddr.symm)
  have hagP := assign_frameAgree hdP hdaP pok
  obtain ⟨_, hrt⟩ :=
    Side.choose fun s => by
      obtain ⟨ef, ref⟩ := (hg.run s).reachesNormal (hset s).2.symm (hg.ct.ctx s)
      dsimp only [ExpCtx.spec] at ref
      rw [← ac.codeEq] at ref
      exact
        ⟨ef,
          Reaches.seq_tail
            (Reaches.seq_tail (Reaches.seq_tail ref (Reaches.tick _ 1)) (hp.step.reach s))
            (n.step.reach s)⟩
  have hholds : ∀ s, LabelSound.Holds g.cells (n.st' s) := Side.both n.rel.holds₁ n.rel.holds₂
  exact
    ⟨by
      rw [← (hset .left).2, ← (hset .right).2]
      exact
        n.refAgree.of_keepsRefs fun s =>
          set_keeps_refs (hholds s)
            ⟨_, (hholds s).resolve (q := ⟨.w64, p, _, path⟩) ⟨ac.placeLbl, hres s⟩⟩ (hset s).1,
      (CtTail.seq_step (pok.step ctR)
          (CtTail.of_safeFlat (assign_copy_safe hg ac (hp.lh .left) pok) hagP))
        hrt⟩

/-- Unpacks paired Core evaluation of the right-hand side in `.assign p rhs`. -/
private theorem assign_eval_rhs {pe p rhs} {g : ExpCtx pe (.assign p rhs)} (hg : g.Ok) :
    ∃ outR : Side → Core.Outcome,
      ∀ s,
        rhs.eval (pe.run s).core (g.st s).tick = some (outR s) ∧
          (match some (outR s) with
            | some ⟨.normal v, st⟩ =>
              match p.resolve .w64 st with
              | some path => (st.set path v).map (Outcome.value .unit)
              | none => none
            | some ⟨sig, st⟩ => some ⟨sig, st⟩
            | none => none) =
            some (g.out s) :=
  Side.choose (P := fun s o =>
    rhs.eval (pe.run s).core (g.st s).tick = some o ∧
      (match some o with
        | some ⟨.normal v, st⟩ =>
          match p.resolve .w64 st with
          | some path => (st.set path v).map (Outcome.value .unit)
          | none => none
        | some ⟨sig, st⟩ => some ⟨sig, st⟩
        | none => none) =
        some (g.out s))
    fun s => by
    have ev := (hg.run s).eval
    simp only [Exp.eval, hg.width s] at ev
    cases h : rhs.eval (pe.run s).core (g.st s).tick <;> simp [h] at ev
    exact ⟨_, rfl, ev⟩

/-- Assignments `.assign p rhs` preserve `RefAgree` and `SameLeak`. -/
private theorem assign_sameLeak {pe : PairEnv} {p : Core.Place} {rhs : Exp}
    (ihR : SameLeakHyp pe rhs) : SameLeakHyp pe (.assign p rhs) := fun g hg => by
  obtain ⟨r₀, a₁, r₀Ok⟩ :=
    mBind_ok (by simpa only [lowerExp_assign] using (hg.run .left).before.lowered)
  obtain ⟨rt, a₂, tempOk⟩ := mBind_ok r₀Ok.2
  rcases rt with ⟨tc, td, ts⟩
  obtain ⟨c, a₃, cOk⟩ := mBind_ok tempOk.2
  obtain ⟨r, a₄, rOk⟩ := mBind_ok cOk.2
  obtain ⟨cc, _, ccOk⟩ := mBind_ok rOk.2
  obtain ⟨hcode, ha₅⟩ := M.pure_ok.1 ccOk.2
  have ccOk' : copy g.low.scope.width r.ty ts r.loc.dest a₄ = .ok (cc, g.low.after) := by
    simpa only [← ha₅] using ccOk.1
  obtain ⟨_, hta'⟩ := typed_assign (hg.run .left).before.typed
  obtain ⟨t, _, hta⟩ := hta'
  obtain ⟨_, hb⟩ := (hg.run .left).before.borrowed
  obtain ⟨_, borrowR, _⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨oR, hoR, hchk1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  obtain ⟨pl, hpl, hchk2⟩ := exBind_ok hchk1
  split at hchk2
  · simp [LabelCheck.refuse] at hchk2
  rename_i hi
  have g45 :=
    (grows_resolvePlace' rOk.1).trans
      (grows_copy'
        (by
          rw [← (hg.ct.inv .left).scopeWidth]
          exact ccOk'))
  obtain ⟨home, shape, srcIs⟩ :=
    tempFor_shape (ty := t) ⟨tc, td, ts, a₂⟩
      (by
        rw [← resolvePlace_ty (hg.run .left).before.agrees p r₀Ok.1 hta.place]
        exact tempOk.1)
  obtain ⟨outR, hev⟩ := assign_eval_rhs hg
  have swR : SitesWithin rhs (.assign p rhs) := by sites_within
  have g₁ := grows_resolvePlace' r₀Ok.1
  have g₂ := grows_tempFor' tempOk.1
  obtain ⟨fstH, po⟩ :=
    prepIntoHome (nv := ⟨t, home, true⟩) hg
      ⟨g₁, g₂, fun s => Nat.le_trans g45.size (hg.run s).before.fits, fun s =>
        Nat.le_trans g45.work (hg.run s).before.workFits, shape, cOk.1, hta.rhs, fun t' ht =>
        (hta.someImp t' ht).1, ⟨_, borrowR⟩, swR, fun s => (hev s).1, fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ mv⟩
  let ac : AssignCtx g :=
    ⟨t, pl, a₁, a₂, a₃, a₄, tc, c, cc, td, ts, r, home, g₁, g₁.trans g₂, hta.place, hpl,
      Bool.eq_false_iff.2 hi, srcIs, cOk.1, rOk.1, ccOk', hcode, outR, fun s => (hev s).2⟩
  have hsub :=
    subExp_seq_sameLeak (rest := seqs [r.code, cc]) (fst := fstH) (charge := fun s =>
      (pe.run s).work) hg ihR
      ⟨po.ctP, po.rP, fun s sg m => swR.1 (s, sg) m, hoR, hg.hlow, po.hp.hdA, po.hp.hnc,
        stopStates_of_match ac.ev⟩
      (assign_rhs_norm hg ac po.hp)
  exact
    ⟨hsub.1, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal po.hp.step hsub.2)⟩

/-- `retryLetTree` only raises labels, so `ValAgree` is preserved across retries. -/
private theorem letIn_retry_mono {f : LabelTree → LabelCheck.Result Out} {n : Nat} {tr : LabelTree}
    {u₁ u₂ : Val} (h : ValAgree tr u₁ u₂) : ValAgree (retryLetTree f n tr) u₁ u₂ := by
  induction n generalizing tr with
  | zero => exact h
  | succ _ ih =>
    simp only [retryLetTree]
    cases hf : f tr with
    | ok _ => exact h
    | error e =>
      cases e with
      | refuse _ => exact h
      | raise i sel need =>
        cases i with
        | succ _ => exact h
        | zero =>
          by_cases heq : tr.raiseAt sel need = tr <;> simp only [heq, ↓reduceIte]
          · exact h
          · exact ih (ValAgree.mono (LabelTree.le_raiseAt _ _ _) h)

/-- Shared unpacked lowering, home preparation, and body check data for `.letIn ty bound body`.
This mixes data and proof evidence. -/
private structure LetCtx {pe ty bound body} (g : ExpCtx pe (.letIn ty bound body)) where
  /-- allocator after allocating the variable home -/
  aBound : Alloc
  /-- allocator after lowering `bound` -/
  aBody : Alloc
  /-- allocator after lowering `body` -/
  aAfter : Alloc
  /-- home setup code -/
  hc : Flat.Stmt
  /-- lowered initializer code -/
  boundCode : Flat.Stmt
  /-- lowered body code -/
  bodyCode : Flat.Stmt
  /-- home assigned to the bound variable -/
  vhome : Home
  /-- destination for `bound` -/
  hdH : Dest
  /-- checked type of `bound` -/
  tyB : Option Ty
  /-- borrow loans active in `body` -/
  loans : List Borrow.Loan
  /-- Core outcome of `bound` on each side -/
  outB : Side → Core.Outcome
  /-- Flat state after home setup on each side -/
  fstH : Side → Flat.State 64
  /-- induction hypothesis for `body` -/
  ihBody : SameLeakHyp pe body
  /-- allocator grows across home allocation -/
  growsHome : Alloc.Grows g.low.before aBound
  /-- `g.low.after` matches `aAfter` with restored `dataTop` -/
  afterEq : g.low.after = { aAfter with dataTop := g.low.before.dataTop }
  /-- normal initializer typing implies `ty` and body typing -/
  someImp :
    ∀ t', tyB = some t' → t' = ty ∧ Check.typeOf (g.chk.ctx.push ty .local) body = .ok g.chk.ty
  /-- `body` passes borrow checking under `loans` -/
  borrowBody : ∃ rB, Borrow.borrowExp (g.chk.ctx.push ty .local) loans g.chk.liveAfter body = .ok rB
  /-- lowering `body` in the pushed scope produces `(bodyCode, aAfter)` -/
  bodyLow :
    lowerExp (g.low.scope.push ⟨ty, vhome, true⟩) body g.low.dest aBody = .ok (bodyCode, aAfter)
  /-- prepared home output for `bound` -/
  po :
    PrepHomeOut g bound g.low.before aBound aBody ⟨ty, vhome, true⟩ hc boundCode hdH tyB
      (g.chk.liveAfter ++ Borrow.usedLevels (g.chk.ctx.push ty .local) body) outB fstH
  /-- Core evaluation of `.letIn` on each side -/
  ev :
    ∀ s,
      (match some (outB s) with
        | some ⟨.normal v, st⟩ => (body.eval (pe.run s).core (st.push v)).map Outcome.pop
        | some ⟨sig, st⟩ => some ⟨sig, st⟩
        | none => none) =
        some (g.out s)

/-- Proof-only post-initializer runtime and CT-check premises for `letIn_runBody`. -/
private structure LetBodyRun {pe ty bound body} {g : ExpCtx pe (.letIn ty bound body)}
    (lc : LetCtx g) (cell : LabelCheck.Cell) (ctOutBody : LabelCheck.Out) (stB : Side → Core.State)
    (v : Side → Val) (fstB : Side → Flat.State 64) (f : Side → Nat) : Prop where
  /-- Core run evaluates `bound` normally on each side -/
  eval : ∀ s, bound.eval (pe.run s).core (g.st s).tick = some ⟨.normal (v s), stB s⟩
  /-- uncharged Flat run reaches `fstB s` on each side -/
  exec : ∀ s, Flat.exec (pe.run s).flat (f s) lc.boundCode (lc.fstH s) = .normal (fstB s)
  /-- charged `Finish` evidence for `bound` on each side -/
  finC :
    ∀ s,
      Finish (pe.run s) g.low.scope lc.aBound lc.tyB lc.hdH
        { lc.fstH s with cost := (lc.fstH s).cost + (pe.run s).work } ⟨.normal (v s), stB s⟩
        (Flat.exec (pe.run s).flat (f s) lc.boundCode
          { lc.fstH s with cost := (lc.fstH s).cost + (pe.run s).work })
  /-- relational label invariant in the pushed cell stack -/
  rel :
    LabelSound.Rel ⟨(pe.lctx .left).labels, cell :: g.cells⟩ ((stB .left).push (v .left))
      ((stB .right).push (v .right))
  /-- reference cells agree in the pushed cell stack -/
  refAgree : RefAgree (cell :: g.cells) ((stB .left).push (v .left)) ((stB .right).push (v .right))
  /-- `body` passes `LabelCheck.ctCheck` in the pushed cell stack -/
  chkBody :
    LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ (cell :: g.cells) false body =
      .ok ctOutBody
  /-- `body` passes `ctLowerOk` in the pushed cell stack -/
  lowBody : ctLowerOk ⟨(pe.lctx .left).labels, g.retTree⟩ (cell :: g.cells) false body = true

/-- One side of pushing the normal initializer result onto `Inv` and outer `Keeps` in `letIn`. -/
private theorem letIn_bound_push {pe ty bound body cell ctOutBody stB v fstB f}
    {g : ExpCtx pe (.letIn ty bound body)} (hg : g.Ok) (lc : LetCtx g)
    (hrun : LetBodyRun lc cell ctOutBody stB v fstB f) (s : Side) :
    Inv (pe.run s) (g.low.scope.push ⟨ty, lc.vhome, true⟩) lc.aBody ((stB s).push (v s)) (fstB s) ∧
      Keeps (pe.run s) g.low.scope g.low.before none .none (g.fst s) (fstB s) := by
  have hsound : Borrow.NoAlias.Visit.sound .w64 ⟨body, (stB s).push (v s)⟩ = true :=
    ((hg.run s).before.sound _
        (by
          rw [Borrow.NoAlias.visits.eq_def]
          exact
            List.mem_cons_of_mem _
              (List.mem_append_right _ (by simp [hrun.eval s, visits_self])))).1
  have finU := finish_uncharge_exec (hrun.finC s)
  rw [hrun.exec s] at finU
  obtain ⟨_, fn⟩ := finish_normal_inv finU
  obtain rfl := Flat.Outcome.normal.inj fn.eq
  have hfc := hrun.finC s
  rw [(exec_addCost (width := Width.w64.bits) (pe.run s).flat (pe.run s).work (f s) lc.boundCode
          (lc.fstH s)).trans
      (congrArg (Flat.Outcome.addCost (pe.run s).work) (hrun.exec s))] at hfc
  obtain ⟨hval, invAhead, _⟩ := hfc.2
  obtain ⟨t', ht', unitOk⟩ := hval
  have hteq : t' = ty := (lc.someImp t' ht').1
  rw [hteq] at ht' unitOk
  have fh :=
    (lc.po.hp.lh s).fresh lc.aBody (grows_lowerExp' (lc.po.rP .left).before.lowered)
      (Nat.le_trans (grows_lowerExp' lc.bodyLow).size
        (by simpa [lc.afterEq] using (hg.run s).before.fits))
  exact
    ⟨(Inv.push (c := ⟨pe.run s, g.low.scope, g.low.before, stB s, fstB s⟩) (p :=
            ⟨lc.aBody, ⟨ty, lc.vhome, true⟩, v s⟩) (fn.inv.realloc (hg.run s).before.inv.allocated)
            ⟨fh,
              (lc.po.hp.lh s).holds _ _ _ (fn.keeps.reads (lc.po.hp.lh s).dest) unitOk
                (fn.holds _ · ht'),
              ((Bool.and_eq_true _ _).mp hsound).1⟩).withCost
        (Nat.le_trans (Nat.le_add_right (fstB s).cost (pe.run s).work) invAhead.cost),
      Keeps.then (env := ⟨pe.run s, g.low.scope, g.low.before⟩)
        (Keeps.then (env := ⟨pe.run s, g.low.scope, g.low.before⟩) Keeps.tick
          (lc.po.hp.fresh s).keeps)
        (Keeps.fromFresh (k :=
          ⟨⟨pe.run s, g.low.scope, g.low.before⟩, lc.hdH, lc.fstH s, fstB s, lc.aBound, lc.tyB⟩)
          fn.keeps lc.growsHome (fun n hn => (lc.po.hp.lh s).slotsAbove n hn)
          fun t cell ht hc sp hsp pos => by
          dsimp only at ht
          rw [ht'] at ht
          cases ht
          exact (lc.po.hp.lh s).bytesAbove cell (by simpa [destCell] using hc) sp hsp pos)⟩

/-- Executing the body of `.letIn ty bound body` after a normal initializer yields `RefAgree` and
`SameLeak` on `lc.bodyCode`. -/
private theorem letIn_runBody {pe ty bound body cell ctOutBody stB v fstB f}
    {g : ExpCtx pe (.letIn ty bound body)} (hg : g.Ok) (lc : LetCtx g)
    (hrun : LetBodyRun lc cell ctOutBody stB v fstB f) :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx lc.bodyCode fstB := by
  obtain ⟨outBody, hbodyEv⟩ :=
    Side.choose (P := fun s ob =>
      body.eval (pe.run s).core ((stB s).push (v s)) = some ob ∧ ob.pop = g.out s) fun s => by
      have ev := (hg.run s).eval
      simp only [Exp.eval, hrun.eval s] at ev
      exact Option.map_eq_some_iff.1 ev
  have typedBody : Check.typeOf (g.chk.ctx.push ty .local) body = .ok g.chk.ty := by
    have finU := finish_uncharge_exec (hrun.finC .left)
    rw [hrun.exec .left] at finU
    obtain ⟨t', ht', _⟩ := finU.2.1
    exact (lc.someImp t' ht').2
  have hpush := fun s => letIn_bound_push hg lc hrun s
  have fits : ∀ s, lc.aAfter.dataMax ≤ (pe.run s).dataBytes := fun s => by
    simpa [lc.afterEq] using (hg.run s).before.fits
  obtain ⟨hrefPop, slBody⟩ :=
    runPushedBody (cell := cell) (nv := ⟨ty, lc.vhome, true⟩) (binder := .local) (loans := lc.loans)
      hg lc.ihBody
      ⟨fun s =>
        (lc.po.hp.lh s).fresh lc.aBody (grows_lowerExp' (lc.po.rP .left).before.lowered)
          (Nat.le_trans (grows_lowerExp' lc.bodyLow).size (fits s)),
        fun s => (hpush s).2, fun s => (hpush s).1, hrun.rel, hrun.refAgree, fits, fun s => by
        simpa [lc.afterEq] using (hg.run s).before.workFits, rfl, lc.bodyLow, typedBody, fun _ h =>
        h, lc.borrowBody, by sites_within, fun s => (hbodyEv s).1, fun s _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [hrun.eval s, mv])),
        hrun.chkBody, hrun.lowBody⟩
  exact ⟨by simpa [← (hbodyEv .left).2, ← (hbodyEv .right).2, Outcome.pop] using hrefPop, slBody⟩

/-- Constant-time check premises for a reference-bound `.letIn`. -/
private theorem letIn_refBound_ok {lscope cells ty bound body cell direct ctOut}
    (hrb : refBound cells bound = some (.ok (cell, direct)))
    (hchk : LabelCheck.ctCheck lscope cells false (.letIn ty bound body) = .ok ctOut)
    (hlowOk : ctLowerOk lscope cells false (.letIn ty bound body) = true) :
    LabelCheck.ctCheck lscope (cell :: cells) false body = .ok ctOut ∧
      ctLowerOk lscope (cell :: cells) false body = true ∧
      ∀ p,
        (bound = .borrow false p ∨ bound = .borrow true p ∨ ∃ ex lo hi, bound = .slice ex p lo hi) →
          ∃ pl, placeLabel cells p = .ok pl ∧ pl.index = false := by
  have hchkBody : LabelCheck.ctCheck lscope (cell :: cells) false body = .ok ctOut := by
    simp only [LabelCheck.ctCheck, LabelCheck.checkLetRef, hrb, bind, Except.bind] at hchk
    split at hchk
    · cases hchk
    · exact unbind_ok hchk
  refine ⟨hchkBody, ?_⟩
  cases bound with
  | borrow ex p
  | slice ex p _ _ =>
    cases ex <;>
      ( dsimp only [ctLowerOk] at hlowOk
        rw [hrb] at hlowOk
        cases hpl : placeLabel cells p with
        | error _ => simp [hpl] at hlowOk
        | ok pl =>
          simp only [hpl, Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
          refine ⟨hlowOk.2, fun _ hp => ?_⟩
          rcases hp with h' | h' | ⟨_, _, _, h'⟩ <;> cases h' <;> exact ⟨pl, hpl, hlowOk.1⟩)
  | _ =>
    dsimp only [ctLowerOk] at hlowOk
    rw [hrb] at hlowOk
    exact ⟨hlowOk, by rintro _ (h' | h' | ⟨_, _, _, h'⟩) <;> cases h'⟩

/-- Reference-bound branch of `letIn_sameLeak`, where `refBound` succeeds with `(cell, direct)`. -/
private theorem letIn_refBound_branch {pe ty bound body cell direct}
    {g : ExpCtx pe (.letIn ty bound body)} (hg : g.Ok) (lc : LetCtx g)
    (hrb : refBound g.cells bound = some (.ok (cell, direct))) :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx (seqs [lc.boundCode, lc.bodyCode]) lc.fstH := by
  obtain ⟨hchkBody, hlowBody, idxOk⟩ := letIn_refBound_ok hrb hg.hchk hg.hlow
  obtain ⟨v, rbo⟩ :=
    refBound_sameLeak (req :=
      ⟨bound, ⟨g.low.scope, lc.hdH, lc.aBound, lc.aBody, lc.boundCode⟩,
        ⟨g.chk.ctx, lc.tyB, g.chk.loans,
          g.chk.liveAfter ++ Borrow.usedLevels (g.chk.ctx.push ty .local) body⟩,
        lc.outB, rfl, rfl, lc.po.rP, lc.po.hp.hdA, ⟨cell, direct, hrb⟩, idxOk⟩)
      lc.po.ctP
  obtain ⟨fP, hfinC⟩ := Side.choose fun s => (lc.po.rP s).finish
  have hev : ∀ s, bound.eval (pe.run s).core (g.st s).tick = some (.value v (g.st s).tick.tick) :=
    fun s => (lc.po.rP s).eval.trans (congrArg some (rbo.val s))
  have hfinC' :
    ∀ s,
      Finish (pe.run s) g.low.scope lc.aBound lc.tyB lc.hdH
        { lc.fstH s with cost := (lc.fstH s).cost + (pe.run s).work }
        ⟨.normal v, (g.st s).tick.tick⟩
        (Flat.exec (pe.run s).flat (fP s) lc.boundCode
          { lc.fstH s with cost := (lc.fstH s).cost + (pe.run s).work }) :=
    fun s => by
    have h := hfinC s
    have hv := rbo.val s
    dsimp only at hv
    rwa [hv] at h
  obtain ⟨fstB, hfn⟩ := Side.choose fun s => finish_normal_inv (finish_uncharge_exec (hfinC' s))
  have htop :
    ∀ s, LabelSound.Holds g.cells (g.st s) → LabelSound.CellOk (cell :: g.cells) 0 cell v :=
    fun s hh => by
    obtain ⟨v', h1, top⟩ :=
      LabelSound.refBound_run (s :=
        ⟨g.cells, bound, cell, direct, (pe.run s).core, (g.st s).tick, .value v (g.st s).tick.tick⟩)
        hrb hh.tick (hev s)
    cases h1
    exact top
  obtain ⟨hrefEnd, slBody⟩ :=
    letIn_runBody hg lc
      ⟨hev, fun s => (hfn s).eq, hfinC',
        LabelSound.Rel.push (p := ⟨cell, v, v⟩) hg.ct.tick.tick.rel
          ⟨htop .left hg.ct.rel.holds₁, htop .right hg.ct.rel.holds₂, fun _ _ => rfl, fun _ =>
            ValAgree.refl _ _, fun _a _b _c _d _e _f h1 h2 => by
            dsimp only at h1 h2
            rw [h1] at h2
            cases h2
            rfl⟩,
        fun idx c hc' href =>
        match idx with
        | 0 => by simp [Core.State.push]
        | k + 1 => hg.ct.refAgree k c hc' href,
        hchkBody, hlowBody⟩
  exact
    ⟨hrefEnd,
      SameLeak.seq_normal ⟨fun s => hg.ct.reach s ⟨fP s, (hfn s).eq⟩, rbo.sameLeak.uncharge⟩ slBody⟩

/-- Non-reference branch of `letIn_sameLeak`, where `refBound` returns `none`. -/
private theorem letIn_plain_branch {pe ty bound body} {g : ExpCtx pe (.letIn ty bound body)}
    (hg : g.Ok) (ihB : SameLeakHyp pe bound) (lc : LetCtx g) (hrb : refBound g.cells bound = none) :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx (seqs [lc.boundCode, lc.bodyCode]) lc.fstH := by
  have hchk := hg.hchk
  have hlowOk := hg.hlow
  simp only [LabelCheck.ctCheck, hrb, ctLowerOk] at hchk hlowOk
  obtain ⟨ob, hob, hretry⟩ := bind_eq_ok hchk
  simp only [hob, ctCheck_exit_false' hob, Bool.or_false, Bool.and_eq_true] at hretry hlowOk
  obtain ⟨_, hretry', _⟩ := bind_eq_ok hretry
  have swB : SitesWithin bound (.letIn ty bound body) := by sites_within
  exact
    subExp_seq_sameLeak (rest := lc.bodyCode) (fst := lc.fstH) (charge := fun s => (pe.run s).work)
      hg ihB
      ⟨lc.po.ctP, lc.po.rP, fun s sg m => swB.1 (s, sg) m, hob, hlowOk.1, lc.po.hp.hdA,
        lc.po.hp.hnc, stopStates_of_match lc.ev⟩
      fun n => by
      have hev : ∀ s, bound.eval (pe.run s).core (g.st s).tick = some ⟨.normal (n.v s), n.st' s⟩ :=
        fun s => (lc.po.rP s).eval.trans (congrArg some (n.eq s))
      have mkRf : ∀ s, LabelSound.Holds g.cells (g.st s) → Borrow.NoAlias.refFree (n.v s) = true :=
        fun s hh => by
        simpa [Signal.free] using
          (LabelSound.runMode (env := pe.env) (s :=
              ⟨.w64, pe.oracle s, ⟨⟨(pe.lctx .left).labels, g.retTree⟩, g.cells, none, false⟩,
                bound, ob, (g.st s).tick, ⟨.normal (n.v s), n.st' s⟩⟩)
              hg.rctx.envOk (ctCheck_implies_check' hob) hh.tick
              (eval_of_coreEq (hg.rctx.envEq s) (hev s))).free
      let tLet :=
        retryLetTree
          (fun t =>
            LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ (⟨t, false⟩ :: g.cells) false
              body)
          (tyLeafCount ty + 1) ob.tree
      exact
        letIn_runBody hg lc
          ⟨hev, fun s => (n.fn s).eq, n.finC,
            LabelSound.Rel.push_free (p := ⟨tLet, n.v .left, n.v .right⟩) n.rel
              ⟨mkRf .left hg.ct.rel.holds₁, mkRf .right hg.ct.rel.holds₂,
                letIn_retry_mono n.valAgree⟩,
            refAgree_push_nonref n.refAgree, retryLetTree_ok hretry', hlowOk.2⟩

/-- Unpacks paired Core evaluation of the bound expression in `.letIn ty bound body`. -/
private theorem letIn_eval_bound {pe ty bound body} {g : ExpCtx pe (.letIn ty bound body)}
    (hg : g.Ok) :
    ∃ outB : Side → Core.Outcome,
      ∀ s,
        bound.eval (pe.run s).core (g.st s).tick = some (outB s) ∧
          (match some (outB s) with
            | some ⟨.normal v, st⟩ => (body.eval (pe.run s).core (st.push v)).map Outcome.pop
            | some ⟨sig, st⟩ => some ⟨sig, st⟩
            | none => none) =
            some (g.out s) :=
  Side.choose (P := fun s o =>
    bound.eval (pe.run s).core (g.st s).tick = some o ∧
      (match some o with
        | some ⟨.normal v, st⟩ => (body.eval (pe.run s).core (st.push v)).map Outcome.pop
        | some ⟨sig, st⟩ => some ⟨sig, st⟩
        | none => none) =
        some (g.out s))
    fun s => by
    have ev := (hg.run s).eval
    simp only [Exp.eval] at ev
    cases h : bound.eval (pe.run s).core (g.st s).tick <;> simp [h] at ev
    exact ⟨_, rfl, ev⟩

/-- Local bindings `.letIn ty bound body` preserve `RefAgree` and `SameLeak`. -/
private theorem letIn_sameLeak {pe : PairEnv} {ty : Ty} {bound body : Exp}
    (ihB : SameLeakHyp pe bound) (ihBody : SameLeakHyp pe body) :
    SameLeakHyp pe (.letIn ty bound body) := fun g hg => by
  obtain ⟨_, inner, hafter⟩ :=
    withinScope_ok (by simpa only [lowerExp_letIn] using (hg.run .left).before.lowered)
  obtain ⟨vhome, aHome, homeOk⟩ := mBind_ok inner
  obtain ⟨rh, aBound, destOk⟩ := mBind_ok homeOk.2
  rcases rh with ⟨hc, hdH⟩
  obtain ⟨boundCode, aBody, boundOk⟩ := mBind_ok destOk.2
  obtain ⟨bodyCode, aAfter, bodyOk⟩ := mBind_ok boundOk.2
  obtain ⟨hcode, haAfter⟩ := M.pure_ok.1 bodyOk.2
  have fitsAll : ∀ s, aAfter.dataMax ≤ (pe.run s).dataBytes := fun s => by
    simpa [haAfter, hafter] using (hg.run s).before.fits
  have workAll : ∀ s, aAfter.work ≤ (pe.run s).work := fun s => by
    simpa [haAfter, hafter] using (hg.run s).before.workFits
  obtain ⟨tyB, htl⟩ := typed_let (hg.run .left).before.typed
  obtain ⟨_, hb⟩ := (hg.run .left).before.borrowed
  obtain ⟨loansB, borrowB, hb2⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, borrowBody, _⟩ := exBind_ok hb2
  have gH := (grows_homeFor' homeOk.1).trans (grows_homeDest' destOk.1)
  have gBody := grows_lowerExp' bodyOk.1
  obtain ⟨outB, hev⟩ := letIn_eval_bound hg
  let loans :=
    loansB.map (fun x => { holder := (g.chk.ctx.push ty .local).vars.length - 1, target := x }) ++
      g.chk.loans
  obtain ⟨fstH, po⟩ :=
    prepIntoHome (nv := ⟨ty, vhome, true⟩) hg
      ⟨Alloc.Grows.refl _, gH, fun s => Nat.le_trans gBody.size (fitsAll s), fun s =>
        Nat.le_trans gBody.work (workAll s),
        homeShape ⟨g.low.scope.width, ty, g.low.before, aHome, aBound, vhome, hc, hdH⟩ homeOk.1
          destOk.1,
        boundOk.1, htl.bound, fun t' ht => (htl.someImp t' ht).1, ⟨_, borrowB⟩, by sites_within,
        fun s => (hev s).1, fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ mv)⟩
  let lc : LetCtx g :=
    ⟨aBound, aBody, aAfter, hc, boundCode, bodyCode, vhome, hdH, tyB, loans, outB, fstH, ihBody, gH,
      by simpa [haAfter] using hafter, htl.someImp, ⟨_, borrowBody⟩, bodyOk.1, po, fun s => by
      simpa [(hev s).1] using (hev s).2⟩
  have htail :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx (seqs [boundCode, bodyCode]) fstH := by
    cases hrb : refBound g.cells bound with
    | some label =>
      cases label with
      | error _ =>
        have hk := hg.hchk
        simp [LabelCheck.ctCheck, LabelCheck.checkLetRef, hrb, bind, Except.bind] at hk
      | ok cd => exact letIn_refBound_branch hg lc hrb
    | none => exact letIn_plain_branch hg ihB lc hrb
  exact
    ⟨htail.1, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal po.hp.step htail.2)⟩

/-! ## Multi-way branches: `switch` and `matchEnum` -/

/-- Evaluates a public `.switch` scrutinee to the same scalar value on both sides. -/
private theorem switch_scrut_eval {pe scrut cases arms dflt sScrut armsTy dfltTy la}
    {g : ExpCtx pe (.switch scrut cases arms dflt)} (hg : g.Ok)
    (hts : TypedSwitch g.chk.ctx scrut cases arms dflt g.chk.ty sScrut armsTy dfltTy)
    (hla : atomLabel g.cells scrut = .ok la) (hla0 : la.isSecret = false) :
    ∃ n, ∀ s, scrut.eval .w64 (g.st s).cells = some (.scalar sScrut n) := by
  have ev₁ := (hg.run .left).eval
  simp only [Exp.eval, hg.width .left] at ev₁
  cases hn₁ : scrut.evalNat .w64 (g.st .left).cells <;> simp [hn₁] at ev₁
  rename_i n
  obtain ⟨s', vScrut₁⟩ : ∃ s', scrut.eval .w64 (g.st .left).cells = some (.scalar s' n) := by
    cases h : Atom.eval .w64 (g.st .left).cells scrut <;> simp only [Atom.evalNat, h] at hn₁
    · cases hn₁
    cases ‹Val› <;> cases hn₁
    exact ⟨_, rfl⟩
  have hSc :=
    Inv.atom_scalar (c :=
      ⟨pe.run .left, g.low.scope, g.low.before, (g.st .left).tick,
        { g.fst .left with cost := (g.fst .left).cost + 1 }⟩)
      (q := ⟨g.chk.ctx, scrut, sScrut, s', n⟩) (hg.ct.inv .left).tick
      ⟨(hg.run .left).before.agrees, hts.scrutTy, vScrut₁⟩
  dsimp only at hSc
  rw [hSc] at vScrut₁
  exact
    ⟨n,
      Side.both vScrut₁
        (by rw [← Rel.atom_eq (q := ⟨.w64, scrut, la⟩) hg.ct.rel ⟨hla, hla0⟩, vScrut₁])⟩

/-- Unpacked lowering, typing, scrutinee, and branch data for `switch_dispatch`. This mixes data
and proof evidence. -/
private structure SwitchCtx {pe scrut cases arms dflt}
    (g : ExpCtx pe (.switch scrut cases arms dflt)) where
  /-- scrutinee scalar type -/
  sScrut : Core.Scalar
  /-- joined arm type -/
  armsTy : Option Ty
  /-- default branch type -/
  dfltTy : Option Ty
  /-- scrutinee label -/
  la : LabelTree
  /-- arms CT-check output -/
  oa : LabelCheck.Out
  /-- default CT-check output -/
  od : LabelCheck.Out
  /-- allocator after `atomSrc` -/
  m₀ : Alloc
  /-- allocator after `atomOperand` -/
  m₁ : Alloc
  /-- allocator after lowering `dflt` -/
  m₂ : Alloc
  /-- lowered scrutinee operand code -/
  c₁ : Flat.Stmt
  /-- lowered scrutinee operand -/
  op : Flat.Operand
  /-- lowered default branch code -/
  dfltCode : Flat.Stmt
  /-- lowered switch chain code -/
  chain : Flat.Stmt
  /-- evaluated scrutinee value -/
  n : Nat
  /-- Flat states after scrutinee operand lowering -/
  fst' : Side → Flat.State 64
  /-- induction hypothesis for arms -/
  ihArms : SameLeakArmsHyp pe arms
  /-- induction hypothesis for default branch -/
  ihDflt : SameLeakHyp pe dflt
  /-- typing witness for `.switch` -/
  hts : TypedSwitch g.chk.ctx scrut cases arms dflt g.chk.ty sScrut armsTy dfltTy
  /-- borrow-check witness for arms -/
  borrowArms : ∃ r, Borrow.borrowCases g.chk.ctx g.chk.loans g.chk.liveAfter arms = .ok r
  /-- borrow-check witness for default branch -/
  borrowDflt : ∃ r, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter dflt = .ok r
  /-- CT-check witness for arms -/
  hoa : LabelCheck.ctCheckArms ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false arms = .ok oa
  /-- CT-check witness for default branch -/
  hod : LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false dflt = .ok od
  /-- `ctLowerOk` for arms -/
  lowArms : ctLowerOkArms ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false arms = true
  /-- `ctLowerOk` for default branch -/
  lowDflt : ctLowerOk ⟨(pe.lctx .left).labels, g.retTree⟩ g.cells false dflt = true
  /-- allocator growth across `atomSrc` -/
  g₀ : Alloc.Grows g.low.before m₀
  /-- scrutinee `atomOperand` lowering -/
  h₁ : atomOperand g.low.scope scrut m₀ = .ok ((c₁, op), m₁)
  /-- default branch lowering -/
  h₂ : lowerExp g.low.scope dflt g.low.dest m₁ = .ok (dfltCode, m₂)
  /-- case-chain lowering -/
  hchain : lowerCases g.low.scope cases arms dfltCode op g.low.dest m₂ = .ok (chain, g.low.after)
  /-- scrutinee evaluates to `.scalar sScrut n` on both sides -/
  vScrutS : ∀ s, scrut.eval .w64 (g.st s).cells = some (.scalar sScrut n)
  /-- scrutinee operand reaches `fst'` with matching value -/
  aout :
    AtomPubOut
      ⟨pe.toPairRuns, g.cells, g.low.scope, m₀, fun s => (g.st s).tick, fun s =>
        { g.fst s with cost := (g.fst s).cost + 1 }⟩
      ⟨scrut, c₁, op, m₁, la, sScrut, n⟩ fst'

/-- Dispatches the lowered `.switch` tag chain via `cases_sameLeak`. -/
private theorem switch_dispatch {pe scrut cases arms dflt}
    {g : ExpCtx pe (.switch scrut cases arms dflt)} (hg : g.Ok) (sc : SwitchCtx g) :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx sc.chain sc.fst' := by
  have g₂ := grows_lowerExp' sc.h₂
  have g12 := sc.g₀.trans ((grows_atomOperand' sc.h₁).trans g₂)
  have hnS : ∀ s, scrut.evalNat .w64 (g.st s).cells = some sc.n := fun s => by
    simp [Atom.evalNat, sc.vScrutS s]
  have ct₀ := hg.ct.tick.ofFresh sc.g₀ fun _ => OnlyFresh.refl _ _
  have hle : sc.sScrut.size .w64 ≤ 2 ^ 64 := by cases sc.sScrut <;> decide
  have hle' : sc.sScrut.size g.chk.ctx.width ≤ 2 ^ 64 := by
    rwa [(hg.run .left).before.agrees.width, (hg.ct.inv .left).scopeWidth]
  exact
    cases_sameLeak (P := RefAgree g.cells (g.out .left).state (g.out .right).state) cases arms
      ⟨sc.hchain, fun s =>
        ⟨by decide, by
          have hw := sc.aout.word s
          rwa [Scalar.word_of_ne .w64 sc.hts.notI32] at hw, fun j hj =>
          Nat.lt_of_lt_of_le
            (atomOperand_below (c :=
              ⟨pe.run s, g.low.scope, sc.m₀, (g.st s).tick,
                { g.fst s with cost := (g.fst s).cost + 1 }⟩)
              (ct₀.inv s) ⟨scrut, sc.c₁, j, sc.m₁⟩ (by simpa [hj] using sc.h₁))
            g₂.slots,
          Nat.lt_of_lt_of_le
            (Inv.atom_lt (c :=
              ⟨pe.run s, g.low.scope, sc.m₀, (g.st s).tick,
                { g.fst s with cost := (g.fst s).cost + 1 }⟩)
              (q := ⟨scrut, sc.sScrut, sc.n⟩) (ct₀.inv s) (sc.vScrutS s))
            hle,
          fun c' hc' => Nat.lt_of_lt_of_le (sc.hts.fits c' hc') hle'⟩,
        fun hnone _ hof =>
        runBranch hg sc.ihDflt
          ⟨sc.g₀.trans (grows_atomOperand' sc.h₁),
            lowerCases_grows arms g.low.scope cases sc.dfltCode sc.op g.low.dest sc.m₂ sc.chain
              g.low.after sc.hchain,
            fun s => ((sc.aout.fresh s).mono sc.g₀.slots).trans ((hof s).mono g12.slots), sc.hod,
            sc.lowDflt, sc.h₂, sc.hts.dfltTyped, (join_some sc.hts.joined).2, sc.borrowDflt, by
            sites_within, fun s => by
            simpa only [Exp.eval, hg.width s, hnS s, hnone] using (hg.run s).eval, fun s _ mv => by
            rw [Borrow.NoAlias.visits.eq_def]
            exact List.mem_cons_of_mem _ (by simp [hg.width s, hnS s, hnone, mv])⟩,
        fun k arm mA mA' armCode _ hfirst hat hlowA gA₀ gA₁ hof => by
        have ar := armAt_some hat
        obtain ⟨_, armTyped, same⟩ := casesTy_at sc.hts.armsTyped hat
        obtain ⟨_, hoA⟩ := ctCheckArms_at sc.hoa hat
        obtain ⟨_, borrowArms⟩ := sc.borrowArms
        exact
          runBranch hg (sameLeakArmsHyp_at sc.ihArms hat)
            ⟨g12.trans gA₀, gA₁, fun s =>
              ((sc.aout.fresh s).mono sc.g₀.slots).trans ((hof s).mono g12.slots), hoA,
              ctLowerOkArms_at sc.lowArms hat, hlowA, armTyped, fun t ht =>
              (join_some sc.hts.joined).1 t (same t ht),
              borrowCases_at_ok ⟨g.chk.ctx, g.chk.loans, g.chk.liveAfter, arms, k, arm⟩ borrowArms
                hat,
              ⟨fun _ m => by simp [callSites, ar.calls _ m], fun _ m => by
                simp [externSites, ar.externs _ m], fun _ m => by
                simp [syscallSites, ar.syscalls _ m]⟩,
              fun s => by
              simpa only [Exp.eval, hg.width s, hnS s, hfirst, ar.eval] using (hg.run s).eval,
              fun s _ mv => by
              rw [Borrow.NoAlias.visits.eq_def]
              exact List.mem_cons_of_mem _ (by simp [hg.width s, hnS s, hfirst, ar.visit, mv])⟩⟩

/-- Switches `.switch scrut cases arms dflt` preserve `RefAgree` and `SameLeak`. -/
private theorem switch_sameLeak {pe scrut cases arms dflt} (ihArms : SameLeakArmsHyp pe arms)
    (ihDflt : SameLeakHyp pe dflt) : SameLeakHyp pe (.switch scrut cases arms dflt) := fun g hg =>
  by
  obtain ⟨r₀, m₀, h₀⟩ :=
    mBind_ok (by simpa only [lowerExp_switch] using (hg.run .left).before.lowered)
  have hnw : Ty.isWide g.low.scope.width r₀.2.2 = false := by
    rw [(hg.ct.inv .left).scopeWidth]
    exact not_isWide_w64 _
  obtain ⟨r₁, m₁, h₁⟩ := mBind_ok (by simpa only [hnw, Bool.false_eq_true, ↓reduceIte] using h₀.2)
  rcases r₁ with ⟨c₁, op⟩
  obtain ⟨dfltCode, m₂, h₂⟩ := mBind_ok h₁.2
  obtain ⟨chain, _, h₃⟩ := mBind_ok h₂.2
  obtain ⟨hcode, ha₃⟩ := M.pure_ok.1 h₃.2
  obtain ⟨sScrut, hts'⟩ := typed_switch ⟨scrut, cases, arms, dflt⟩ (hg.run .left).before.typed
  obtain ⟨_, _, hts⟩ := hts'
  obtain ⟨_, hb⟩ := (hg.run .left).before.borrowed
  obtain ⟨_, _, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, borrowArms, hb2⟩ := exBind_ok hb1
  obtain ⟨_, borrowDflt, _⟩ := exBind_ok hb2
  obtain ⟨la, hla, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  obtain ⟨_, hoa, hchk2⟩ := exBind_ok hchk
  obtain ⟨_, hod, _⟩ := exBind_ok hchk2
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have g₀ := grows_atomSrc' h₀.1
  have hla0 : la.isSecret = false := Bool.eq_false_iff.2 hns
  obtain ⟨n, vScrutS⟩ := switch_scrut_eval hg hts hla hla0
  obtain ⟨fst', aout⟩ :=
    atomOperand_pub_eq (req := ⟨scrut, c₁, op, m₁, la, sScrut, n⟩)
      (hg.ct.tick.ofFresh g₀ fun _ => OnlyFresh.refl _ _) ⟨h₁.1, hla, hla0, vScrutS .left⟩
  obtain ⟨href, slChain⟩ :=
    switch_dispatch hg
      ⟨sScrut, _, _, la, _, _, m₀, m₁, m₂, c₁, op, dfltCode, chain, n, fst', ihArms, ihDflt, hts,
        ⟨_, borrowArms⟩, ⟨_, borrowDflt⟩, hoa, hod, hlowOk.1, hlowOk.2, g₀, h₁.1, h₂.1, by
        simpa [ha₃] using h₃.1, vScrutS, aout⟩
  exact
    ⟨href, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal aout.step slChain)⟩

/-- Unpacked paired Core evaluation and public place-label checks for `matchEnum_sameLeak`. This
mixes data and proof evidence. -/
private structure MatchEvalOut {pe scrut arms} (g : ExpCtx pe (.matchEnum scrut arms)) where
  /-- resolved Core path of the scrutinee -/
  path : Path
  /-- active enum variant tag -/
  tag : Nat
  /-- active enum payload value -/
  payload : Val
  /-- selected arm expression -/
  arm : Exp
  /-- arm Core outcome before popping on each side -/
  outArm : Side → Core.Outcome
  /-- scrutinee place label -/
  pl : PlaceLabel
  /-- `ctCheckArms` output -/
  oa : Out
  /-- scrutinee place label check -/
  hpl : placeLabel g.cells scrut = .ok pl
  /-- scrutinee indices are public -/
  pubIdx : pl.index = false
  /-- `ctCheckArms` succeeds -/
  hoa :
    LabelCheck.ctCheckArms ⟨(pe.lctx .left).labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells)
        false arms =
      .ok oa
  /-- scrutinee resolves identically on each side -/
  resolve : ∀ s, scrut.resolve .w64 (g.st s) = some path
  /-- scrutinee reads the same enum value on each side -/
  get : ∀ s, (g.st s).get path = some (.enum tag payload)
  /-- active arm lookup at `tag` -/
  hat : armAt arms tag = some arm
  /-- arm evaluates to `outArm s` on each side -/
  evalA : ∀ s, arm.eval (pe.run s).core ((g.st s).tick.push payload) = some (outArm s)
  /-- popped arm outcome equals `g.out s` on each side -/
  popEq : ∀ s, (outArm s).pop = g.out s

/-- Shared `matchEnum` context after resolving the scrutinee enum and loading its tag. This mixes
data and proof evidence. -/
private structure MatchCtx {pe scrut arms} (g : ExpCtx pe (.matchEnum scrut arms)) where
  /-- unpacked Core evaluation and place-label checks -/
  me : MatchEvalOut g
  /-- enum payload types -/
  payloads : TyList
  /-- linearity flag of the enum type -/
  lin : Bool
  /-- base address slot of the resolved scrutinee -/
  a : Nat
  /-- byte offset of the resolved scrutinee -/
  o : Nat
  /-- active payload type -/
  pty : Ty
  /-- constant-time check output for the active arm -/
  oArm : Out
  /-- resolved scrutinee place -/
  r : Resolved
  /-- allocator after `resolvePlace` -/
  m₁ : Alloc
  /-- paired Flat states after `resolvePlace` -/
  fstP : Side → Flat.State 64
  /-- enum memory home on each side -/
  eh : Side → PathHome
  /-- encoded payload bytes on each side -/
  pb : Side → List UInt8
  /-- induction hypothesis for `arms` -/
  ihArms : SameLeakArmsHyp pe arms
  /-- active payload type lookup at `me.tag` -/
  payloadTy : payloads.get? me.tag = some pty
  /-- payload value is reference-free -/
  refFree : Borrow.NoAlias.refFree me.payload = true
  /-- typing of `arms` -/
  armsTyped : Check.armsTy g.chk.ctx payloads arms = .ok g.chk.ty
  /-- borrow checking of `arms` -/
  armsBorrowed :
    ∃ brRes, Borrow.borrowArms g.chk.ctx g.chk.loans g.chk.liveAfter payloads arms = .ok brRes
  /-- `ctCheck` for the active arm -/
  armChk :
    LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false
        me.arm =
      .ok oArm
  /-- `ctLowerOk` for the active arm -/
  armLowOk :
    ctLowerOk ⟨(pe.lctx .left).labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false me.arm =
      true
  /-- resolving the scrutinee place yields `(r, m₁)` -/
  rLow : resolvePlace g.low.scope scrut g.low.before = .ok (r, m₁)
  /-- resolved scrutinee location is `.mem a o` -/
  locEq : r.loc = .mem a o
  /-- paired `PlaceOk` evidence for the resolved scrutinee -/
  pok : PlaceOk g.ctState.tick ⟨g.chk.ctx, scrut, r, m₁, .enum payloads lin, me.path⟩ fstP
  /-- `homeIn` maps `me.path` to `eh s` on each side -/
  homeEq : ∀ s, homeIn (pe.run s) g.low.scope me.path = some (eh s)
  /-- `eh s` holds the enum type on each side -/
  tyEq : ∀ s, (eh s).ty = .enum payloads lin
  /-- when the enum is non-empty, `fstP.frame.slots a + o = (eh s).addr` -/
  addrEq :
    ∀ s,
      0 < (Ty.enum payloads lin).size .w64 →
        BitVec.toNat (w := Width.w64.bits) ((fstP s).frame.slots a) + o = (eh s).addr
  /-- `EnumAtInfo` on each side -/
  enumInfo :
    ∀ s,
      EnumAtInfo (pe.run s) g.low.scope { g.fst s with cost := (g.fst s).cost + 1 } (eh s) payloads
        me.tag me.payload pty (pb s)

/-- In `matchEnum`, a public scrutinee evaluates to the same enum value in both states. -/
private theorem matchEnum_get_eq {labels cells st₁ st₂ path tag payload tr tc}
    (rel : LabelSound.Rel ⟨labels, cells⟩ st₁ st₂) (hli : LiesInAt cells path tr tc)
    (hpub : tr.isSecret = false) (hget₁ : st₁.get path = some (.enum tag payload)) :
    st₂.get path = some (.enum tag payload) := by
  have hgt₁ :=
    LabelSound.get_eq (st := st₁)
      (by
        rw [rel.holds₁.length]
        exact hli.rootLt)
  have hgt₂ :=
    LabelSound.get_eq (st := st₂)
      (by
        rw [rel.holds₂.length]
        exact hli.rootLt)
  rw [rel.holds₁.length] at hgt₁
  rw [rel.holds₂.length] at hgt₂
  rw [hgt₁] at hget₁
  rw [hgt₂]
  cases hc₁ : st₁.cells[cells.length - 1 - path.root]? <;> simp [hc₁] at hget₁
  cases hc₂ : st₂.cells[cells.length - 1 - path.root]? with
  | none =>
    have hlen₂ : st₂.cells.length = cells.length := rel.holds₂.length
    have hlt : path.root < cells.length := hli.rootLt
    exact absurd (List.getElem?_eq_none_iff.1 hc₂) (by omega)
  | some c₂ =>
    simp only [Option.bind_some]
    rw [←
      ValAgree.get_eq_of_not_isSecret ((rel.same _ _ hli.cell).2 hli.noRef _ c₂ hc₁ hc₂)
        (by rwa [hli.labelEq]),
      hget₁]

/-- Loading an enum tag from memory reaches a frame with `dst = BitVec.ofNat 64 mc.me.tag`. -/
private theorem matchEnum_load_tag {pe scrut arms tagW} {g : ExpCtx pe (.matchEnum scrut arms)}
    (hg : g.Ok) (mc : MatchCtx g) (s : Side) (htw : Flat.Width.bytes tagW = Width.w64.bytes) :
    Reaches (pe.run s).flat (.load mc.m₁.nextSlot tagW (.slot mc.a) mc.o) (mc.fstP s)
      { (mc.fstP s) with
        frame :=
          (mc.fstP s).frame.set mc.m₁.nextSlot (BitVec.ofNat Width.w64.bits mc.me.tag) } := by
  have hpos : 0 < (Ty.enum mc.payloads mc.lin).size .w64 := by
    rw [← mc.tyEq s]
    have : Width.w64.bytes = 8 := rfl
    have := (mc.enumInfo s).sizeGe
    omega
  have r :=
    Reaches.load (ctx := (pe.run s).flat) (st := mc.fstP s) (dst := mc.m₁.nextSlot) (width := tagW)
      (base := .slot mc.a) (offset := mc.o)
      (by
        rw [Operand.eval_slot,
          effectiveAddr_of_fits (size := Width.w64.bytes) (by decide)
            (by
              have :=
                (Inv.pathValue (c :=
                    ⟨pe.run s, g.low.scope, g.low.before, (g.st s).tick,
                      { g.fst s with cost := (g.fst s).cost + 1 }⟩)
                    (hg.ct.inv s).tick (mc.homeEq s)).1
              have : Width.w64.bits = 64 := rfl
              have := (mc.enumInfo s).sizeGe
              rw [mc.addrEq s hpos]
              omega),
          mc.addrEq s hpos])
      (by
        have hmem : (mc.fstP s).mem = (g.fst s).mem := (mc.pok.found s).fresh.mem
        rw [htw, hmem]
        simpa using
          readable_within
            (Inv.homeReadable (c :=
              ⟨pe.run s, g.low.scope, g.low.before, (g.st s).tick,
                { g.fst s with cost := (g.fst s).cost + 1 }⟩)
              (hg.ct.inv s).tick (mc.homeEq s))
            (start := 0) (len := Width.w64.bytes) (mc.enumInfo s).sizeGe)
  rwa [show
      BitVec.ofNat Width.w64.bits ((mc.fstP s).mem.readNat (mc.eh s).addr tagW.bytes) =
        BitVec.ofNat Width.w64.bits mc.me.tag
      by
      have hmem : (mc.fstP s).mem = (g.fst s).mem := (mc.pok.found s).fresh.mem
      rw [readNat_eq_bytesToNat, htw, hmem, (mc.enumInfo s).tagRead, Layout.bytesToNat_natBytes,
        Width.pow_bytes, Nat.mod_eq_of_lt (mc.enumInfo s).small]] at
    r

/-- Unpacked single-arm lowering and home-setup data for `matchEnum_arm_sameLeak`. This mixes data
and proof evidence. -/
private structure MatchArmState {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    (mc : MatchCtx g) where
  /-- allocator at arm entry -/
  m₀ : Alloc
  /-- allocator after home setup -/
  aHome : Alloc
  /-- allocator after payload copy -/
  aBind : Alloc
  /-- allocator after arm body -/
  aBody : Alloc
  /-- home assigned to the payload variable -/
  vhome : Home
  /-- home setup code -/
  hc : Flat.Stmt
  /-- payload destination -/
  hdH : Dest
  /-- payload copy code -/
  bindCode : Flat.Stmt
  /-- arm body code -/
  bodyCode : Flat.Stmt
  /-- paired Flat states at arm entry -/
  fstA : Side → Flat.State 64
  /-- paired Flat states after home setup -/
  fstH : Side → Flat.State 64
  /-- allocator grows from tag load to `m₀` -/
  growsArm : Alloc.Grows { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 } m₀
  /-- allocator grows across home setup -/
  growsHome : Alloc.Grows m₀ aHome
  /-- `aBody.dataMax` fits on each side -/
  fits : ∀ s, aBody.dataMax ≤ (pe.run s).dataBytes
  /-- `aBody.work` fits on each side -/
  work : ∀ s, aBody.work ≤ (pe.run s).work
  /-- payload copy lowering succeeds -/
  bindLow :
    copy .w64 mc.pty (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) hdH
        aHome =
      .ok (bindCode, aBind)
  /-- arm body lowering succeeds -/
  bodyLow :
    lowerExp (g.low.scope.push ⟨mc.pty, vhome, false⟩) mc.me.arm g.low.dest aBind =
      .ok (bodyCode, aBody)
  /-- arm entry state is fresh above the tag load on each side -/
  freshT :
    ∀ s,
      OnlyFresh { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 }
        { (mc.fstP s) with
          frame := (mc.fstP s).frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.me.tag) }
        (fstA s)
  /-- home setup evidence -/
  hp : HomePrep pe.toPairRuns g.low.scope m₀ aHome ⟨mc.pty, vhome, false⟩ hc hdH fstA fstH

/-- Derived allocator growth from entry to arm entry in `MatchArmState`. -/
private theorem MatchArmState.gM₀ {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    {mc : MatchCtx g} (as : MatchArmState mc) : Alloc.Grows g.low.before as.m₀ :=
  ((grows_resolvePlace' mc.rLow).trans (Alloc.Grows.bump _ 1)).trans as.growsArm

/-- Derived freshness of arm entry state above `g.low.before` in `MatchArmState`. -/
private theorem MatchArmState.freshA {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    {mc : MatchCtx g} (as : MatchArmState mc) (s : Side) :
    OnlyFresh g.low.before { g.fst s with cost := (g.fst s).cost + 1 } (as.fstA s) :=
  (((mc.pok.found s).fresh).trans
        (OnlyFresh.set (grows_resolvePlace' mc.rLow).slots (BitVec.ofNat 64 mc.me.tag))).trans
    ((as.freshT s).mono ((grows_resolvePlace' mc.rLow).trans (Alloc.Grows.bump _ 1)).slots)

/-- Single-side outcome of copying the enum payload into its fresh arm home. This is proof-only
evidence. -/
private structure MatchCopyOut {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    {mc : MatchCtx g} (as : MatchArmState mc) (s : Side) (fstB : Flat.State 64) : Prop where
  /-- payload copy reaches `fstB` -/
  reach : Reaches (pe.run s).flat as.bindCode (as.fstH s) fstB
  /-- extended invariant holds at `fstB` with pushed payload -/
  inv :
    Inv (pe.run s) (g.low.scope.push ⟨mc.pty, as.vhome, false⟩) as.aBind
      ((g.st s).tick.push mc.me.payload) fstB
  /-- outer untouched state is preserved -/
  keeps : Keeps (pe.run s) g.low.scope g.low.before none .none (g.fst s) fstB

/-- Base address slot `mc.a` is unchanged from `mc.fstP s` through `as.fstH s`. -/
private theorem matchArm_slotEq {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    {mc : MatchCtx g} (as : MatchArmState mc) (s : Side) :
    (as.fstH s).frame.slots mc.a = (mc.fstP s).frame.slots mc.a := by
  have haLt : mc.a < mc.m₁.nextSlot :=
    ((mc.pok.found .left).below mc.a (by simp [mc.locEq, locSlots])).1
  have ha_m0 : mc.a < as.m₀.nextSlot :=
    Nat.lt_of_lt_of_le haLt (Nat.le_trans (Nat.le_succ _) as.growsArm.slots)
  simpa [CtState.tick, CtState.withFresh,
    (as.freshT s).slots mc.a (Nat.lt_of_lt_of_le haLt (Nat.le_succ _)), Flat.Frame.set,
    Nat.ne_of_lt haLt] using (as.hp.fresh s).slots mc.a ha_m0

/-- `CopyReady` witness for copying an active enum payload into its fresh local home on side `s`. -/
private theorem matchEnum_copy_ready {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    {mc : MatchCtx g} (hg : g.Ok) (as : MatchArmState mc) (s : Side) :
    CopyReady (width := .w64) (homeIn (pe.run s) g.low.scope) as.aHome as.aHome (as.fstH s) mc.pty
      mc.me.payload (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64)))
      as.hdH := by
  have ctA := hg.ct.tick.ofFresh as.gM₀ as.freshA
  have haLt : mc.a < mc.m₁.nextSlot :=
    ((mc.pok.found .left).below mc.a (by simp [mc.locEq, locSlots])).1
  have ha_m0 := Nat.lt_of_lt_of_le haLt (Nat.le_trans (Nat.le_succ _) as.growsArm.slots)
  let readyH : StoreReady (pe.run s) g.low.scope as.aHome (g.st s).tick (as.fstH s) mc.pty as.hdH :=
    ⟨((as.hp.fresh s).inv (ctA.inv s)).realloc ((ctA.inv s).allocated.grow as.growsHome),
      (as.hp.lh s).dest,
      Nat.le_trans ((grows_copy' as.bindLow).trans (grows_lowerExp' as.bodyLow)).size (as.fits s)⟩
  have hpos : 0 < (Ty.enum mc.payloads mc.lin).size .w64 := by
    rw [← mc.tyEq s]
    have hge :=
      Layout.roundUp_ge Width.w64.bytes (Layout.maxAlign (mc.payloads.shapes .w64))
        (Layout.maxAlign_pos _)
    have hpi := (mc.enumInfo s).payIn
    simp only [Layout.payloadOffset] at hpi
    have : Width.w64.bytes = 8 := rfl
    omega
  have srcAt :
    BitVec.toNat (w := Width.w64.bits) ((as.fstH s).frame.slots mc.a) +
        (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64)) =
      (mc.eh s).addr + Layout.payloadOffset .w64 (mc.payloads.shapes .w64) := by
    have := congrArg (BitVec.toNat (w := Width.w64.bits)) (matchArm_slotEq as s)
    have := mc.addrEq s hpos
    omega
  have hmem : (as.fstH s).mem = (g.fst s).mem := (as.hp.fresh s).mem.trans (as.freshA s).mem
  refine
    ⟨Nat.le_refl _,
      ⟨mc.pb s, (mc.enumInfo s).penc, fun _ => by
        rw [srcAt]
        have :=
          (Inv.pathValue (c := ⟨pe.run s, g.low.scope, as.m₀, (g.st s).tick, as.fstA s⟩) (ctA.inv s)
              (mc.homeEq s)).1
        have := (mc.enumInfo s).payIn
        omega, by simpa [srcAt, hmem] using (mc.enumInfo s).payRd, by
        simpa [srcAt, hmem] using (mc.enumInfo s).payRead⟩,
      fun n hn => by
      simp only [srcSlots, List.mem_singleton] at hn
      rw [hn]
      exact Nat.lt_of_lt_of_le ha_m0 as.growsHome.slots, (as.hp.lh s).dest.reads,
      (as.hp.lh s).dest.fits, fun _ _ h' pos => DestOk.room (by rwa [h'] at readyH) pos,
      ⟨nofun, nofun, fun _ _ _ ha hhd heq => by
        cases ha
        have := (as.hp.lh s).slotsAbove mc.a (by simp [heq, hhd, destSlots])
        omega⟩,
      fun _a _o _b _p hs hd' => by
      cases hs
      rw [srcAt]
      have hdest := (as.hp.lh s).dest
      rw [hd'] at hdest
      have hpay := (mc.enumInfo s).payIn
      rw [Ty.encodeIn_length .w64 (homeIn (pe.run s) g.low.scope) _ _ _
          (mc.enumInfo s).penc] at hpay
      exact
        (hdest.freshApart (mc.homeEq s) (y :=
              (mc.eh s).addr + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))
              ⟨Nat.le_add_right _ _, by
                rw [Nat.add_assoc]
                exact Nat.add_le_add_left hpay (mc.eh s).addr⟩).imp_right
          .inl⟩

/-- Copying the active enum payload into a fresh local home pushes it onto `Inv` on side `s`. -/
private theorem matchEnum_copy_payload {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    {mc : MatchCtx g} (hg : g.Ok) (as : MatchArmState mc) (s : Side) :
    ∃ fstB, MatchCopyOut as s fstB := by
  have ctA := hg.ct.tick.ofFresh as.gM₀ as.freshA
  have gBind := grows_copy' as.bindLow
  have gBody := grows_lowerExp' as.bodyLow
  let readyH : StoreReady (pe.run s) g.low.scope as.aHome (g.st s).tick (as.fstH s) mc.pty as.hdH :=
    ⟨((as.hp.fresh s).inv (ctA.inv s)).realloc ((ctA.inv s).allocated.grow as.growsHome),
      (as.hp.lh s).dest, Nat.le_trans (gBind.trans gBody).size (as.fits s)⟩
  obtain ⟨fstB, ch, hcs⟩ :=
    copy_stored (ctx := (pe.run s).flat) (matchEnum_copy_ready hg as s) as.bindLow
  have unitImp : mc.pty = .unit → mc.me.payload = .unit := fun h' => by
    have hp := (mc.enumInfo s).penc
    rw [h'] at hp
    cases hpay : mc.me.payload <;> simp [hpay, Ty.encodeIn] at hp
    rfl
  obtain ⟨kB, invB, holdsB⟩ := stored_fresh readyH hcs.2.2
  have hcb : fstB.cost + ch ≤ ((pe.run s).work + 1) * (g.st s).tick.steps := by
    rw [hcs.2.2.cost, (as.hp.fresh s).cost, (as.freshA s).cost]
    have hcost : ch ≤ (pe.run s).work := by
      have := hcs.1
      have := gBody.work
      have := as.work s
      omega
    simpa [Core.State.tick] using charge_le (hg.run s).before.inv.cost hcost
  have hsound :
    Borrow.NoAlias.Visit.sound .w64 ⟨mc.me.arm, (g.st s).tick.push mc.me.payload⟩ = true :=
    ((hg.run s).before.sound _
        (by
          rw [Borrow.NoAlias.visits.eq_def]
          exact
            List.mem_cons_of_mem _
              (by
                simp [hg.width s, mc.me.resolve s, mc.me.get s, (armAt_some mc.me.hat).visit,
                  visits_self]))).1
  exact
    ⟨{ fstB with cost := fstB.cost + ch }, hcs.2.1,
      Inv.push (c :=
        ⟨pe.run s, g.low.scope, g.low.before, (g.st s).tick, { fstB with cost := fstB.cost + ch }⟩)
        (p := ⟨as.aBind, ⟨mc.pty, as.vhome, false⟩, mc.me.payload⟩)
        ((invB.realloc (hg.run s).before.inv.allocated).withCost (cost := fstB.cost + ch) hcb)
        ⟨((as.hp.lh s).fresh as.aBind gBind (Nat.le_trans gBody.size (as.fits s))).mono as.gM₀,
          (as.hp.lh s).holds _ _ _ (kB.reads (as.hp.lh s).dest) unitImp holdsB,
          ((Bool.and_eq_true _ _).mp hsound).1⟩,
      Keeps.then (env := ⟨pe.run s, g.low.scope, g.low.before⟩)
        (Keeps.then (env := ⟨pe.run s, g.low.scope, g.low.before⟩) Keeps.tick
          ((as.freshA s).trans ((as.hp.fresh s).mono as.gM₀.slots)).keeps)
        (Keeps.fromFresh (k :=
          ⟨⟨pe.run s, g.low.scope, g.low.before⟩, as.hdH, as.fstH s,
            { fstB with cost := fstB.cost + ch }, as.aHome, some mc.pty⟩)
          ⟨kB.slots, kB.bytes⟩ (as.gM₀.trans as.growsHome)
          (fun n hn => Nat.le_trans as.gM₀.slots ((as.hp.lh s).slotsAbove n hn))
          fun _ cell ht hc sp hsp pos => by
          dsimp only at ht
          cases ht
          have := (as.hp.lh s).bytesAbove cell (by simpa [destCell] using hc) sp hsp pos
          have := as.gM₀.top
          dsimp only
          omega)⟩

/-- Payload-bind and body execution stage of `matchEnum_arm_sameLeak` after home setup. -/
private theorem matchEnum_arm_bind {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    {mc : MatchCtx g} (hg : g.Ok) (as : MatchArmState mc) :
    RefAgree g.cells (mc.me.outArm .left).state.pop (mc.me.outArm .right).state.pop ∧
      SameLeak pe.lctx (seqs [as.bindCode, as.bodyCode]) as.fstH := by
  have ctA := hg.ct.tick.ofFresh as.gM₀ as.freshA
  have haLt : mc.a < mc.m₁.nextSlot :=
    ((mc.pok.found .left).below mc.a (by simp [mc.locEq, locSlots])).1
  have ha_m0 := Nat.lt_of_lt_of_le haLt (Nat.le_trans (Nat.le_succ _) as.growsArm.slots)
  obtain ⟨fstB, hcopy⟩ := Side.choose fun s => matchEnum_copy_payload hg as s
  have hdaH :=
    (as.hp.fresh .left).dataAddr.trans (ctA.dataAddrEq.trans (as.hp.fresh .right).dataAddr.symm)
  have hsfBind :=
    safe_copy (pub := (SlotSet.ofSlot mc.a).or (.ofDest as.hdH))
      ⟨fun k hk =>
        hk.elim
          (fun h' => by
            subst h'
            exact Nat.lt_of_lt_of_le ha_m0 as.growsHome.slots)
          (as.hp.hdA.bounded k),
        fun _ _ hs => by
        cases hs
        simp, fun _ _ hdp => by simp [hdp], fun _ _ g' hs hdp => by
        obtain ⟨h1, _⟩ := Src.mem.inj hs
        have := (as.hp.lh .left).slotsAbove g' (by simp [hdp, destSlots])
        omega⟩
      as.bindLow
  have slBind :=
    (hsfBind.reaches
        ((FrameAgree.ofSlot hdaH
              ((matchArm_slotEq as .left).trans
                ((mc.pok.memEq mc.a mc.o mc.locEq).trans (matchArm_slotEq as .right).symm))).or
          (as.hp.hdA.frameAgree hdaH))
        fun s => hg.ct.reach s (hcopy s).reach).1
  have ar := armAt_some mc.me.hat
  obtain ⟨_, typedArm, same⟩ := armsTy_at mc.armsTyped mc.me.hat mc.payloadTy
  obtain ⟨_, br⟩ := mc.armsBorrowed
  obtain ⟨_, borrowArm⟩ :=
    borrowArms_at_ok
      ⟨g.chk.ctx, g.chk.loans, g.chk.liveAfter, mc.payloads, arms, mc.me.tag, mc.me.arm, mc.pty⟩ br
      mc.me.hat mc.payloadTy
  obtain ⟨hrefEnd, slBody⟩ :=
    runPushedBody (cell := ⟨.leaf false, false⟩) (nv := ⟨mc.pty, as.vhome, false⟩) (binder :=
      .payload) (loans := g.chk.loans) hg (sameLeakArmsHyp_at mc.ihArms mc.me.hat)
      ⟨fun s =>
        ((as.hp.lh s).fresh as.aBind (grows_copy' as.bindLow)
              (Nat.le_trans (grows_lowerExp' as.bodyLow).size (as.fits s))).mono
          as.gM₀,
        fun s => (hcopy s).keeps, fun s => (hcopy s).inv,
        LabelSound.Rel.push_free (p := ⟨.leaf false, mc.me.payload, mc.me.payload⟩) hg.ct.rel.tick
          ⟨mc.refFree, mc.refFree, ValAgree.refl (.leaf false) _⟩,
        refAgree_push_nonref hg.ct.tick.refAgree, as.fits, as.work, rfl, as.bodyLow, typedArm, same,
        ⟨_, borrowArm⟩,
        ⟨fun _ m => by simpa [callSites] using ar.calls _ m, fun _ m => by
          simpa [externSites] using ar.externs _ m, fun _ m => by
          simpa [syscallSites] using ar.syscalls _ m⟩,
        mc.me.evalA, fun s _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact
          List.mem_cons_of_mem _ (by simp [hg.width s, mc.me.resolve s, mc.me.get s, ar.visit, mv]),
        mc.armChk, mc.armLowOk⟩
  exact ⟨hrefEnd, SameLeak.seq_normal ⟨fun s => hg.ct.reach s (hcopy s).reach, slBind⟩ slBody⟩

/-- Proof-only arm-entry lowering and freshness premises for `matchEnum_arm_sameLeak`. -/
private structure MatchArmStep {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    (mc : MatchCtx g) (m₀ m₀' : Alloc) (armCode : Flat.Stmt) (fstA : Side → Flat.State 64) :
    Prop where
  /-- lowering the single selected arm succeeds -/
  low :
    lowerArms g.low.scope mc.payloads (.cons mc.me.arm .nil) mc.me.tag (.slot mc.m₁.nextSlot)
        (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) g.low.dest m₀ =
      .ok (armCode, m₀')
  /-- allocator grows from the tag-load slot into `m₀` -/
  growsBefore : Alloc.Grows { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 } m₀
  /-- allocator grows from `m₀'` into `g.low.after` -/
  growsAfter : Alloc.Grows m₀' g.low.after
  /-- arm entry state is fresh above the tag load on each side -/
  freshT :
    ∀ s,
      OnlyFresh { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 }
        { (mc.fstP s) with
          frame := (mc.fstP s).frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.me.tag) }
        (fstA s)

/-- A single selected `matchEnum` arm after tag dispatch preserves `RefAgree` and `SameLeak`. -/
private theorem matchEnum_arm_sameLeak {pe scrut arms m₀ m₀' armCode fstA}
    {g : ExpCtx pe (.matchEnum scrut arms)} (hg : g.Ok) (mc : MatchCtx g)
    (step : MatchArmStep mc m₀ m₀' armCode fstA) :
    RefAgree g.cells (mc.me.outArm .left).state.pop (mc.me.outArm .right).state.pop ∧
      SameLeak pe.lctx armCode fstA := by
  obtain ⟨_, _, hpty⟩ := mBind_ok (by simpa only [lowerArms_cons, mc.payloadTy] using step.low)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hpty.1
  obtain ⟨_, _, hwithin⟩ := mBind_ok hpty.2
  obtain ⟨hcodeA, htopA⟩ := M.pure_ok.1 hwithin.2
  obtain ⟨_, inner, hwithin_top⟩ := withinScope_ok hwithin.1
  obtain ⟨vhome, aFor, homeOk⟩ := mBind_ok inner
  obtain ⟨rh, aHome, destOk⟩ := mBind_ok homeOk.2
  obtain ⟨bindCode, aBind, bindOk⟩ := mBind_ok destOk.2
  obtain ⟨bodyCode, aBody, bodyOk⟩ := mBind_ok bindOk.2
  obtain ⟨codeEq, haBody⟩ := M.pure_ok.1 bodyOk.2
  have gM := (grows_resolvePlace' mc.rLow).trans (Alloc.Grows.bump _ 1)
  have gHome := (grows_homeFor' homeOk.1).trans (grows_homeDest' destOk.1)
  have bindOk64 :
    copy .w64 mc.pty (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) rh.2
        aHome =
      .ok (bindCode, aBind) := by
    have hb := bindOk.1
    rwa [(hg.ct.inv .left).scopeWidth] at hb
  have freshA : ∀ s, OnlyFresh g.low.before { g.fst s with cost := (g.fst s).cost + 1 } (fstA s) :=
    fun s =>
    (((mc.pok.found s).fresh).trans
          (OnlyFresh.set (grows_resolvePlace' mc.rLow).slots (BitVec.ofNat 64 mc.me.tag))).trans
      ((step.freshT s).mono gM.slots)
  have fits : ∀ s, aBody.dataMax ≤ (pe.run s).dataBytes := fun s => by
    simpa [haBody, ← htopA, hwithin_top] using
      Nat.le_trans step.growsAfter.size (hg.run s).before.fits
  have work : ∀ s, aBody.work ≤ (pe.run s).work := fun s => by
    simpa [haBody, ← htopA, hwithin_top] using
      Nat.le_trans step.growsAfter.work (hg.run s).before.workFits
  obtain ⟨fstH, hp⟩ :=
    homeShape_sameLeak (nv := ⟨mc.pty, vhome, false⟩)
      (hg.ct.tick.ofFresh (gM.trans step.growsBefore) freshA)
      (homeShape ⟨g.low.scope.width, mc.pty, m₀, aFor, aHome, vhome, rh.1, rh.2⟩ homeOk.1 destOk.1)
      fun s => Nat.le_trans ((grows_copy' bindOk64).trans (grows_lowerExp' bodyOk.1)).size (fits s)
  obtain ⟨hrefEnd, slRest⟩ :=
    matchEnum_arm_bind hg
      ⟨m₀, aHome, aBind, aBody, vhome, rh.1, rh.2, bindCode, bodyCode, fstA, fstH, step.growsBefore,
        gHome, fits, work, bindOk64, bodyOk.1, step.freshT, hp⟩
  rw [← hcodeA, ← codeEq]
  exact ⟨hrefEnd, SameLeak.seq_normal hp.step slRest⟩

/-- Extracts the shared enum value, selected arm, and public scrutinee checks for `matchEnum`. -/
private theorem matchEnum_eval_eq {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    (hg : g.Ok) : Nonempty (MatchEvalOut g) := by
  obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  obtain ⟨oa, hoa', _⟩ := exBind_ok hchk
  have ev₁ := (hg.run .left).eval
  have ev₂ := (hg.run .right).eval
  simp only [Exp.eval, hg.width .left, hg.width .right] at ev₁ ev₂
  cases hres₁ : scrut.resolve .w64 (g.st .left) <;> simp [hres₁] at ev₁
  rename_i path
  have hres₂ : scrut.resolve .w64 (g.st .right) = some path := by
    rw [←
      Rel.resolve_eq (pc := ⟨.w64, scrut, pl⟩) hg.ct.rel
        ⟨hpl, LabelTree.not_allSecret_of_not_isSecret hns.1, hns.2⟩,
      hres₁]
  cases hget₁ : (g.st .left).get path <;> simp [hget₁] at ev₁
  rename_i v₁
  cases v₁ <;> simp only [reduceCtorEq, Option.map_eq_some_iff] at ev₁
  rename_i tag payload
  obtain ⟨outArm₁, evalArms₁, hout₁⟩ := ev₁
  obtain ⟨_, hli⟩ := hg.ct.rel.holds₁.resolve (q := ⟨.w64, scrut, pl, path⟩) ⟨hpl, hres₁⟩
  have hget₂ := matchEnum_get_eq hg.ct.rel hli hns.1 hget₁
  simp only [hres₂, hget₂, Option.map_eq_some_iff] at ev₂
  obtain ⟨outArm₂, evalArms₂, hout₂⟩ := ev₂
  obtain ⟨arm, hat, evalA₁⟩ := evalArm_some evalArms₁
  exact
    ⟨⟨path, tag, payload, arm, Side.pair outArm₁ outArm₂, pl, oa, hpl, hns.2, unbind_ok hoa',
        Side.both hres₁ hres₂, Side.both hget₁ hget₂, hat,
        Side.both evalA₁ (by rwa [← (armAt_some hat).eval]), Side.both hout₁ hout₂⟩⟩

/-- Loads the enum tag and dispatches through `arms_sameLeak` from an unpacked `MatchCtx`. -/
private theorem matchEnum_dispatch {pe scrut arms tagW chain}
    {g : ExpCtx pe (.matchEnum scrut arms)} (hg : g.Ok) (mc : MatchCtx g)
    (tagBytes : Flat.Width.bytes tagW = Width.w64.bytes)
    (hchain :
      lowerArms g.low.scope mc.payloads arms 0 (.slot mc.m₁.nextSlot)
          (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) g.low.dest
          { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 } =
        .ok (chain, g.low.after)) :
    RefAgree g.cells (g.out .left).state (g.out .right).state ∧
      SameLeak pe.lctx (seqs [mc.r.code, .load mc.m₁.nextSlot tagW (.slot mc.a) mc.o, chain])
        fun s => { g.fst s with cost := (g.fst s).cost + 1 } := by
  have rL := fun s => hg.ct.reach s (matchEnum_load_tag hg mc s tagBytes)
  have slL :=
    ((SafeFlatBr.load (pub := .ofSlot mc.a) (brs := noBr) (by simp)).reaches
        (FrameAgree.ofSlot
          (((mc.pok.found .left).fresh.dataAddr).trans
            (hg.ct.dataAddrEq.trans (mc.pok.found .right).fresh.dataAddr.symm))
          (mc.pok.memEq mc.a mc.o mc.locEq))
        rL).1
  obtain ⟨href, slChain⟩ :=
    arms_sameLeak (P :=
      RefAgree g.cells (mc.me.outArm .left).state.pop (mc.me.outArm .right).state.pop) (fst :=
      fun s =>
      { mc.fstP s with frame := (mc.fstP s).frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.me.tag) })
      arms
      ⟨hchain, fun _ =>
        ⟨by decide, by simp only [Flat.Operand.eval, Flat.Frame.set, ↓reduceIte], fun _ hj => by
          cases hj
          exact Nat.lt_succ_self _, (mc.enumInfo .left).small, by simp⟩,
        Nat.zero_le _, by simp [mc.me.hat]⟩
      fun arm₀ m₀ m₀' armCode fstA hat₀ lowA g₀ g₁' freshT => by
      simp only [Nat.sub_zero, mc.me.hat, Option.some.injEq] at hat₀
      subst hat₀
      exact matchEnum_arm_sameLeak hg mc ⟨lowA, g₀, g₁', freshT⟩
  exact
    ⟨by
      rw [← mc.me.popEq .left, ← mc.me.popEq .right]
      exact href,
      SameLeak.seq_normal (mc.pok.step hg.ct.tick) (SameLeak.seq_normal ⟨rL, slL⟩ slChain)⟩

/-- Paired enum home, payload type, payload bytes, and `EnumAtInfo` for `matchEnum_sameLeak`. This
mixes data and proof evidence. -/
private structure MatchEnumInfo {pe scrut arms} (g : ExpCtx pe (.matchEnum scrut arms))
    (me : MatchEvalOut g) (payloads : TyList) (lin : Bool) (a o : Nat)
    (fstP : Side → Flat.State 64) where
  /-- enum memory home on each side -/
  eh : Side → PathHome
  /-- active payload type -/
  pty : Ty
  /-- encoded payload bytes on each side -/
  pb : Side → List UInt8
  /-- `homeIn` maps `me.path` to `eh s` on each side -/
  homeEq : ∀ s, homeIn (pe.run s) g.low.scope me.path = some (eh s)
  /-- `eh s` holds the enum type on each side -/
  tyEq : ∀ s, (eh s).ty = .enum payloads lin
  /-- when the enum is non-empty, `fstP.frame.slots a + o = (eh s).addr` -/
  addrEq :
    ∀ s, 0 < (Ty.enum payloads lin).size .w64 → ((fstP s).frame.slots a).toNat + o = (eh s).addr
  /-- `EnumAtInfo` on each side -/
  enumInfo :
    ∀ s,
      EnumAtInfo (pe.run s) g.low.scope { g.fst s with cost := (g.fst s).cost + 1 } (eh s) payloads
        me.tag me.payload pty (pb s)

/-- Extracts the paired `MatchEnumInfo` for a resolved `matchEnum` scrutinee. -/
private theorem matchEnum_enum_info {pe scrut arms rcode payloads lin a o m₁ fstP}
    {g : ExpCtx pe (.matchEnum scrut arms)} (hg : g.Ok) (me : MatchEvalOut g)
    (pok :
      PlaceOk g.ctState.tick
        ⟨g.chk.ctx, scrut, ⟨rcode, .mem a o, .enum payloads lin⟩, m₁, .enum payloads lin, me.path⟩
        fstP) :
    Nonempty (MatchEnumInfo g me payloads lin a o fstP) := by
  obtain ⟨eh, hHome⟩ :=
    Side.choose (P := fun s h =>
      homeIn (pe.run s) g.low.scope me.path = some h ∧
        h.ty = .enum payloads lin ∧
        (0 < (Ty.enum payloads lin).size .w64 → ((fstP s).frame.slots a).toNat + o = h.addr))
      fun s =>
      let ⟨h, hh, heh⟩ := (pok.found s).at_
      ⟨h, hh, heh.1, heh.2.1⟩
  obtain ⟨pty, pb₁, eo₁⟩ :=
    Inv.enumAtInfo
      ⟨g.low.before, (g.st .left).tick, { g.fst .left with cost := (g.fst .left).cost + 1 },
        me.path, eh .left, payloads, lin, me.tag, me.payload⟩
      ⟨(hg.ct.inv .left).tick, (hHome .left).1, (hHome .left).2.1, me.get .left⟩
  obtain ⟨_, pb₂, eo₂⟩ :=
    Inv.enumAtInfo
      ⟨g.low.before, (g.st .right).tick, { g.fst .right with cost := (g.fst .right).cost + 1 },
        me.path, eh .right, payloads, lin, me.tag, me.payload⟩
      ⟨(hg.ct.inv .right).tick, (hHome .right).1, (hHome .right).2.1, me.get .right⟩
  have hk₂ := eo₂.getTy
  rw [eo₁.getTy, Option.some.injEq] at hk₂
  subst hk₂
  exact
    ⟨⟨eh, pty, Side.pair pb₁ pb₂, fun s => (hHome s).1, fun s => (hHome s).2.1, fun s =>
        (hHome s).2.2, Side.both eo₁ eo₂⟩⟩

/-- Enum pattern matching `.matchEnum scrut arms` preserves `RefAgree` and `SameLeak`. -/
private theorem matchEnum_sameLeak {pe : PairEnv} {scrut : Core.Place} {arms : ExpList}
    (ihArms : SameLeakArmsHyp pe arms) : SameLeakHyp pe (.matchEnum scrut arms) := fun g hg => by
  obtain ⟨r, m₁, rOk⟩ :=
    mBind_ok (by simpa only [lowerExp_matchEnum] using (hg.run .left).before.lowered)
  obtain ⟨_, typedP, armsTyOk⟩ :=
    exBind_ok (by simpa only [Check.typeOf] using (hg.run .left).before.typed)
  obtain ⟨_, hb⟩ := (hg.run .left).before.borrowed
  obtain ⟨_, -, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, typedP', borrowedArms⟩ := exBind_ok hb1
  rw [typedP', Except.ok.injEq] at typedP
  subst typedP
  obtain ⟨me⟩ := matchEnum_eval_eq hg
  have hrty := resolvePlace_ty (hg.run .left).before.agrees scrut rOk.1 typedP'
  obtain ⟨fstP, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨g.chk.ctx, scrut, r, m₁, r.ty, me.path⟩) scrut hg.ct.tick
      ⟨⟨(hg.run .left).before.agrees, rOk.1, by rwa [hrty],
          (Core.Place.resolve_addSteps .w64 (g.st .left) 1 scrut).trans (me.resolve .left)⟩,
        rfl, viewPlace_of_placeLabel' me.hpl, me.pubIdx⟩
  have rest := rOk.2
  rcases r with ⟨rcode, loc, rty⟩
  simp only at hrty rest pok armsTyOk borrowedArms
  subst hrty
  cases rty <;> cases loc <;> try exact (M.refuse_ok.1 rest).elim
  rename_i payloads lin a o
  obtain ⟨tagW, _, tagOk⟩ := mBind_ok (freshSlot_bind_ok rest)
  obtain ⟨chain, _, chainOk⟩ := mBind_ok tagOk.2
  obtain ⟨hcode, haC⟩ := M.pure_ok.1 chainOk.2
  obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk.1
  rw [(hg.ct.inv .left).scopeWidth] at chainOk tagBytes
  obtain ⟨ei⟩ := matchEnum_enum_info hg me pok
  obtain ⟨oArm, hoArm⟩ := ctCheckArms_at me.hoa me.hat
  let mc : MatchCtx g :=
    ⟨me, payloads, lin, a, o, ei.pty, oArm, ⟨rcode, .mem a o, .enum payloads lin⟩, m₁, fstP, ei.eh,
      ei.pb, ihArms, (ei.enumInfo .left).getTy, by
      simpa [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] using
        hg.ct.rel.holds₁.get_free (pr := ⟨me.path, me.pl.tree, .enum me.tag me.payload⟩)
          (hg.ct.rel.holds₁.resolve (q := ⟨.w64, scrut, me.pl, me.path⟩) ⟨me.hpl, me.resolve .left⟩)
          (me.get .left),
      armsTyOk, ⟨_, borrowedArms⟩, hoArm,
      ctLowerOkArms_at (by simpa only [ctLowerOk] using hg.hlow) me.hat, rOk.1, rfl, pok, ei.homeEq,
      ei.tyEq, ei.addrEq, ei.enumInfo⟩
  have hdisp := matchEnum_dispatch hg mc tagBytes (by simpa only [← haC] using chainOk.1)
  exact
    ⟨hdisp.1, by
      rw [← hcode]
      exact SameLeak.tick_seq hdisp.2⟩

/-! ## Loops using `Lower.Sim.LoopRun` -/

/-- Lowering `.loop` succeeds with a `LoopCode` satisfying `LoopCode.Ok`. -/
private theorem loop_lowered_ok {low : Lowered} {ty lo hi limit body}
    (hnw : ¬(low.scope.width.bytes < ty.bytes low.scope.width))
    (hlow :
      lowerExp low.scope (.loop ty lo hi limit body) low.dest low.before =
        .ok (low.code, low.after)) :
    ∃ c : LoopCode, c.Ok low.scope ty lo hi body low := by
  obtain ⟨rlo, afterLo, loOk⟩ :=
    mBind_ok (by simpa only [lowerExp_loop, hnw, ↓reduceIte] using hlow)
  rcases rlo with ⟨loCode, loOp⟩
  obtain ⟨rhi, afterHi, hiOk⟩ := mBind_ok loOk.2
  rcases rhi with ⟨hiCode, hiOp⟩
  have h3 := freshSlot_bind_ok (freshSlot_bind_ok (freshSlot_bind_ok hiOk.2))
  obtain ⟨_, inner, after⟩ := withinScope_ok h3
  cases hb : borrowsAt 0 body with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at inner
    obtain ⟨innerCode, _, innerOk⟩ := mBind_ok (mPure_bind_ok inner)
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 innerOk.2
    exact
      ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk.1, hiOk.1,
        by simp [CounterHome, LoopCode.afterSlots, hb], innerOk.1, after, codeEq.symm⟩
  | true =>
    simp only [hb, ↓reduceIte] at inner
    obtain ⟨off, _, offOk⟩ := mBind_ok inner
    obtain ⟨w, _, wOk⟩ := mBind_ok (freshSlot_bind_ok offOk.2)
    obtain ⟨innerCode, _, innerOk⟩ := mBind_ok (mPure_bind_ok wOk.2)
    obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 innerOk.2
    obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk.1
    exact
      ⟨⟨loCode, loOp, afterLo, hiCode, hiOp, afterHi, _, _, _, innerCode, _⟩, hnw, loOk.1, hiOk.1,
        by
        simp only [CounterHome, hb, ite_true]
        exact ⟨⟨off, _, _, w, offOk.1, rfl, rfl, wBytes, rfl, rfl⟩⟩, innerOk.1, after, codeEq.symm⟩

/-- Shared paired loop context built on `ExpCtx` and two `Lower.Sim.LoopRun`s. This mixes data and
proof evidence. -/
private structure LoopCtx {pe ty lo hi limit body} (g : ExpCtx pe (.loop ty lo hi limit body)) where
  /-- enclosing `ExpCtx.Ok` bundle -/
  gOk : g.Ok
  /-- lowered loop pieces -/
  c : LoopCode
  /-- evaluated upper bound -/
  upper : Nat
  /-- checked type of the loop body -/
  tyBody : Option Ty
  /-- constant-time label check output for the body -/
  oB : Out
  /-- `LoopRun.Ok` bundle on each side -/
  ok : ∀ s, (LoopRun.mk (pe.run s) g.low g.chk c ty lo hi limit body (g.fst s) (g.out s) upper).Ok
  /-- induction hypothesis for the loop body -/
  ihBody : SameLeakHyp pe body
  /-- body typing evidence -/
  typedBody : Check.typeOf ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) body = .ok tyBody
  /-- body constant-time label check -/
  hoB :
    LabelCheck.ctCheck ⟨(pe.lctx .left).labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false
        body =
      .ok oB
  /-- body constant-time lowering check -/
  hlowB :
    ctLowerOk ⟨(pe.lctx .left).labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false body =
      true

/-- `LoopRun` on side `s` extracted from `LoopCtx`. -/
private abbrev LoopCtx.lr {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (s : Side) : LoopRun .w64 :=
  ⟨pe.run s, g.low, g.chk, lc.c, ty, lo, hi, limit, body, g.fst s, g.out s, lc.upper⟩

/-- Proof-only loop-head invariant at remaining iteration count `k`. -/
private structure LoopHeadOk {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (k idx : Nat) (st : Side → Core.State) (f : Side → Flat.State 64) : Prop where
  /-- remaining iterations equal `k` -/
  rem : lc.upper - idx = k
  /-- `LoopRun.Head` invariant on each side -/
  head : ∀ s, (lc.lr s).Head idx (st s) (f s)
  /-- Core states satisfy `LabelSound.Rel` -/
  rel : LabelSound.Rel ⟨(pe.lctx .left).labels, g.cells⟩ (st .left) (st .right)
  /-- reference cells agree at the loop head -/
  href : RefAgree g.cells (st .left) (st .right)
  /-- remaining visits on each side are well-typed -/
  typ :
    ∀ s,
      ∀ x ∈ Borrow.NoAlias.visitIterate (lc.lr s).visitStep (lc.lr s).step k idx (st s),
        TypeSound.Typed (pe.run s).core x

/-- Evaluates the loop comparison `counter < bound` uniformly on both sides into slot `test`. -/
private theorem loop_test_step {pe ty lo hi limit body k idx st f rest v}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g} (hok : LoopHeadOk lc k idx st f)
    (hv : Flat.BinOp.eval .ult (BitVec.ofNat 64 idx) (BitVec.ofNat 64 lc.upper) = v)
    (hrest : SameLeak pe.lctx rest fun s => { f s with frame := (f s).frame.set lc.c.test v }) :
    SameLeak pe.lctx (.seq (.bin lc.c.test .ult (.slot lc.c.counter) (.slot lc.c.bound)) rest)
      f := by
  refine SameLeak.bin_nvl_seq rfl ?_
  have hfn :
    (fun s =>
        { f s with
          frame :=
            (f s).frame.set lc.c.test
              (Flat.BinOp.eval .ult (Flat.Operand.eval (f s).frame (.slot lc.c.counter))
                (Flat.Operand.eval (f s).frame (.slot lc.c.bound))) }) =
      fun s => { f s with frame := (f s).frame.set lc.c.test v } := by
    funext s
    have hc : (f s).frame.slots lc.c.counter = BitVec.ofNat 64 idx := (hok.head s).counter
    have hb : (f s).frame.slots lc.c.bound = BitVec.ofNat 64 lc.upper := (hok.head s).bound
    simp only [Flat.Operand.eval, hc, hb, hv]
  rwa [hfn]

/-- When zero iterations remain, a loop iteration immediately exits via `br 1` with equal
leakage traces. -/
private theorem loop_iter_exit {pe ty lo hi limit body idx st f}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g} (hok : LoopHeadOk lc 0 idx st f) :
    SameLeak pe.lctx (.loop lc.c.iteration) f := by
  have hc : ∀ s, (f s).frame.slots lc.c.counter = BitVec.ofNat 64 idx := fun s =>
    (hok.head s).counter
  have hb : ∀ s, (f s).frame.slots lc.c.bound = BitVec.ofNat 64 lc.upper := fun s =>
    (hok.head s).bound
  have hs : idx < 2 ^ 64 := (hok.head .left).small
  have hu : lc.upper < 2 ^ 64 := (lc.ok .left).upper
  have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 idx) (BitVec.ofNat 64 lc.upper) = 0#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hu,
      Nat.not_lt.2 (Nat.sub_eq_zero_iff_le.1 hok.rem)]
  refine
    SameLeak.loop_stop
      (fun s =>
        ⟨4, by
          simp only [LoopCode.iteration, seqs, Flat.exec, Flat.execSimple, Flat.Operand.eval, hc s,
            hb s, hult, Flat.Frame.set, ↓reduceIte, IsLoopStop]
          exact .inr (.inl ⟨0, _, rfl⟩)⟩)
      (loop_test_step hok hult
        (SameLeak.seq_stop
          (fun _ =>
            ⟨2, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.Frame.set, IsSeqStop]⟩)
          (SameLeak.ite_false (fun _ => by simp [Flat.Operand.eval, Flat.Frame.set])
            ⟨fun _ => 1, rfl, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple]⟩)))

/-- Proof-only single-side iteration entry and body execution evidence for loop step helpers. -/
private structure LoopStepIn {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (s : Side) (idx : Nat) (st : Side → Core.State) (f : Side → Flat.State 64)
    (fstS : Flat.State 64) (fB : Nat) (sig : Signal) (stB : Core.State) : Prop where
  /-- `LoopRun.Entered` invariant after storing the counter -/
  entered : (lc.lr s).Entered idx (st s) fstS
  /-- counter store reaches `fstS` -/
  storeReach :
    Reaches (pe.run s).flat lc.c.store { f s with frame := (f s).frame.set lc.c.test 1 } fstS
  /-- Core loop body evaluates to `⟨sig, stB⟩` -/
  evalBody : body.eval (pe.run s).core ((st s).push (.scalar ty idx)) = some ⟨sig, stB⟩
  /-- Flat `Finish` evidence for the loop body -/
  finBody :
    Finish (pe.run s) (lc.lr s).bodyScope lc.c.inBody lc.tyBody .none fstS ⟨sig, stB⟩
      (Flat.exec (pe.run s).flat fB lc.c.inner fstS)

/-- Single-side continuing outcome of one loop iteration. This is proof-only evidence. -/
private structure LoopContSideOut (lr : LoopRun .w64) (ctx : Flat.Ctx 64) (idx : Nat)
    (stB : Core.State) (f fstS fstB : Flat.State 64) : Prop where
  /-- inner block reaches `fstB` -/
  reach : Reaches ctx (.block lr.code.inner) fstS fstB
  /-- full iteration branches to loop head with incremented counter -/
  branch :
    ∃ fe,
      Flat.exec ctx fe lr.code.iteration f =
        .branch 0
          { fstB with
            frame := fstB.frame.set lr.code.counter (BitVec.ofNat Width.w64.bits (idx + 1)) }
  /-- next-iteration `LoopRun.Head` holds -/
  nextHead :
    lr.Head (idx + 1) stB.pop
      { fstB with frame := fstB.frame.set lr.code.counter (BitVec.ofNat Width.w64.bits (idx + 1)) }

/-- Extracts `Reaches` and `LoopBodyOut` across the inner block of a continuing loop iteration. -/
private theorem loop_step_cont_inner {pe ty lo hi limit body idx st f fstS stB fB sig s}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g}
    (hs : LoopStepIn lc s idx st f fstS fB sig stB) (hcont : sig = .cont ∨ ∃ v, sig = .normal v) :
    ∃ m,
      Reaches (pe.run s).flat (.block lc.c.inner) fstS m ∧
        LoopBodyOut (lc.lr s) lc.tyBody stB fstS m := by
  have fin := hs.finBody
  cases h' : Flat.exec (pe.run s).flat fB lc.c.inner fstS with
  | normal m =>
    rcases hcont with hsig | ⟨_, hsig⟩
    · simp [h', hsig, Finish] at fin
    rw [h', hsig] at fin
    obtain ⟨hk, _, hinv⟩ := fin
    exact ⟨m, ⟨fB + 1, by simp [Flat.exec, h']⟩, hk, hinv.1⟩
  | branch d m =>
    rcases hcont with hsig | ⟨_, hsig⟩
    · rw [h', hsig] at fin
      rcases fin.2.1 with ⟨hbad, _⟩ | ⟨_, rfl⟩
      · cases hbad
      exact ⟨m, ⟨fB + 1, by simp [Flat.exec, h']⟩, fin.1, fin.2.2⟩
    · simp [h', hsig, Finish] at fin
  | _ => rcases hcont with hsig | ⟨_, hsig⟩ <;> simp [h', hsig, Finish] at fin

/-- One side of continuing a loop iteration from `idx` to `idx + 1`. -/
private theorem loop_step_cont_side {pe ty lo hi limit body rem idx st f fstS stB fB sig s}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g}
    (hok : LoopHeadOk lc (rem + 1) idx st f) (hs : LoopStepIn lc s idx st f fstS fB sig stB)
    (hcont : sig = .cont ∨ ∃ v, sig = .normal v) :
    ∃ fstB, LoopContSideOut (lc.lr s) (pe.lctx s).ctx idx stB (f s) fstS fstB := by
  obtain ⟨fstB, hreach, hleave⟩ := loop_step_cont_inner hs hcont
  let it : LoopIterState .w64 := ⟨lc.lr s, idx, st s, f s⟩
  have atL :=
    LoopRun.Entered.leave (l := ⟨it, stB, fstS, fstB, lc.tyBody⟩) (lc.ok s) (hok.head s) hs.entered
      hleave
  dsimp only [it] at atL
  let fstN : Flat.State Width.w64.bits :=
    { fstB with frame := fstB.frame.set lc.c.counter (BitVec.ofNat Width.w64.bits (idx + 1)) }
  have hbelow : idx < lc.upper := Nat.lt_of_sub_eq_succ hok.rem
  obtain ⟨fe, hfe⟩ :=
    (LoopRun.Head.prefix (s := it) (step :=
        ⟨fstS, [.bin lc.c.counter .add (.slot lc.c.counter) (.imm 1), .br 0], .branch 0 fstN⟩)
        (lc.ok s) (hok.head s)
        ⟨hbelow, hs.storeReach,
          Ends.seqs_cons hreach
            (Ends.seqs_cons
              ⟨1, by
                simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, atL.counter,
                  Flat.BinOp.eval, BitVec.ofNat_add, fstN]⟩
              (Ends.br fstN 0))⟩).2
  have hrem : lc.upper - (idx + 1) = rem := by
    have := hok.rem
    omega
  refine
    ⟨fstB, lc.gOk.ct.reach s hreach, ⟨fe, by rwa [← lc.gOk.ct.ctx s]⟩,
      ⟨⟨(OnlyFresh.set (lc.ok s).grows.1.slots _).inv atL.inv,
          Keeps.then (env := ⟨pe.run s, g.low.scope, g.low.before⟩) atL.keeps
            (OnlyFresh.set (lc.ok s).grows.1.slots _).keeps,
          by simp [Flat.Frame.set], by
          simpa [Flat.Frame.set, LoopCode.bound, LoopCode.counter] using atL.bound⟩,
        Nat.lt_of_le_of_lt hbelow (lc.ok s).upper, ?_, fun v mv => ?_⟩⟩
  · have hit := (hok.head s).iterate
    rw [show (lc.lr s).upper - idx = rem + 1 from hok.rem] at hit
    simp only [Exp.iterate, LoopRun.step, hs.evalBody, Option.map_some, Outcome.pop] at hit
    rw [show (lc.lr s).upper - (idx + 1) = rem from hrem]
    rcases hcont with hsig | ⟨_, hsig⟩ <;> simp [hsig] at hit ⊢ <;> exact hit
  · apply (hok.head s).sound v
    rw [show (lc.lr s).upper - idx = rem + 1 from hok.rem]
    simp only [Borrow.NoAlias.visitIterate, LoopRun.step, hs.evalBody, Option.map_some, Outcome.pop,
      List.mem_append]
    rw [show (lc.lr s).upper - (idx + 1) = rem from hrem] at mv
    rcases hcont with hsig | ⟨_, hsig⟩ <;> simp [hsig, mv]

/-- One side of stopping a loop iteration via `brk` or `ret` yields `IsSeqStop` on the inner block
and `IsLoopStop` on the full iteration. -/
private theorem loop_step_stop_side {pe ty lo hi limit body rem idx st f fstS stB fB sig s}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g}
    (hok : LoopHeadOk lc (rem + 1) idx st f) (hs : LoopStepIn lc s idx st f fstS fB sig stB)
    (hstop : sig = .brk ∨ ∃ v, sig = .ret v) :
    (∃ fb, IsSeqStop (Flat.exec (pe.lctx s).ctx fb (.block lc.c.inner) fstS)) ∧
      ∃ fi, IsLoopStop (Flat.exec (pe.lctx s).ctx fi lc.c.iteration (f s)) := by
  have below : idx < lc.upper := by
    have := hok.rem
    omega
  have mkStop :
    ∀ {o : Flat.Outcome Width.w64.bits},
      Flat.exec (pe.run s).flat (fB + 1) (.block lc.c.inner) fstS = o →
        ((∃ d s', o = .branch (d + 1) s') ∨ ∃ vs s', o = .ret vs s') →
        (∃ fb, IsSeqStop (Flat.exec (pe.lctx s).ctx fb (.block lc.c.inner) fstS)) ∧
          ∃ fi, IsLoopStop (Flat.exec (pe.lctx s).ctx fi lc.c.iteration (f s)) :=
    fun {o} eb ho => by
    obtain ⟨fi, hfi⟩ :=
      (LoopRun.Head.prefix (s := ⟨lc.lr s, idx, st s, f s⟩) (step :=
          ⟨fstS, [.bin lc.c.counter .add (.slot lc.c.counter) (.imm 1), .br 0], o⟩) (lc.ok s)
          (hok.head s)
          ⟨below, hs.storeReach,
            Ends.seqs_stop ⟨by rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp, fB + 1, eb⟩
              fun _ => by rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp⟩).2
    have eb' : Flat.exec (pe.lctx s).ctx (fB + 1) (.block lc.c.inner) fstS = o := by
      rwa [← lc.gOk.ct.ctx s]
    have hfi' : Flat.exec (pe.lctx s).ctx fi lc.c.iteration (f s) = o := by rwa [← lc.gOk.ct.ctx s]
    exact
      ⟨⟨fB + 1, by
          rw [eb']
          exact ho.elim (fun ⟨d, m, h⟩ => .inl ⟨d + 1, m, h⟩) .inr⟩,
        ⟨fi, by
          rw [hfi']
          exact .inr ho⟩⟩
  have fin := hs.finBody
  cases h' : Flat.exec (pe.run s).flat fB lc.c.inner fstS with
  | branch d m =>
    rcases hstop with hsig | ⟨_, hsig⟩
    · rw [h', hsig] at fin
      rcases fin.2.1 with ⟨_, rfl⟩ | ⟨hbad, _⟩
      · exact mkStop (by simp [Flat.exec, h']) (.inl ⟨0, m, rfl⟩)
      · cases hbad
    · simp [h', hsig, Finish] at fin
  | ret vs m =>
    rcases hstop with hsig | ⟨_, hsig⟩
    · simp [h', hsig, Finish] at fin
    exact mkStop (by simp [Flat.exec, h']) (.inr ⟨vs, m, rfl⟩)
  | _ => rcases hstop with hsig | ⟨_, hsig⟩ <;> simp [h', hsig, Finish] at fin

/-- Wrapping one loop iteration's tail with the comparison, branch, and counter store preserves
`SameLeak`. -/
private theorem loop_iter_prefix {pe ty lo hi limit body idx rem st f fstS tail}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g}
    (hok : LoopHeadOk lc (rem + 1) idx st f)
    (hstore :
      StepSameLeak pe.lctx lc.c.store (fun s => { f s with frame := (f s).frame.set lc.c.test 1 })
        fstS)
    (htail : SameLeak pe.lctx tail fstS) :
    SameLeak pe.lctx
      (.seq (.bin lc.c.test .ult (.slot lc.c.counter) (.slot lc.c.bound))
        (.seq (.ite (.slot lc.c.test) .skip (.br 1)) (.seq lc.c.store tail)))
      f := by
  have below : idx < lc.upper := by
    have := hok.rem
    omega
  have hs : idx < 2 ^ 64 := (hok.head .left).small
  have hu : lc.upper < 2 ^ 64 := (lc.ok .left).upper
  have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 idx) (BitVec.ofNat 64 lc.upper) = 1#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hu, below]
  exact
    loop_test_step hok hult
      (SameLeak.seq_normal
        ⟨fun _ => ⟨2, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Flat.Frame.set]⟩,
          SameLeak.ite_true (fun _ => by simp [Flat.Operand.eval, Flat.Frame.set])
            ⟨fun _ => 1, rfl, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple]⟩⟩
        (SameLeak.seq_normal hstore htail))

/-- Proof-only outcome of running the loop body on one iteration in `loop_iter_run_body`. -/
private structure LoopBodyOut {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (fstS : Side → Flat.State 64) (oBody : Side → Core.Outcome) : Prop where
  /-- reference cells agree after the body -/
  refAgree : RefAgree (⟨.leaf false, false⟩ :: g.cells) (oBody .left).state (oBody .right).state
  /-- body emits equal Flat leakage traces -/
  sameLeak : SameLeak pe.lctx lc.c.inner fstS
  /-- Flat `Finish` witness for the body on each side -/
  fin :
    ∀ s,
      ∃ fB,
        Finish (pe.run s) (lc.c.bodyScope g.low.scope ty) lc.c.inBody lc.tyBody .none (fstS s)
          (oBody s) (Flat.exec (pe.run s).flat fB lc.c.inner (fstS s))
  /-- `LabelSound.Lock` witness linking both body outcomes -/
  lock :
    LabelSound.Lock ⟨(pe.lctx .left).labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) lc.oB
      (oBody .left) (oBody .right)

/-- Running the loop body on one iteration yields `LoopBodyOut`. -/
private theorem loop_iter_run_body {pe ty lo hi limit body rem idx st f fstS oBody}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g}
    (hok : LoopHeadOk lc (rem + 1) idx st f) (hent : ∀ s, (lc.lr s).Entered idx (st s) (fstS s))
    (hev : ∀ s, body.eval (pe.run s).core ((st s).push (.scalar ty idx)) = some (oBody s)) :
    LoopBodyOut lc fstS oBody := by
  have hrelB :=
    LabelSound.Rel.push_free (p := ⟨.leaf false, .scalar ty idx, .scalar ty idx⟩) hok.rel
      ⟨rfl, rfl, ValAgree.refl (.leaf false) _⟩
  have hagB :
    Agrees (lc.c.bodyScope g.low.scope ty) ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) :=
    { (lc.ok .left).agrees.push ⟨.scalar ty, lc.c.home, false⟩ (binder := .counter) rfl with
      inLoop := rfl }
  let bodyLow : Lowered :=
    ⟨lc.c.bodyScope g.low.scope ty, .none, lc.c.inBody, lc.c.afterBody, lc.c.inner⟩
  let bodyChk : Checked :=
    ⟨(g.chk.ctx.push (.scalar ty) .counter).withLoop true, lc.tyBody, g.chk.loans,
      g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx (.loop ty lo hi limit body)⟩
  have hafter : g.low.after = { lc.c.afterBody with dataTop := lc.c.afterHi.dataTop } :=
    (lc.ok .left).code.after
  have rB :
    ∀ s, OneRun ⟨pe.run s, bodyLow, bodyChk, body, (st s).push (.scalar ty idx), fstS s, oBody s⟩ :=
    fun s =>
    ⟨⟨(lc.ok s).code.body, by simpa [bodyLow, hafter] using (lc.ok s).fits, by
        simpa [bodyLow, hafter] using (lc.ok s).workFits, lc.typedBody, (lc.ok s).borrowed, hagB,
        (lc.ok s).callees, (hent s).inv, fun _ mv => by
        have hsd := (hok.head s).sound
        rw [show (lc.lr s).upper - idx = rem + 1 from hok.rem] at hsd
        exact hsd _ (List.mem_append_left _ mv), fun _ _ => destOk_none⟩,
      hev s, fun _ mx => hok.typ s _ (List.mem_append_left _ mx)⟩
  let gB : ExpCtx pe body :=
    ⟨g.retTree, ⟨.leaf false, false⟩ :: g.cells, lc.oB, bodyLow, bodyChk, fun s =>
      (st s).push (.scalar ty idx), fstS, oBody⟩
  have hgB : gB.Ok :=
    ⟨lc.gOk.ct.update (cs' := gB.ctState) rfl (fun s => (hent s).inv)
        ⟨hrelB, refAgree_push_nonref hok.href⟩,
      lc.gOk.rctx.sub fun _ _ m => by simpa [Lower.callSites] using m, rB, lc.hoB, lc.hlowB,
      DestAgree.nonMem (by simp [bodyLow]) (by simp [bodyLow]), fun _ _ h => by cases h⟩
  obtain ⟨hrefB, slB⟩ := lc.ihBody gB hgB
  exact ⟨hrefB, slB, fun s => (rB s).finish, hgB.lock⟩

/-- Counter-store step on one loop iteration preserves `SameLeak`. -/
private theorem loop_iter_store_step {pe ty lo hi limit body rem idx st f fstS}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g}
    (hok : LoopHeadOk lc (rem + 1) idx st f)
    (hstore :
      ∀ s,
        Reaches (pe.run s).flat lc.c.store { f s with frame := (f s).frame.set lc.c.test 1 }
          (fstS s)) :
    StepSameLeak pe.lctx lc.c.store (fun s => { f s with frame := (f s).frame.set lc.c.test 1 })
      fstS := by
  have hsf : ∃ postS, SafeFlat (.ofSlot lc.c.counter) lc.c.store postS := by
    have home := (lc.ok .left).code.home
    unfold CounterHome at home
    split at home
    · obtain ⟨hB⟩ := home
      rw [hB.storeEq]
      exact ⟨_, SafeFlatBr.seq .frameAddr (.store (by simp))⟩
    · rw [home.2.1]
      exact ⟨_, .skip⟩
  obtain ⟨_, hsf⟩ := hsf
  have hdaEq : (pe.run .left).dataAddr = (pe.run .right).dataAddr :=
    (lc.gOk.ct.inv .left).dataAddr.symm.trans
      (lc.gOk.ct.dataAddrEq.trans (lc.gOk.ct.inv .right).dataAddr)
  exact
    ⟨fun s => lc.gOk.ct.reach s (hstore s),
      (hsf.reaches
          (FrameAgree.ofSlot (fst := fun s => { f s with frame := (f s).frame.set lc.c.test 1 })
            ((hok.head .left).inv.dataAddr.trans (hdaEq.trans (hok.head .right).inv.dataAddr.symm))
            (by simp only [Flat.Frame.set, (hok.head .left).counter, (hok.head .right).counter]))
          fun s => lc.gOk.ct.reach s (hstore s)).1⟩

/-- Extracts both sides' loop body outcomes on one active iteration. -/
private theorem loop_iter_body_ev {pe ty lo hi limit body rem idx st f}
    {g : ExpCtx pe (.loop ty lo hi limit body)} {lc : LoopCtx g}
    (hok : LoopHeadOk lc (rem + 1) idx st f) :
    ∃ oBody : Side → Core.Outcome,
      ∀ s,
        body.eval (pe.run s).core ((st s).push (.scalar ty idx)) = some (oBody s) ∧
          (((oBody s).signal = .brk ∨ ∃ v, (oBody s).signal = .ret v) →
            (g.out s).state = (oBody s).state.pop) :=
  Side.choose (P := fun s o =>
    body.eval (pe.run s).core ((st s).push (.scalar ty idx)) = some o ∧
      ((o.signal = .brk ∨ ∃ v, o.signal = .ret v) → (g.out s).state = o.state.pop))
    fun s => by
    have hit := (hok.head s).iterate
    simp only [LoopCtx.lr, hok.rem, Exp.iterate, LoopRun.step] at hit
    cases hev : body.eval (pe.run s).core ((st s).push (.scalar ty idx)) <;> simp [hev] at hit
    rename_i o
    refine ⟨o, rfl, fun hs => ?_⟩
    rcases hs with h | ⟨_, h⟩ <;> simp [h, Outcome.pop] at hit <;>
      exact congrArg Core.Outcome.state hit.symm

/-- Induction over remaining loop iterations `n = upper - idx` establishes `RefAgree` and
`SameLeak` on `.loop lc.c.iteration`. -/
private theorem loop_iter_sameLeak {pe ty lo hi limit body}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (lc : LoopCtx g) (n : Nat) :
    ∀ {idx st f},
      LoopHeadOk lc n idx st f →
        RefAgree g.cells (g.out .left).state (g.out .right).state ∧
          SameLeak pe.lctx (.loop lc.c.iteration) f := by
  induction n with
  | zero =>
    intro idx st f hok
    have hit : ∀ s, g.out s = Outcome.value .unit (st s) := fun s => by
      have h := (hok.head s).iterate
      simp only [LoopCtx.lr, hok.rem, Exp.iterate, Option.some.injEq] at h
      exact h.symm
    exact ⟨by simpa only [hit .left, hit .right, Outcome.value] using hok.href, loop_iter_exit hok⟩
  | succ rem ih =>
    intro idx st f hok
    have below : idx < lc.upper := by
      have := hok.rem
      omega
    obtain ⟨oBody, hevB⟩ := loop_iter_body_ev hok
    obtain ⟨fstS, hentS⟩ :=
      Side.choose fun s =>
        LoopRun.Head.enter (s := ⟨lc.lr s, idx, st s, f s⟩) (lc.ok s) (hok.head s) below
    have hbody := loop_iter_run_body hok (fun s => (hentS s).2) (fun s => (hevB s).1)
    obtain ⟨fB, hfinB⟩ := Side.choose hbody.fin
    have hstep : ∀ s, LoopStepIn lc s idx st f (fstS s) (fB s) (oBody s).signal (oBody s).state :=
      fun s => ⟨(hentS s).2, (hentS s).1, (hevB s).1, hfinB s⟩
    have hag := hbody.lock.agree (ctCheck_exit_false' lc.hoB)
    have hpre : ∀ {tail}, SameLeak pe.lctx tail fstS → SameLeak pe.lctx _ f := fun ht =>
      loop_iter_prefix hok (loop_iter_store_step hok fun s => (hentS s).1) ht
    have hkind :
      (∀ s, (oBody s).signal = .cont ∨ ∃ v, (oBody s).signal = .normal v) ∨
        (∀ s, (oBody s).signal = .brk ∨ ∃ v, (oBody s).signal = .ret v) := by
      cases hs₁ : (oBody .left).signal <;> cases hs₂ : (oBody .right).signal <;>
        simp only [hs₁, hs₂, LabelSound.Agree] at hag
      all_goals try exact False.elim hag
      · exact .inl (Side.both (by simp [hs₁]) (by simp [hs₂]))
      · exact .inr (Side.both (by simp [hs₁]) (by simp [hs₂]))
      · exact .inl (Side.both (by simp [hs₁]) (by simp [hs₂]))
      · exact .inr (Side.both (by simp [hs₁]) (by simp [hs₂]))
    rcases hkind with hcont | hstop
    · obtain ⟨fstB, hcs⟩ := Side.choose fun s => loop_step_cont_side hok (hstep s) (hcont s)
      obtain ⟨hrefRest, slRest⟩ :=
        ih
          ⟨by
            have := hok.rem
            omega, fun s => (hcs s).nextHead, hbody.lock.rel.pop, hbody.refAgree.pop, fun s _ mx =>
            hok.typ s _
              (by
                simp only [Borrow.NoAlias.visitIterate, LoopRun.visitStep, LoopRun.step]
                rcases hcont s with hc | ⟨_, hc⟩ <;> simp [(hevB s).1, hc, Outcome.pop, mx])⟩
      exact
        ⟨hrefRest,
          SameLeak.loop_step (fun s => (hcs s).branch)
            (hpre
              (SameLeak.seq_normal ⟨fun s => (hcs s).reach, hbody.sameLeak.block⟩
                (SameLeak.bin_nvl_seq rfl ⟨fun _ => 1, rfl, rfl⟩)))
            slRest⟩
    · have hsStop := fun s => loop_step_stop_side hok (hstep s) (hstop s)
      exact
        ⟨by
          simpa [(hevB .left).2 (hstop .left), (hevB .right).2 (hstop .right)] using
            hbody.refAgree.pop,
          SameLeak.loop_stop (fun s => (hsStop s).2)
            (hpre (SameLeak.seq_stop (fun s => (hsStop s).1) hbody.sameLeak.block))⟩

/-- Proof-only evaluated bounds and Core iteration premises for `loop_run_from_bounds`. -/
private structure LoopBoundsIn {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (llo lhi : LabelTree) (l : Nat) : Prop where
  /-- `lo` evaluates to `l` on each side -/
  loEval : ∀ s, lo.evalScalar .w64 (g.st s).cells ty = some l
  /-- `hi` evaluates to `lc.upper` on each side -/
  hiEval : ∀ s, hi.evalScalar .w64 (g.st s).cells ty = some lc.upper
  /-- `lo` label equals `llo` -/
  loLbl : atomLabel g.cells lo = .ok llo
  /-- `lo` label is public -/
  loPub : llo.isSecret = false
  /-- `hi` label equals `lhi` -/
  hiLbl : atomLabel g.cells hi = .ok lhi
  /-- `hi` label is public -/
  hiPub : lhi.isSecret = false
  /-- iteration count fits within `limit` -/
  within : lc.upper - l ≤ limit
  /-- Core `Exp.iterate` produces `g.out s` on each side -/
  iter :
    ∀ s,
      Exp.iterate
          (fun i st => Option.map Outcome.pop (body.eval (pe.run s).core (st.push (.scalar ty i))))
          (lc.upper - l) l (g.st s).tick =
        some (g.out s)

/-- Initializing `bound` and `counter` from lowered `lo`/`hi` operands establishes `LoopRun.Head`
on side `s`. -/
private theorem loop_init_head {pe ty lo hi limit body llo lhi l fstL fstH g}
    {lc : LoopCtx (g : ExpCtx pe (.loop ty lo hi limit body))} (hb : LoopBoundsIn lc llo lhi l)
    (aLo : AtomPubOut g.ctState.tick ⟨lo, lc.c.loCode, lc.c.loOp, lc.c.afterLo, llo, ty, l⟩ fstL)
    (aHi :
      AtomPubOut (g.ctState.tick.withFresh lc.c.afterLo fstL)
        ⟨hi, lc.c.hiCode, lc.c.hiOp, lc.c.afterHi, lhi, ty, lc.upper⟩ fstH)
    (s : Side) :
    let s₁ : Flat.State 64 :=
      { fstH s with frame := (fstH s).frame.set lc.c.bound (lc.c.hiOp.eval (fstH s).frame) }
    (lc.lr s).Head l (g.st s).tick
      { s₁ with frame := s₁.frame.set lc.c.counter (lc.c.loOp.eval s₁.frame) } := by
  have gLo : Alloc.Grows g.low.before lc.c.afterLo := grows_atomOperand' (lc.ok .left).code.lo
  have gHi : Alloc.Grows lc.c.afterLo lc.c.afterHi := grows_atomOperand' (lc.ok .left).code.hi
  have hsc := Scalar.word_of_ne .w64 (lc.ok .left).notI32
  let s₁ : Flat.State 64 :=
    { fstH s with frame := (fstH s).frame.set lc.c.bound (lc.c.hiOp.eval (fstH s).frame) }
  have ofAll :=
    (((aLo.fresh s).trans ((aHi.fresh s).mono gLo.slots)).trans
          (OnlyFresh.set (fst := fstH s)
            (by
              show g.low.before.nextSlot ≤ lc.c.afterHi.nextSlot + 1
              have := gLo.slots
              have := gHi.slots
              omega)
            (lc.c.hiOp.eval (fstH s).frame))).trans
      (OnlyFresh.set (fst := s₁) (gLo.trans gHi).slots (lc.c.loOp.eval s₁.frame))
  have hlSmall : l < 2 ^ 64 := by
    have :=
      Inv.atom_lt (c :=
        ⟨pe.run .left, g.low.scope, g.low.before, (g.st .left).tick,
          { g.fst .left with cost := (g.fst .left).cost + 1 }⟩)
        (q := ⟨lo, ty, l⟩) (lc.gOk.ct.inv .left).tick (Atom.evalScalar_eval (hb.loEval .left))
    rwa [(lc.ok .left).counterSize] at this
  refine
    ⟨⟨ofAll.inv (lc.gOk.ct.inv s).tick,
        Keeps.then (env := ⟨pe.run s, g.low.scope, g.low.before⟩) Keeps.tick ofAll.keeps, ?_, ?_⟩,
      hlSmall, hb.iter s, fun _ mx =>
      (lc.gOk.run s).before.sound _
        (by
          rw [Borrow.NoAlias.visits.eq_def]
          simp only [lc.gOk.width s, hb.loEval s, hb.hiEval s, hb.within, ↓reduceIte]
          exact List.mem_cons_of_mem _ mx)⟩
  · simp only [Flat.Frame.set, ↓reduceIte]
    have hloW : lc.c.loOp.eval (fstL s).frame = BitVec.ofNat 64 l := by simpa [hsc] using aLo.word s
    exact
      (((aHi.fresh s).trans
                (OnlyFresh.set (n := lc.c.bound)
                  (by
                    show
                      (g.ctState.tick.withFresh lc.c.afterLo fstL).alloc.nextSlot ≤
                        lc.c.afterHi.nextSlot + 1
                    dsimp only [CtState.tick, CtState.withFresh]
                    have := gHi.slots
                    omega)
                  _)).operand
            fun k hk =>
            atomOperand_below (c :=
              ⟨pe.run s, g.low.scope, g.low.before, (g.st s).tick,
                { g.fst s with cost := (g.fst s).cost + 1 }⟩)
              (lc.gOk.ct.inv s).tick ⟨lo, lc.c.loCode, k, lc.c.afterLo⟩
              (by simpa [hk] using (lc.ok s).code.lo)).trans
        hloW
  · simp only [Flat.Frame.set,
      show lc.c.bound ≠ lc.c.counter by simp [LoopCode.bound, LoopCode.counter], ↓reduceIte]
    have hhiW : lc.c.hiOp.eval (fstH s).frame = BitVec.ofNat 64 lc.upper := by
      simpa [hsc] using aHi.word s
    exact hhiW

/-- Lowering the `lo`/`hi` bounds, initializing `bound`/`counter`, and running `loop_iter_sameLeak`. -/
private theorem loop_run_from_bounds {pe ty lo hi limit body llo lhi l}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (lc : LoopCtx g) (hb : LoopBoundsIn lc llo lhi l) :
    g.Goal := by
  obtain ⟨fstL, aLo⟩ :=
    atomOperand_pub_eq (req := ⟨lo, lc.c.loCode, lc.c.loOp, lc.c.afterLo, llo, ty, l⟩)
      lc.gOk.ct.tick
      ⟨(lc.ok .left).code.lo, hb.loLbl, hb.loPub, Atom.evalScalar_eval (hb.loEval .left)⟩
  obtain ⟨fstH, aHi⟩ :=
    atomOperand_pub_eq (req := ⟨hi, lc.c.hiCode, lc.c.hiOp, lc.c.afterHi, lhi, ty, lc.upper⟩)
      (lc.gOk.ct.tick.ofFresh (grows_atomOperand' (lc.ok .left).code.lo) aLo.fresh)
      ⟨(lc.ok .left).code.hi, hb.hiLbl, hb.hiPub, Atom.evalScalar_eval (hb.hiEval .left)⟩
  obtain ⟨href, slLoop⟩ :=
    loop_iter_sameLeak lc (lc.upper - l)
      ⟨rfl, fun s => loop_init_head hb aLo aHi s, lc.gOk.ct.rel.tick, lc.gOk.ct.tick.refAgree,
        fun s _ mx =>
        (lc.gOk.run s).typed _
          (by
            rw [Borrow.NoAlias.visits.eq_def]
            simp only [lc.gOk.width s, hb.loEval s, hb.hiEval s, hb.within, ↓reduceIte]
            exact List.mem_cons_of_mem _ mx)⟩
  exact
    ⟨href, by
      rw [(lc.ok .left).code.code]
      exact
        SameLeak.tick_seq
          (SameLeak.seq_normal aLo.step
            (SameLeak.seq_normal aHi.step (SameLeak.mov_seq (SameLeak.mov_seq slLoop.block))))⟩

/-- Bounded loops `.loop ty lo hi limit body` preserve `RefAgree` and `SameLeak`. -/
private theorem loop_sameLeak {pe : PairEnv} {ty : Core.Scalar} {lo hi : Atom} {limit : Nat}
    {body : Exp} (ihBody : SameLeakHyp pe body) : SameLeakHyp pe (.loop ty lo hi limit body) :=
  fun g hg => by
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [(hg.ct.inv .left).scopeWidth]
    cases ty <;> decide
  obtain ⟨c, codeOk⟩ := loop_lowered_ok hnw (hg.run .left).before.lowered
  have htl := typed_loop ⟨ty, lo, hi, limit, body⟩ (hg.run .left).before.typed
  obtain ⟨tyBody, typedBody⟩ := htl.2.2
  have hborrow :
    ∃ xB,
      Borrow.borrowExp ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) g.chk.loans
          (g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx (.loop ty lo hi limit body)) body =
        .ok xB := by
    obtain ⟨_, hb⟩ := (hg.run .left).before.borrowed
    obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
    obtain ⟨_, _, h2⟩ := exBind_ok h1
    obtain ⟨xB, hB, _⟩ := exBind_ok h2
    exact
      ⟨xB, by
        rw [Borrow.borrowExp_inLoop (ctx := g.chk.ctx.push (.scalar ty) .counter)
            ⟨true, (g.chk.ctx.push (.scalar ty) .counter).callable⟩]
        exact hB⟩
  obtain ⟨llo, hllo, h1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  obtain ⟨lhi, hlhi, h2⟩ := exBind_ok h1
  split at h2
  · simp [LabelCheck.refuse] at h2
  rename_i hns
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  obtain ⟨oB, hoB', _⟩ := exBind_ok h2
  have hoB := unbind_ok hoB'
  have ev₁ := (hg.run .left).eval
  have ev₂ := (hg.run .right).eval
  simp only [Exp.eval, hg.width .left, hg.width .right] at ev₁ ev₂
  cases hlo₁ : lo.evalScalar .w64 (g.st .left).cells ty <;> simp [hlo₁] at ev₁
  cases hhi₁ : hi.evalScalar .w64 (g.st .left).cells ty <;> simp [hhi₁] at ev₁
  rename_i l h
  have hlo₂ : lo.evalScalar .w64 (g.st .right).cells ty = some l := by
    rw [← Rel.atom_scalar (q := ⟨.w64, lo, llo⟩) hg.ct.rel ⟨hllo, hns.1⟩, hlo₁]
  have hhi₂ : hi.evalScalar .w64 (g.st .right).cells ty = some h := by
    rw [← Rel.atom_scalar (q := ⟨.w64, hi, lhi⟩) hg.ct.rel ⟨hlhi, hns.2⟩, hhi₁]
  simp only [hlo₂, hhi₂] at ev₂
  have within : h - l ≤ limit := Nat.sub_le_of_le_add ev₁.1
  have notI32 : ty ≠ .i32 := by rcases htl.2.1 with rfl | rfl <;> decide
  have cSize : ty.size .w64 = 2 ^ 64 := by rcases htl.2.1 with rfl | rfl <;> decide
  have hUpper : h < 2 ^ 64 := by
    simpa [cSize] using
      Inv.atom_lt (c :=
        ⟨pe.run .left, g.low.scope, g.low.before, (g.st .left).tick,
          { g.fst .left with cost := (g.fst .left).cost + 1 }⟩)
        (q := ⟨hi, ty, h⟩) (hg.ct.inv .left).tick (Atom.evalScalar_eval hhi₁)
  exact
    loop_run_from_bounds
      ⟨hg, c, h, tyBody, oB, fun s =>
        ⟨codeOk, Lower.Sim.expSim .w64 body, (hg.run s).before.fits, (hg.run s).before.workFits,
          ⟨tyBody, typedBody⟩, hborrow, (hg.run s).before.agrees,
          (hg.run s).before.callees.mono (by sites_within), (hg.run s).before.dest .unit htl.1,
          (hg.run s).before.inv.scopeWidth, notI32, cSize, hUpper⟩,
        ihBody, typedBody, hoB,
        (Bool.and_eq_true _ _ |>.mp (by simpa only [ctLowerOk, hoB] using hg.hlow)).1⟩
      ⟨Side.both hlo₁ hlo₂, Side.both hhi₁ hhi₂, hllo, hns.1, hlhi, hns.2, within,
        Side.both ev₁.2 (by simpa only [within, ↓reduceIte] using ev₂)⟩

/-! ## Calls and top-level dispatch -/

/-- Every successful `Core.Ctx.callExtern` appends exactly one event to the world. -/
private theorem callExtern_world_append {ctx : Core.Ctx} {name sig passed world res}
    (h : ctx.callExtern name sig passed world = some res) : ∃ ev, res.world = world ++ [ev] := by
  cases name <;> simp only [Core.Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals repeat' split at h
  all_goals
    cases h
    try exact ⟨_, rfl⟩

/-- `argLabels` returns a label list of the same length as `tys`. -/
private theorem argLabels_length {cells : List LabelCheck.Cell} {tys : List Ty} {args : List Atom}
    {ls : List LabelTree} (h : argLabels cells tys args = .ok ls) : ls.length = tys.length := by
  induction tys generalizing args ls with
  | nil => cases args <;> simp_all [argLabels, LabelCheck.refuse]
  | cons _ _ ih =>
    cases args with
    | nil => simp [argLabels, LabelCheck.refuse] at h
    | cons _ _ =>
      obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [argLabels] using h)
      obtain ⟨_, hr, rfl⟩ := by
        simpa only [except_bind_ok, pure, Except.pure, Except.ok.injEq] using h1
      simp [ih hr]

/-- `flowsAll` implies both label-tree lists have the same length. -/
private theorem flowsAll_length {as bs : List LabelTree} (h : flowsAll as bs = true) :
    as.length = bs.length := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [flowsAll]
  | cons _ _ ih =>
    cases bs with
    | nil => simp [flowsAll] at h
    | cons _ _ =>
      simp only [flowsAll, Bool.and_eq_true] at h
      simp [ih h.2]

/-- Proof-only postcondition of a `.normal` `Flat.finishCall` result. -/
private structure FinishCallEq {w : Nat} (st st' : Flat.State w) (dsts : List Nat)
    (out : CallOutcome w) : Prop where
  /-- result word count matches `dsts.length` -/
  len : out.results.length = dsts.length
  /-- output world comes from `out` -/
  world : st'.world = out.world
  /-- stack `dataAddr` is unchanged -/
  dataAddr : st'.frame.dataAddr = st.frame.dataAddr
  /-- slots outside `dsts` are unchanged -/
  slots : ∀ k, k ∉ dsts → st'.frame.slots k = st.frame.slots k

/-- A `.normal` result of `Flat.finishCall` preserves length, world, `dataAddr`, and non-`dsts`
slots. -/
private theorem finishCall_normal_eq {w : Nat} {st st' : Flat.State w} {dsts : List Nat}
    {out : CallOutcome w} (h : Flat.finishCall st dsts (some out) = .normal st') :
    FinishCallEq st st' dsts out := by
  rcases out with ⟨rs, m, wr⟩
  by_cases hlen : rs.length = dsts.length
  · simp only [Flat.finishCall, hlen, ↓reduceIte, Flat.Outcome.normal.injEq] at h
    subst h
    have aux :
      ∀ ds vs (fr : Flat.Frame w),
        (fr.setAll ds vs).dataAddr = fr.dataAddr ∧
          ∀ k, k ∉ ds → (fr.setAll ds vs).slots k = fr.slots k := by
      intro ds
      induction ds with
      | nil => exact fun _ _ => ⟨rfl, fun _ _ => rfl⟩
      | cons d ds ih =>
        intro vs fr
        cases vs with
        | nil => exact ⟨rfl, fun _ _ => rfl⟩
        | cons v vs =>
          obtain ⟨hd, hs⟩ := ih vs (fr.set d v)
          exact
            ⟨hd, fun k hk => by
              simp only [List.mem_cons, not_or] at hk
              simpa [Flat.Frame.setAll, Flat.Frame.set, hk.1] using hs k hk.2⟩
    obtain ⟨hd, hs⟩ := aux dsts rs st.frame
    exact ⟨hlen, rfl, hd, hs⟩
  · simp [Flat.finishCall, hlen] at h

/-- `hiddenOf` modifies only fresh slots above `a₁` and prepends hidden words dropped by
`paramWords`. -/
private theorem hidden_onlyFresh {ctx scope a₁ a₂ sig conv dest hidden fst fst'}
    (hsw : (scope : Lower.Scope).width = .w64)
    (lowered : hiddenOf scope sig (conv : Convention).result dest a₁ = .ok ((hidden : Hidden), a₂))
    (reach : Reaches (ctx : Flat.Ctx 64) hidden.code fst fst') :
    OnlyFresh a₁ fst fst' ∧
      ∀ ws : List Nat,
        Lower.paramWords conv (hidden.words.map (fun op => (op.eval fst'.frame).toNat) ++ ws) =
          ws := by
  cases hr : conv.result with
  | hidden
    _ =>
    obtain ⟨rt, a', ht⟩ := mBind_ok (by simpa only [hiddenOf, hr, hsw] using lowered)
    rcases rt with ⟨_, d, _⟩
    obtain ⟨ao, a₂', hm⟩ := mBind_ok ht.2
    rcases ao with ⟨a, o⟩
    obtain ⟨_, _, hout⟩ := mBind_ok (freshSlot_bind_ok hm.2)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hout.2
    cases d <;> simp [memDest, M.refuse_ok] at hm
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hm.1
    obtain ⟨_, shape, _⟩ := tempFor_shape ⟨_, .mem a o, _, a'⟩ ht.1
    cases shape with
    | frame _ a_d _ _ _ =>
      have hns := (allocData_ok (by assumption)).2.2
      obtain rfl :=
        reaches_det rfl reach
          ((Reaches.frameAddr (ctx := ctx) fst a_d.nextSlot _).seq
            (Reaches.bin _ (a_d.nextSlot + 1) .add _ _))
      exact
        ⟨(OnlyFresh.set (by omega) _).trans (OnlyFresh.set (by omega) _), fun ws => by
          simp [Lower.paramWords, hr]⟩
  | _ =>
    obtain ⟨⟨rfl⟩, rfl⟩ := M.pure_ok.1 (by simpa [hiddenOf, hr] using lowered)
    rw [Reaches.skip_inv reach]
    exact ⟨OnlyFresh.refl _ _, fun ws => by simp [Lower.paramWords, hr]⟩

/-- Allocating `n` fresh slots yields `[a.nextSlot, ..., a.nextSlot + n - 1]`. -/
private theorem freshSlots_range (n : Nat) {a a' : Alloc} {ds : List Nat}
    (h : ((List.range n).mapM fun _ => freshSlot) a = .ok (ds, a')) :
    ds = (List.range n).map (a.nextSlot + ·) ∧ a' = { a with nextSlot := a.nextSlot + n } := by
  induction n generalizing ds a' with
  | zero =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h
    exact ⟨rfl, by simp⟩
  | succ k ih =>
    rw [List.range_succ, List.mapM_append] at h
    obtain ⟨ds1, a1, h1⟩ := mBind_ok h
    obtain ⟨ds2, a2, h2⟩ := mBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h2.2
    obtain ⟨rfl, rfl⟩ := ih h1.1
    obtain ⟨rfl, rfl⟩ :=
      M.pure_ok.1
        (mPure_bind_ok
          (freshSlot_bind_ok (by simpa only [List.mapM_cons, List.mapM_nil] using h2.1)))
    exact ⟨by simp [List.range_succ], by simp [Nat.add_assoc]⟩

/-- Lowering and evaluation data and proof bundle for a `.call callee sig args` expression.
This mixes data and proof evidence. -/
private structure CallExecCtx {pe callee sig args} (g : ExpCtx pe (.call callee sig args)) where
  /-- enclosing `ExpCtx.Ok` bundle -/
  gOk : g.Ok
  /-- calling convention -/
  conv : Convention
  /-- whether callee uses C calling convention -/
  cCall : Bool
  /-- lowered argument preparation code -/
  argCode : Flat.Stmt
  /-- lowered call statement -/
  callStmt : Flat.Stmt
  /-- lowered result-copying statement -/
  resultCode : Flat.Stmt
  /-- lowered argument words -/
  words : List Flat.Operand
  /-- hidden return-pointer descriptor -/
  hidden : Hidden
  /-- destination slots written by the call -/
  dsts : List Nat
  /-- allocator state after `argsWords` -/
  a₃ : Alloc
  /-- allocator state after `hiddenOf` -/
  a₄ : Alloc
  /-- allocator state after destination slots -/
  a₅ : Alloc
  /-- allocator state after `callStmtOf` -/
  a₆ : Alloc
  /-- post-writeback Core state on each side -/
  st' : Side → Core.State
  /-- evaluated Core argument values on each side -/
  vals : Side → List Val
  /-- passed Core argument values on each side -/
  passed : Side → List Val
  /-- Core call result on each side -/
  rc : Side → CallResult
  /-- Core outcome equals the call result and write-back state on each side -/
  outEq :
    ∀ s,
      g.out s =
        Outcome.value (rc s).result
          { st' s with
            world := (rc s).world, steps := (g.st s).steps + 1 }
  /-- checked expression type equals `some sig.result` -/
  tyEq : g.chk.ty = some sig.result
  /-- argument list passes `Check.checkArgs` -/
  argsChecked : Check.checkArgs g.chk.ctx sig.params args = .ok ()
  /-- calling convention for `sig` -/
  convOk : Convention.ofSig .w64 sig = .ok conv
  /-- lowering argument words succeeds -/
  argsLow : argsWords g.low.scope cCall conv.params args g.low.before = .ok ((argCode, words), a₃)
  /-- lowering hidden return buffer succeeds -/
  hiddenLow : hiddenOf g.low.scope sig conv.result g.low.dest a₃ = .ok (hidden, a₄)
  /-- every destination slot lies at or above `a₄.nextSlot` -/
  dstsGe : ∀ d ∈ dsts, a₄.nextSlot ≤ d
  /-- allocator advances monotonically across destination slots -/
  a₄Le : a₄.nextSlot ≤ a₅.nextSlot
  /-- lowering the call statement succeeds -/
  stmtLow : callStmtOf g.low.scope callee hidden.words words dsts a₅ = .ok (callStmt, a₆)
  /-- lowering result copying succeeds -/
  resLow : ∃ a₇, resultCodeOf .w64 sig.result conv.result dsts hidden.dest a₆ = .ok (resultCode, a₇)
  /-- full lowered code equals the 6-stage call sequence -/
  codeEq :
    g.low.code =
      .seq (.tick 1)
        (seqs
          [argCode, hidden.code, callStmt, maskOf .w64 sig.result dsts, resultCode, hidden.copyOut])
  /-- Core argument evaluation on each side -/
  evalArgs : ∀ s, args.mapM (Atom.eval .w64 (g.st s).cells) = some (vals s)
  /-- Core `passArgs` on each side -/
  passArgs : ∀ s, (g.st s).passArgs sig.params (vals s) = some (passed s)
  /-- Core callee execution on each side -/
  call : ∀ s, (pe.run s).core.call callee sig (passed s) (g.st s).world = some (rc s)
  /-- Core `writeBack` on each side -/
  wb : ∀ s, (g.st s).writeBack sig.params (vals s) (rc s).finals = some (st' s)

/-- A lowered syscall statement writes a single destination slot at or above `q.a₄.nextSlot`. -/
private theorem callStmt_syscall_dst {pe number sig args}
    {g : ExpCtx pe (.call (.syscall number) sig args)} (q : CallExecCtx g) :
    ∃ d, q.a₄.nextSlot ≤ d ∧ q.callStmt = .syscall (.imm number :: q.words) d := by
  have stmtOk := q.stmtLow
  simp only [callStmtOf] at stmtOk
  split at stmtOk
  · exact (M.refuse_ok.1 stmtOk).elim
  cases hds : q.dsts with
  | nil =>
    obtain ⟨h2, _⟩ := freshSlot_pure_ok (by simpa only [hds] using stmtOk)
    exact ⟨q.a₅.nextSlot, q.a₄Le, h2.symm⟩
  | cons d tl =>
    cases tl with
    | nil =>
      exact ⟨d, q.dstsGe d (by simp [hds]), (M.pure_ok.1 (by simpa only [hds] using stmtOk)).1.symm⟩
    | cons _ _ => exact (M.refuse_ok.1 (by simpa only [hds] using stmtOk)).elim

/-- A `.normal` `Flat.finishCall` preserves `dataAddr` and every slot below `bound` when all
destination slots are at least `bound`. -/
private theorem finishCall_frame_below {w f f' dsts res bound} (hge : ∀ d ∈ dsts, bound ≤ d)
    (h : Flat.finishCall (width := w) f dsts res = .normal f') :
    f'.frame.dataAddr = f.frame.dataAddr ∧ ∀ k < bound, f'.frame.slots k = f.frame.slots k := by
  cases res with
  | none => cases h
  | some _ =>
    have fc := finishCall_normal_eq h
    exact ⟨fc.dataAddr, fun k hk => fc.slots k fun hm => Nat.not_le_of_gt hk (hge k hm)⟩

/-- One run of a lowered call statement preserves `dataAddr` and every slot below `q.a₄.nextSlot`. -/
private theorem callStmt_step_frame {pe callee sig args ctx f f'}
    {g : ExpCtx pe (.call callee sig args)} (q : CallExecCtx g)
    (hreach : Reaches (w := 64) ctx q.callStmt f f') :
    f'.frame.dataAddr = f.frame.dataAddr ∧
      ∀ k < q.a₄.nextSlot, f'.frame.slots k = f.frame.slots k := by
  obtain ⟨n, hn⟩ := hreach
  cases n with
  | zero => simp [Flat.exec] at hn
  | succ _ =>
    cases callee with
    | fn _
    | externC _ =>
      rw [← (M.pure_ok.1 q.stmtLow).1] at hn
      exact finishCall_frame_below q.dstsGe (by simpa only [Flat.exec, Flat.execSimple] using hn)
    | syscall _ =>
      obtain ⟨d, hd, hsc⟩ := callStmt_syscall_dst q
      rw [hsc] at hn
      exact
        finishCall_frame_below
          (fun _ hm => by
            rw [List.mem_singleton.1 hm]
            exact hd)
          (by simpa only [Flat.exec, Flat.execSimple] using hn)

/-- A Core call followed by write-back preserves every reference cell on side `s`. -/
private theorem call_keepsRefs {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (q : CallExecCtx g) (s : Side) (holds : LabelSound.Holds g.cells (g.st s)) :
    KeepsRefs g.cells (g.st s) (q.st' s) := by
  obtain ⟨value, hcl, _⟩ :=
    checkMode_call (ce := ⟨⟨(pe.lctx .left).labels, g.retTree⟩, g.cells, none, false⟩) (hd :=
      ⟨callee, sig, args⟩) (ctCheck_implies_check' q.gOk.hchk)
  obtain ⟨info, ok⟩ :=
    callLabel_ok (s := ⟨(pe.lctx .left).labels, g.cells, false, callee, sig, args, value⟩) hcl
  have each :=
    holds.args (d := ⟨g.cells, g.st s, .w64, sig.params, args, q.vals s, info.argTrees⟩)
      (q.evalArgs s) ok.argsOk
  have toLies :
    ∀ i (ty : Ty) (v : Val),
      sig.params[i]? = some ty →
        (q.vals s)[i]? = some v →
        ty.isByRef = true → ∃ path tree, v.target = some path ∧ LiesIn g.cells path tree :=
    fun i ty v hty hv' e =>
    let ⟨res, argOk⟩ := each i ty v hty hv'
    let ⟨p, pts, lies⟩ := argOk.byRef e
    ⟨p, res.label, pts, lies⟩
  have passedFree :=
    holds.passArgs (d := ⟨sig.params, q.vals s, q.passed s⟩)
      (fun i ty v hty hv' =>
        ⟨fun e =>
          let ⟨p, rest⟩ := toLies i ty v hty hv' e
          let ⟨t, pts, lies⟩ := rest
          ⟨⟨p, t⟩, pts, lies⟩,
          fun e =>
          let ⟨_, argOk⟩ := each i ty v hty hv'
          argOk.byVal e⟩)
      (q.passArgs s)
  have hcall' :
    ({ width := .w64, env := pe.env (pe.oracle s), oracle := pe.oracle s } : Core.Ctx).call callee
        sig (q.passed s) (g.st s).world =
      some (q.rc s) := by
    rw [← q.gOk.rctx.envEq s]
    exact q.call s
  have hfinFree : ∀ f ∈ (q.rc s).finals, Borrow.NoAlias.refFree f = true := by
    cases callee with
    | fn sym => exact (q.gOk.rctx.envOk.refFree sym _ _ _ (q.rc s) passedFree hcall').2
    | externC _
    | syscall _ =>
      exact
        (Borrow.NoAlias.callExtern_refFree
            ⟨⟨.w64, pe.env (pe.oracle s), pe.oracle s⟩, _, sig, q.passed s, (g.st s).world⟩
            (by simpa only [Core.Ctx.call] using hcall')).2
  exact
    writeBack_keeps_refs holds
      (fun i ty v hty ex hv' => toLies i ty v hty hv' (isByRef_of_isExclusive ex)) hfinFree (q.wb s)

/-- After executing `argCode` and `hidden.code`, the Flat argument words represent `q.passed s`. -/
private theorem call_mkView {pe callee sig args s} {g : ExpCtx pe (.call callee sig args)}
    {fstA fstH : Flat.State 64} (q : CallExecCtx g)
    (hrA : Reaches (pe.run s).flat q.argCode { g.fst s with cost := (g.fst s).cost + 1 } fstA)
    (hrH : Reaches (pe.run s).flat q.hidden.code fstA fstH) :
    (argsView .w64 fstH.mem q.conv.params sig.params (q.passed s)
          (Lower.paramWords q.conv
            ((q.hidden.words ++ q.words).map fun op => (op.eval fstH.frame).toNat))).represents =
      true := by
  obtain ⟨paramsOk, _⟩ := ofSig_parts q.convOk
  have gArgs :=
    grows_argsWords g.low.scope q.cCall q.conv.params args g.low.before (q.argCode, q.words) q.a₃
      q.argsLow
  have gHid :=
    grows_hiddenOf g.low.scope sig q.conv.result g.low.dest q.a₃ q.hidden q.a₄ q.hiddenLow
  have hb := (q.gOk.run s).before
  have hStart :=
    Before.start (c := ⟨pe.run s, g.low, g.chk, .call callee sig args, g.st s, g.fst s⟩) hb q.tyEq
  obtain ⟨fstA', aw⟩ :=
    argsWords_holds ⟨hStart.inv, ⟨g.chk.ctx, hb.agrees, q.argsChecked⟩, ⟨0, paramsOk⟩, q.evalArgs s⟩
      q.argsLow
  have hfstA : fstA = fstA' := reaches_det rfl hrA aw.reach
  have invA := (aw.fresh.inv hStart.inv).realloc (hStart.inv.allocated.grow gArgs)
  rw [hfstA] at hrH
  obtain ⟨freshH, hpw⟩ := hidden_onlyFresh (q.gOk.ct.inv .left).scopeWidth q.hiddenLow hrH
  have sound := (hb.sound _ (visits_self _ _ _)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, q.evalArgs s] at sound
  have hwords :
    q.words.map (fun op => (op.eval fstH.frame).toNat) =
      q.words.map (fun op => (op.eval fstA'.frame).toNat) :=
    List.map_congr_left fun op hop => congrArg BitVec.toNat (freshH.operand (aw.below op hop))
  have holdsA := aw.holds
  rw [← hwords] at holdsA
  obtain ⟨w', hp', hcv⟩ :=
    callView_holds (c := ⟨pe.run s, g.low.scope, q.a₄, (g.st s).tick, fstH⟩)
      ((freshH.inv invA).realloc (invA.allocated.grow gHid)) (call :=
      ⟨q.cCall, ⟨sig.params, .unit⟩, ⟨q.conv.params, .none⟩, q.vals s,
        q.words.map fun op => (op.eval fstH.frame).toNat, []⟩)
      ⟨by
        simp [Convention.ofSig, paramsOk, ResultClass.ofTy, Ty.holdsRef, bind, Except.bind, pure,
          Except.pure],
        holdsA, by simp [HiddenWords], sound.2⟩
  have hp_eq :
    (g.st s).tick.passArgs sig.params (q.vals s) = (g.st s).passArgs sig.params (q.vals s) := by
    simpa [Core.State.tick, Core.State.addSteps] using
      Core.State.addSteps_passArgs (st := g.st s) (d := 1) sig.params (q.vals s)
  rw [hp_eq, q.passArgs s] at hp'
  obtain rfl := Option.some.inj hp'
  have hcv' := congrArg CallView.represents hcv
  simp only [callView, List.nil_append, Lower.paramWords, Bool.and_eq_true] at hcv'
  obtain ⟨hcvL, _⟩ := hcv'
  obtain ⟨hcvLL, _⟩ := hcvL
  rw [List.map_append, hpw]
  exact hcvLL.2

/-- Callee Flat leakage equality for a direct Millipede function call. -/
private theorem callStmt_fn_calleeLeak {pe sym sig args} {g : ExpCtx pe (.call (.fn sym) sig args)}
    {f : Side → Flat.State 64} (q : CallExecCtx g) (hworld : ∀ s, (f s).world = (g.st s).world)
    (hview :
      ∀ s,
        (argsView .w64 (f s).mem q.conv.params sig.params (q.passed s)
              (Lower.paramWords q.conv
                ((q.hidden.words ++ q.words).map fun op =>
                  (op.eval (f s).frame).toNat))).represents =
          true) :
    (pe.lctx .left).fnLeak sym (f .left).world
          ((q.hidden.words ++ q.words).map (·.eval (f .left).frame)) (f .left).mem =
        (pe.lctx .right).fnLeak sym (f .right).world
          ((q.hidden.words ++ q.words).map (·.eval (f .right).frame)) (f .right).mem ∧
      (pe.lctx .left).fnLeak sym (f .left).world
          ((q.hidden.words ++ q.words).map (·.eval (f .left).frame)) (f .left).mem ≠
        none := by
  have t₁ := typed_of_coreEq (q.gOk.rctx.envEq .left) (q.gOk.run .left).typed _ (visits_self _ _ _)
  have t₂ :=
    typed_of_coreEq (q.gOk.rctx.envEq .right) (q.gOk.run .right).typed _ (visits_self _ _ _)
  obtain ⟨_, hcl, _⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using q.gOk.hchk)
  simp only [callLabel] at hcl
  cases hown : (pe.lctx .left).labels (.fn sym) with
  | none => simp [hown, LabelCheck.refuse] at hcl
  | some own =>
    obtain ⟨ls, hls, hcl⟩ := exBind_ok (by simpa only [hown] using hcl)
    split at hcl
    · simp [LabelCheck.refuse] at hcl
    split at hcl
    · simp [LabelCheck.refuse] at hcl
    rename_i hslices
    split at hcl
    · simp [LabelCheck.refuse] at hcl
    rename_i hflows
    let inst := instOf own.paramTreesList ls
    have hsfit : slicesFit own.slices sig.params = true := by simpa using hslices
    have hflows' : flowsAll ls (own.paramTreesList.map (·.at inst)) = true := by simpa using hflows
    exact
      q.gOk.rctx.fcallees.fns sym sig (by simp [Lower.callSites]) (f .left).world (f .right).world
        (q.passed .left) (q.passed .right)
        ((q.hidden.words ++ q.words).map (·.eval (f .left).frame))
        ((q.hidden.words ++ q.words).map (·.eval (f .right).frame)) (f .left).mem (f .right).mem
        q.conv (own.paramTreesList.map (·.at inst)) own.slices q.convOk
        (by
          rw [← flowsAll_length hflows']
          exact argLabels_length hls)
        (by
          simp only [slicesFit, Bool.and_eq_true] at hsfit
          exact of_decide_eq_true hsfit.1)
        (fun _ h' => by
          rw [hown] at h'
          cases h'
          exact ⟨inst, rfl, rfl⟩)
        (fun h' => by
          rw [hown] at h'
          cases h')
        (q.gOk.ct.rel.passed_agree (s :=
          ⟨.w64, .fn sym, sig, args, q.vals .left, q.vals .right, q.passed .left, q.passed .right,
            ls, own.paramTreesList.map (·.at inst)⟩)
          ⟨t₂, rfl, hls, hflows', q.evalArgs .left, q.evalArgs .right, q.passArgs .left,
            q.passArgs .right⟩)
        (ShapeAgree.congr (fun k => (LabelSound.slicesFit_iff hsfit k).symm)
          (q.gOk.ct.rel.passed_shape (s :=
            ⟨.w64, .fn sym, sig, args, q.vals .left, q.vals .right, q.passed .left, q.passed .right,
              ls⟩)
            ⟨t₁, t₂, hls, q.evalArgs .left, q.evalArgs .right, q.passArgs .left,
              q.passArgs .right⟩))
        (by
          rw [hworld .left, hworld .right]
          exact q.gOk.ct.rel.world)
        (by simpa [List.map_map, Function.comp_def] using hview .left)
        (by simpa [List.map_map, Function.comp_def] using hview .right)

/-- Direct Millipede function calls emit equal Flat leakage traces. -/
private theorem callStmt_sameLeak_fn {pe sym sig args f f'}
    {g : ExpCtx pe (.call (.fn sym) sig args)} (q : CallExecCtx g)
    (hfnEq :
      (pe.lctx .left).fnLeak sym (f .left).world
          ((q.hidden.words ++ q.words).map (·.eval (f .left).frame)) (f .left).mem =
        (pe.lctx .right).fnLeak sym (f .right).world
          ((q.hidden.words ++ q.words).map (·.eval (f .right).frame)) (f .right).mem)
    (hfnNe :
      (pe.lctx .left).fnLeak sym (f .left).world
          ((q.hidden.words ++ q.words).map (·.eval (f .left).frame)) (f .left).mem ≠
        none)
    (hr : PairReaches (fun s => (pe.lctx s).ctx) q.callStmt f f') :
    SameLeak pe.lctx q.callStmt f := by
  rw [← (M.pure_ok.1 q.stmtLow).1] at hr ⊢
  obtain ⟨out, hout⟩ :=
    Side.choose (P := fun s (o : CallOutcome 64) =>
      (pe.lctx s).ctx.env sym (f s).world ((q.hidden.words ++ q.words).map (·.eval (f s).frame))
            (f s).mem =
          some o ∧
        o.results.length = q.dsts.length)
      fun s => by
      obtain ⟨n, hn⟩ := hr s
      cases n with
      | zero => simp [Flat.exec] at hn
      | succ _ =>
        simp only [Flat.exec, Flat.execSimple] at hn
        cases he :
          (pe.lctx s).ctx.env sym (f s).world ((q.hidden.words ++ q.words).map (·.eval (f s).frame))
            (f s).mem with
        | none =>
          rw [he] at hn
          cases hn
        | some o => exact ⟨o, rfl, (finishCall_normal_eq (by rwa [he] at hn)).len⟩
  cases hl₁ :
    (pe.lctx .left).fnLeak sym (f .left).world
      ((q.hidden.words ++ q.words).map (·.eval (f .left).frame)) (f .left).mem with
  | none => exact absurd hl₁ hfnNe
  | some sub =>
    have hl₂ := hfnEq.symm.trans hl₁
    exact
      ⟨fun _ => Nat.succ 0, by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, (hout .left).1, (hout .right).1,
          (hout .left).2, (hout .right).2, hl₁, hl₂, ↓reduceIte, Bool.false_eq_true,
          Option.map_some],
        by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, (hout .left).1, (hout .left).2, hl₁,
          ↓reduceIte, Bool.false_eq_true, Option.map_some, Option.isSome_some]⟩

/-- Proof-only paired outcome witness for an extern C call or syscall. -/
private structure ExtCallOut (lctx : Side → Flat.LeakCtx 64) (dsts : List Nat)
    (r : Side → Option (CallOutcome 64)) (out : Side → CallOutcome 64) (ev : Side → Event) :
    Prop where
  /-- call result equals `some (out s)` on each side -/
  res : ∀ s, r s = some (out s)
  /-- result word count matches `dsts.length` on each side -/
  len : ∀ s, (out s).results.length = dsts.length
  /-- last world event is `ev s` on each side -/
  head : ∀ s, (out s).world.reverse.head? = some (ev s)
  /-- public projection of `ev` agrees across sides -/
  evEq : publicEvent (lctx .left).labels (ev .left) = publicEvent (lctx .right).labels (ev .right)

/-- Extracts paired `ExtCallOut` witnesses from paired `.normal` `Flat.finishCall` outcomes. -/
private theorem callStmt_ext_out {pe callee sig args dsts r g} {f f' : Side → Flat.State 64}
    (hg : (g : ExpCtx pe (.call callee sig args)).Ok)
    (hfin :
      ∀ s, Flat.finishCall (f s) dsts ((r : Side → Option (CallOutcome 64)) s) = .normal (f' s))
    (hworld : ∀ s, (f' s).world = (g.out s).state.world)
    (happend : ∀ s, ∃ ev, (g.out s).state.world = (g.st s).world ++ [ev]) :
    ∃ out ev, ExtCallOut pe.lctx dsts r out ev := by
  obtain ⟨out, hout⟩ :=
    Side.choose (P := fun s o => r s = some o) fun s => by
      cases hr : r s with
      | none =>
        have hf := hfin s
        simp [hr, Flat.finishCall] at hf
      | some o => exact ⟨o, rfl⟩
  have fc := fun s => finishCall_normal_eq (by simpa [hout s] using hfin s)
  obtain ⟨ev, hev⟩ := Side.choose happend
  have hw_eq :
    publicEvent (pe.lctx .left).labels (ev .left) =
      publicEvent (pe.lctx .left).labels (ev .right) := by
    have hpre := hg.ct.rel.world
    have hpost := hg.lock.rel.world
    rw [hev .left, hev .right] at hpost
    simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hpre hpost
    rw [hpre] at hpost
    exact (List.cons.inj (List.append_cancel_left hpost)).1
  exact
    ⟨out, ev, hout, fun s => (fc s).len, fun s => by
      rw [(fc s).world.symm.trans (hworld s), hev s]
      simp, by rwa [← hg.ct.hsl]⟩

/-- Extern C calls and syscalls emit equal Flat leakage traces via `callStmt_ext_out`. -/
private theorem callStmt_sameLeak_ext {pe callee sig args f f'}
    {g : ExpCtx pe (.call callee sig args)} (q : CallExecCtx g)
    (hworld : ∀ s, (f' s).world = (q.rc s).world)
    (hr : PairReaches (fun s => (pe.lctx s).ctx) q.callStmt f f') (hne : ∀ sym, callee ≠ .fn sym) :
    SameLeak pe.lctx q.callStmt f := by
  have hw : ∀ sd, (f' sd).world = (g.out sd).state.world := fun sd => by
    simpa [q.outEq sd, Outcome.value] using hworld sd
  have happ : ∀ sd, ∃ ev, (g.out sd).state.world = (g.st sd).world ++ [ev] := fun sd => by
    cases callee with
    | fn sym => exact absurd rfl (hne sym)
    | externC _
    | syscall _ =>
      simpa [q.outEq sd, Outcome.value] using
        callExtern_world_append (by simpa [Core.Ctx.call] using q.call sd)
  have hstep : ∀ s, ∃ n, Flat.exec (pe.lctx s).ctx (n + 1) q.callStmt (f s) = .normal (f' s) :=
    fun s => by
    obtain ⟨n, hn⟩ := hr s
    cases n with
    | zero => simp [Flat.exec] at hn
    | succ n => exact ⟨n, hn⟩
  cases callee with
  | fn sym => exact absurd rfl (hne sym)
  | externC sym =>
    have hstmt := (M.pure_ok.1 q.stmtLow).1
    rw [← hstmt] at hstep ⊢
    obtain ⟨_, _, ho⟩ :=
      callStmt_ext_out (f := f) (f' := f') (dsts := q.dsts) (r := fun sd =>
        (pe.lctx sd).ctx.env sym (f sd).world
          ((q.hidden.words ++ q.words).map (·.eval (f sd).frame)) (f sd).mem)
        q.gOk
        (fun s => by
          obtain ⟨_, hn⟩ := hstep s
          simpa [Flat.exec, Flat.execSimple] using hn)
        hw happ
    exact
      ⟨fun _ => Nat.succ 0, by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, ho.res .left, ho.res .right, ho.len .left,
          ho.len .right, ho.head .left, ho.head .right, ho.evEq, ↓reduceIte],
        by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, ho.res .left, ho.len .left, ho.head .left,
          ↓reduceIte, Option.isSome_some]⟩
  | syscall num =>
    obtain ⟨d, _, hsc⟩ := callStmt_syscall_dst q
    rw [hsc] at hstep ⊢
    obtain ⟨_, _, ho⟩ :=
      callStmt_ext_out (f := f) (f' := f') (dsts := [d]) (r := fun sd =>
        (pe.lctx sd).ctx.syscalls.perform (pe.lctx sd).ctx.oracle (f sd).world (f sd).mem
          ((Flat.Operand.imm num :: q.words).map (·.eval (f sd).frame)))
        q.gOk
        (fun s => by
          obtain ⟨_, hn⟩ := hstep s
          simpa [Flat.exec, Flat.execSimple] using hn)
        hw happ
    exact
      ⟨fun _ => Nat.succ 0, by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, ho.res .left, ho.res .right, ho.len .left,
          ho.len .right, List.length_singleton, ho.head .left, ho.head .right, ho.evEq, ↓reduceIte],
        by
        simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, ho.res .left, ho.len .left,
          List.length_singleton, ho.head .left, ↓reduceIte, Option.isSome_some]⟩

/-- The post-call mask, result store, and hidden copy-out sequence is `SafeFlat`. -/
private theorem call_exec_safeTail {pe callee sig args pubH} {g : ExpCtx pe (.call callee sig args)}
    (q : CallExecCtx g) (sho : SafeHiddenOut (.ofDest g.low.dest) pubH q.a₄ g.low.dest q.hidden) :
    SafeFlat pubH (seqs [maskOf .w64 sig.result q.dsts, q.resultCode, q.hidden.copyOut])
      (pubH.clear (destWrites g.low.dest)) := by
  have gStmt :=
    grows_callStmtOf g.low.scope callee q.hidden.words q.words q.dsts q.a₅ q.callStmt q.a₆ q.stmtLow
  obtain ⟨_, resOk⟩ := q.resLow
  refine
    (safe_maskOf (ty := sig.result) sho.bounded q.dstsGe).seq
      ((safe_resultCodeOf (SlotSet.bounded_mono sho.bounded (Nat.le_trans q.a₄Le gStmt.slots))
            sho.destPub resOk).seq
        ?_)
  have hidOk := q.hiddenLow
  cases hcr : q.conv.result with
  | hidden _ =>
    obtain ⟨_, _, ht⟩ := mBind_ok (by simpa only [hiddenOf, hcr] using hidOk)
    obtain ⟨_, _, hm⟩ := mBind_ok ht.2
    obtain ⟨_, _, hc⟩ := mBind_ok (freshSlot_bind_ok hm.2)
    obtain ⟨hh, _⟩ := M.pure_ok.1 hc.2
    have hhd : q.hidden.dest = .none := by rw [← hh]
    exact
      sho.safeCopyOut.weaken (fun k hk => ⟨hk, by simp [hhd, destWrites]⟩) (fun _ _ h' => h')
        fun _ h' => h'
  | none
  | words _ _ =>
    obtain ⟨hh, _⟩ := M.pure_ok.1 (by simpa [hiddenOf, hcr] using hidOk)
    rw [← hh]
    exact .skip

/-- Executing the 6-stage lowered call sequence once Core arguments, call, and write-back succeed
yields `g.Goal`. -/
private theorem call_exec_sameLeak {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (q : CallExecCtx g) : g.Goal := by
  have hg := q.gOk
  have hsw := (hg.ct.inv .left).scopeWidth
  obtain ⟨fstEnd, hfn⟩ :=
    Side.choose (P := fun s m =>
      Reaches (pe.run s).flat g.low.code (g.fst s) m ∧ m.world = (q.rc s).world) fun s => by
      obtain ⟨fuel, hf⟩ := (hg.run s).finish
      dsimp only [ExpCtx.spec] at hf
      rw [q.outEq s] at hf
      obtain ⟨m, hm⟩ := finish_normal_inv hf
      exact ⟨m, ⟨fuel, hm.eq⟩, hm.inv.world⟩
  have gArgs :=
    grows_argsWords g.low.scope q.cCall q.conv.params args g.low.before (q.argCode, q.words) q.a₃
      q.argsLow
  have sfArgs := safe_argsWords (pub := .ofDest g.low.dest) hsw hg.hd.bounded q.argsLow
  obtain ⟨pubH, sho⟩ :=
    safe_hiddenOf (pub := .ofDest g.low.dest)
      ⟨hsw, SlotSet.bounded_mono hg.hd.bounded gArgs.slots, fun _ _ hdp => by simp [hdp],
        fun x hdp => Nat.lt_of_lt_of_le (hg.hd.2 x hdp) gArgs.slots⟩
      q.hiddenLow
  have sfTail := call_exec_safeTail q sho
  have hholds : ∀ s, LabelSound.Holds g.cells (g.st s) :=
    Side.both hg.ct.rel.holds₁ hg.ct.rel.holds₂
  refine
    ⟨by
      rw [q.outEq .left, q.outEq .right]
      simpa [RefAgree, Outcome.value] using
        hg.ct.refAgree.of_keepsRefs fun s => call_keepsRefs q s (hholds s),
      by
      rw [q.codeEq]
      refine
        CtTail.withTick
          (CtTail.seq_safe sfArgs (hg.hd.frameAgree hg.ct.dataAddrEq) fun fstA rA hagA =>
            CtTail.seq_safe sho.safeCode hagA fun fstH rH hagH hr => ?_)
          fun s => by
          rw [← q.codeEq]
          exact hg.ct.reach s (hfn s).1
      obtain ⟨fstC, hseqC⟩ := Side.choose fun s => Reaches.seq_inv (hr s)
      have hw : ∀ s, (fstC s).world = (q.rc s).world := fun s =>
        (SafeFlat.reaches_world sfTail (hseqC s).2).symm.trans (hfn s).2
      have slCall : SameLeak pe.lctx q.callStmt fstH := by
        cases callee with
        | fn
          _ =>
          have hfn :=
            callStmt_fn_calleeLeak q
              (fun s =>
                (SafeFlat.reaches_world sho.safeCode (rH s)).trans
                  ((SafeFlat.reaches_world sfArgs (rA s)).trans (hg.ct.inv s).tick.world))
              (fun s => call_mkView q (hg.ct.unreach s (rA s)) (hg.ct.unreach s (rH s)))
          exact callStmt_sameLeak_fn q hfn.1 hfn.2 fun s => (hseqC s).1
        | externC _ => exact callStmt_sameLeak_ext q hw (fun s => (hseqC s).1) nofun
        | syscall _ => exact callStmt_sameLeak_ext q hw (fun s => (hseqC s).1) nofun
      have hfrm := fun s => callStmt_step_frame q (hseqC s).1
      have hagC : FrameAgree pubH fstC :=
        ⟨(hfrm .left).1.trans (hagH.1.trans (hfrm .right).1.symm), fun k hk =>
          ((hfrm .left).2 k (sho.bounded k hk)).trans
            ((hagH.2 k hk).trans ((hfrm .right).2 k (sho.bounded k hk)).symm)⟩
      exact
        SameLeak.seq_normal ⟨fun s => (hseqC s).1, slCall⟩
          (CtTail.of_safeFlat sfTail hagC fun s => (hseqC s).2)⟩

/-- Unpacks paired argument evaluation and `passArgs` for `.call callee sig args`. -/
private theorem call_eval_args {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (hg : g.Ok) :
    ∃ vp : Side → List Val × List Val,
      ∀ s,
        List.mapM (Atom.eval .w64 (g.st s).cells) args = some (vp s).1 ∧
          (g.st s).passArgs sig.params (vp s).1 = some (vp s).2 :=
  Side.choose (P := fun s (x : List Val × List Val) =>
    List.mapM (Atom.eval .w64 (g.st s).cells) args = some x.1 ∧
      (g.st s).passArgs sig.params x.1 = some x.2)
    fun s => by
    have ev := (hg.run s).eval
    simp only [Exp.eval, hg.width s] at ev
    cases hv : List.mapM (Atom.eval .w64 (g.st s).cells) args <;> simp [hv] at ev
    rename_i v
    cases hp : (g.st s).passArgs sig.params v <;> simp [hp] at ev
    rename_i p
    exact ⟨⟨v, p⟩, rfl, hp⟩

/-- Function, extern, and syscall invocations preserve `RefAgree` and `SameLeak`. -/
private theorem call_sameLeak {pe : PairEnv} {callee : Callee} {sig : Sig} {args : List Atom} :
    SameLeakHyp pe (.call callee sig args) := fun g hg => by
  obtain ⟨tyEq, checked⟩ := typed_call (hg.run .left).before.typed
  obtain ⟨callCode, _, callOk⟩ :=
    mBind_ok (by simpa only [lowerExp_call] using (hg.run .left).before.lowered)
  obtain ⟨codeEq, _⟩ := M.pure_ok.1 callOk.2
  have hcLow := callOk.1
  unfold Millipede.Lower.lowerCall at hcLow
  rw [(hg.ct.inv .left).scopeWidth] at hcLow
  cases convOk : Convention.ofSig .w64 sig with
  | error _ => simp [convOk, M.bind_ok, M.refuse_ok] at hcLow
  | ok conv =>
    obtain ⟨_, _, hconv⟩ := mBind_ok (by simpa only [convOk] using hcLow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hconv.1
    obtain ⟨aw, a₃, argsOk⟩ := mBind_ok hconv.2
    rcases aw with ⟨argCode, words⟩
    obtain ⟨hidden, a₄, hidOk⟩ := mBind_ok argsOk.2
    obtain ⟨dsts, a₅, dstsM⟩ := mBind_ok hidOk.2
    obtain ⟨callStmt, a₆, stmtOk⟩ := mBind_ok dstsM.2
    obtain ⟨resultCode, a₇, resOk⟩ := mBind_ok stmtOk.2
    obtain ⟨callEq, _⟩ := M.pure_ok.1 resOk.2
    obtain ⟨dstsEq, a5Eq⟩ := freshSlots_range conv.resultWords dstsM.1
    obtain ⟨vp, hvp⟩ := call_eval_args hg
    obtain ⟨rs, hrs⟩ :=
      Side.choose (P := fun s (x : CallResult × Core.State) =>
        (pe.run s).core.call callee sig (vp s).2 (g.st s).world = some x.1 ∧
          (g.st s).writeBack sig.params (vp s).1 x.1.finals = some x.2 ∧
          Outcome.value x.1.result
              { x.2 with
                world := x.1.world, steps := (g.st s).steps + 1 } =
            g.out s)
        fun s => by
        have ev := (hg.run s).eval
        simp only [Exp.eval, hg.width s, (hvp s).1, (hvp s).2] at ev
        cases hc : (pe.run s).core.call callee sig (vp s).2 (g.st s).world <;> simp [hc] at ev
        obtain ⟨st', hwb, hout⟩ := ev
        exact ⟨⟨_, st'⟩, rfl, hwb, hout⟩
    exact
      call_exec_sameLeak
        ⟨hg, conv,
          match callee with
          | .externC _ => true
          | _ => false,
          argCode, callStmt, resultCode, words, hidden, dsts, a₃, a₄, a₅, a₆, fun s => (rs s).2,
          fun s => (vp s).1, fun s => (vp s).2, fun s => (rs s).1, fun s => (hrs s).2.2.symm, tyEq,
          checked, convOk, by cases callee <;> exact argsOk.1, hidOk.1, fun d hm => by
          rw [dstsEq] at hm
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm
          omega, by
          rw [a5Eq]
          exact Nat.le_add_right _ _, stmtOk.1, ⟨a₇, resOk.1⟩, by rw [← codeEq, ← callEq], fun s =>
          (hvp s).1, fun s => (hvp s).2, fun s => (hrs s).1, fun s => (hrs s).2.1⟩

mutual
/-- Structural induction establishes `SameLeakHyp pe e` for every Core expression `e`. -/
private theorem exp_sameLeak {pe : PairEnv} (e : Exp) : SameLeakHyp pe e := by
  cases e with
  | brk =>
    exact
      leaf_sf (fun h => (Exp.eval_leaf trivial h).1) fun _ _ h => ⟨_, safe_jump_code (.inl rfl) h⟩
  | cont =>
    exact
      leaf_sf (fun h => (Exp.eval_leaf trivial h).1) fun _ _ h => ⟨_, safe_jump_code (.inr rfl) h⟩
  | atom _ =>
    exact fun g hg =>
      ⟨leaf_refAgree hg.ct fun s => (Exp.eval_leaf trivial (hg.run s).eval).1,
        of_safeFlat hg (safe_atom_code hg.ct (hg.run .left).before.lowered hg.hd)⟩
  | ret _ =>
    exact leaf_sf (fun h => (Exp.eval_leaf trivial h).1) fun w b h => ⟨_, safe_ret_code w b h⟩
  | un _ _ _ =>
    exact leaf_sf (fun h => (Exp.eval_leaf trivial h).1) fun w b h => ⟨_, safe_un_code w b h⟩
  | len _ =>
    exact leaf_sf (fun h => (Exp.eval_leaf trivial h).1) fun w b h => ⟨_, safe_len_code w b h⟩
  | mk _ _ =>
    exact leaf_sf (fun h => (Exp.eval_leaf trivial h).1) fun w b h => ⟨_, safe_mk_code w b h⟩
  | ctor _ _ _ =>
    exact leaf_sf (fun h => (Exp.eval_leaf trivial h).1) fun w b h => ⟨_, safe_ctor_code w b h⟩
  | bin _op _t _a _b => exact bin_sameLeak
  | checked _op _t _a _b => exact checked_sameLeak
  | read _ => exact read_sameLeak
  | call _c _s _a => exact call_sameLeak
  | seq a b => exact seq_sameLeak (exp_sameLeak a) (exp_sameLeak b)
  | ite _ t e => exact ite_sameLeak (exp_sameLeak t) (exp_sameLeak e)
  | assign _ rhs => exact assign_sameLeak (exp_sameLeak rhs)
  | borrow _e _p
  | borrow2 _e _p
  | slice _e _p _l _h =>
    intro g hg
    have hchk := hg.hchk
    simp [LabelCheck.ctCheck, LabelCheck.refuse] at hchk
  | letIn _ bound body => exact letIn_sameLeak (exp_sameLeak bound) (exp_sameLeak body)
  | matchEnum _ arms => exact matchEnum_sameLeak (arms_sameLeak_all arms)
  | switch _ _ arms dflt => exact switch_sameLeak (arms_sameLeak_all arms) (exp_sameLeak dflt)
  | loop _ty _lo _hi _lim body => exact loop_sameLeak (exp_sameLeak body)
/-- Structural induction lifts `exp_sameLeak` over `ExpList` arms. -/
private theorem arms_sameLeak_all {pe : PairEnv} : (arms : ExpList) → SameLeakArmsHyp pe arms
  | .nil => trivial
  | .cons a rest => ⟨exp_sameLeak a, arms_sameLeak_all rest⟩
end

/-- Constant-time lowering leakage equivalence holds for any Core expression `e`. -/
public theorem lowerExp_sameLeak {pe : PairEnv} (e : Exp) : SameLeakHyp pe e :=
  exp_sameLeak e

end Millipede.LowerCt
