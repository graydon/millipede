module

public import Millipede.Compile.LowerCtStep
import Millipede.Meta.ProofTactics

/-!
# Constant-time leakage-equivalence lemmas for Core expressions

Proves `lowerExp_sameLeak` by structural induction over Core expressions using the `CtTail` and
expression-level step combinators from `Millipede.Compile.LowerCtStep`.

## Theorem map

* Pure `SafeFlat` leaves: `safeFlat_leaf_sameLeak` (covering `.brk`, `.cont`, `.atom`, `.ret`,
  `.un`, `.len`, `.mk`, and `.ctor`).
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

/-- Lowered code of `.atom a` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_atom_code {cs : CtState} {low : Lowered} {a : Atom} (ct : CtInv cs)
    (hlow : lowerExp cs.scope (.atom a) low.dest cs.alloc = .ok (low.code, low.after))
    (hd : DestAgree cs.alloc low.dest cs.fst₁ cs.fst₂) :
    SafeFlat (ctPub cs.scope low.dest) low.code
      ((ctPub cs.scope low.dest).clear (destWrites low.dest)) := by
  obtain ⟨resS, a₁, hsrc⟩ := mBind_ok (by simpa only [lowerExp_atom] using hlow)
  rcases resS with ⟨c₁, src, ty⟩
  obtain ⟨c₂, a₂, hcp⟩ := mBind_ok hsrc.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  have hso :=
    safe_atomSrc_step (pub := ctPub cs.scope low.dest) (ctPub_bounded ct.inv₁.allocated hd) hsrc.1
  have hcp64 : Lower.copy .w64 ty src low.dest a₁ = .ok (c₂, a₂) := by
    rw [← ct.inv₁.scopeWidth]
    exact hcp.1
  rw [← hcode]
  exact
    (SafeFlatBr.seq .tick
          (.seq hso.safe
            (safe_copy
              ⟨hso.bounded, fun _ _ hs => by
                subst hs
                simp, fun _ _ hdp => hso.le _ (by simp [hdp]), fun _ _ g hs hdg => by
                subst hs
                have ha := hso.memSlot _ _ rfl
                have hg := hd.2 g hdg
                omega⟩
              hcp64))).weaken_post
      fun k ⟨hk, hne⟩ => ⟨hso.le k hk, hne⟩

/-- Proof-only operand-lowering and public-slot premises for `safe_un_step`. -/
private structure SafeUnIn (pub : SlotSet) (scope : Lower.Scope) (alloc mid : Alloc) (dest : Dest)
    (c : Flat.Stmt) (opA : Flat.Operand) (atom : Atom) : Prop where
  /-- scope width is 64-bit -/
  width64 : scope.width = .w64
  /-- public slot set is bounded by `alloc.nextSlot` -/
  bounded : pub.Bounded alloc.nextSlot
  /-- public slot set equals `ctPub scope dest` -/
  pubEq : pub = ctPub scope dest
  /-- lowering `atom` succeeds with `(c, opA)` -/
  opLow : Lower.atomOperand scope atom alloc = .ok ((c, opA), mid)

/-- Shared `SafeFlat` wrapper for unary operator code generation into `dest`. -/
private theorem safe_un_step {pub scope alloc mid after dest code c opA outTy atom make}
    (hin : SafeUnIn pub scope alloc mid dest c opA atom)
    (hmake : ∀ t, SafeFlat pub (make t) (pub.set t False))
    (hl :
      (do
            return seqs [.tick 1, c, ← toDest scope.width (.scalar outTy) dest make] : M Flat.Stmt)
          mid =
        .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  obtain ⟨td, a₂, htd⟩ := mBind_ok hl
  obtain ⟨hcd, _⟩ := M.pure_ok.1 htd.2
  rw [← hcd]
  exact
    .seq .tick
      (.seq (safe_atomOperand hin.width64 hin.bounded hin.opLow)
        (safe_toDest
          ⟨SlotSet.bounded_mono hin.bounded (grows_atomOperand' hin.opLow).slots, fun _ _ hd => by
            simp [hin.pubEq, hd], hmake⟩
          (by
            rw [← hin.width64]
            exact htd.1)))

/-- Lowered code of `.un op ty a` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_un_code {pub scope alloc after dest code op ty atom} (hsw : scope.width = .w64)
    (hb : pub.Bounded alloc.nextSlot) (hpub : pub = ctPub scope dest)
    (hlow : lowerExp scope (.un op ty atom) dest alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  have hnw : ∀ sc : Core.Scalar, ¬(scope.width.bytes < sc.bytes scope.width) := fun sc => by
    rw [hsw]
    cases sc <;> decide
  obtain ⟨res, mid, hop⟩ :=
    mBind_ok (by simpa only [lowerExp_un, lowerUn, hnw ty, ↓reduceIte] using hlow)
  rcases res with ⟨c, opA⟩
  have htail := hop.2
  simp only [hnw, ↓reduceIte] at htail
  have hin : SafeUnIn pub scope alloc mid dest c opA atom := ⟨hsw, hb, hpub, hop.1⟩
  have hmov : ∀ t, SafeFlat pub (.mov t opA) (pub.set t False) := fun t =>
    SafeFlatBr.mov.weaken_post fun k hk => by
      by_cases h : k = t <;> simp [h] at hk ⊢
      exact hk
  cases op with
  | not => cases ty <;> exact safe_un_step hin (fun _ => SafeFlatBr.bin_nvl rfl) htail
  | toU8W => exact safe_un_step hin (fun _ => SafeFlatBr.bin_nvl rfl) htail
  | toU8
  | conv _ => exact safe_un_step hin hmov htail
  | convW target =>
    refine safe_un_step hin (fun t => ?_) htail
    rw [hsw]
    exact
      (safe_convWNarrow target t opA).weaken_post fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢
        exact hk
  | toU64
  | toUsize =>
    cases ty <;>
      first
      | exact safe_un_step hin hmov htail
      |
        exact
          safe_un_step hin
            (fun _ => by
              simpa [hsw, show Width.w64.bits = 64 from rfl] using
                SafeFlatBr.bin_nvl (op := .band) rfl)
            htail

/-- Lowered code of `.len p` is `SafeFlat` into `ctPub` cleared of destination writes. -/
private theorem safe_len_code {pub scope alloc after dest code p} (hsw : scope.width = .w64)
    (hb : pub.Bounded alloc.nextSlot) (hpub : pub = ctPub scope dest)
    (hlow : lowerExp scope (.len p) dest alloc = .ok (code, after)) :
    SafeFlat pub code (pub.clear (destWrites dest)) := by
  rw [hpub] at hb ⊢
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_len, lowerLen] using hlow)
  rcases r with ⟨_, rloc, rty⟩
  have htail := hres.2
  dsimp only at htail
  have hcopy :
    ∀ {src : Src} {a' : Alloc},
      (do
              return seqs [.tick 1, ← copy scope.width (.scalar .usize) src dest] : M Flat.Stmt)
            a' =
          .ok (code, after) →
        alloc.nextSlot ≤ a'.nextSlot →
        (∀ a o, src ≠ .mem a o) →
        SafeFlat (ctPub scope dest) code ((ctPub scope dest).clear (destWrites dest)) := by
    intro src a' h hle hnm
    obtain ⟨cp, a₂, hcp⟩ := mBind_ok h
    obtain ⟨hcd, _⟩ := M.pure_ok.1 hcp.2
    rw [← hcd]
    exact
      .seq .tick
        (safe_copy
          ⟨SlotSet.bounded_mono hb hle, fun a o hs => absurd hs (hnm a o), fun _ _ h => by
            simp [ctPub, h], fun a o _ hs _ => absurd hs (hnm a o)⟩
          (by
            rw [← hsw]
            exact hcp.1))
  cases rty with
  | slice _ _ =>
    cases rloc with
    | pair _ => exact hcopy htail (grows_resolvePlace' hres.1).slots (by rintro _ _ ⟨⟩)
    | _ => exact (M.refuse_ok.1 htail).elim
  | arr _ n =>
    by_cases hbig : 2 ^ scope.width.bits ≤ n
    · exact (mRefuse_bind_ok (by simpa only [hbig, ↓reduceIte] using htail)).elim
    · exact
        hcopy (by simpa only [hbig, ↓reduceIte] using htail) (grows_resolvePlace' hres.1).slots
          (by rintro _ _ ⟨⟩)
  | _ => exact (M.refuse_ok.1 htail).elim

/-- Lowered code of `.mk ty args` is `SafeFlat` into `ctPub`. -/
private theorem safe_mk_code {pub scope alloc after dest code ty args} (hsw : scope.width = .w64)
    (hb : pub.Bounded alloc.nextSlot) (hpub : pub = ctPub scope dest)
    (hlow : lowerExp scope (.mk ty args) dest alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  simp only [lowerExp_mk, lowerMk] at hlow
  cases hdest : dest with
  | none =>
    obtain ⟨hcode, _⟩ := M.pure_ok.1 (by simpa only [hdest] using hlow)
    rw [← hcode]
    exact .tick
  | mem a o =>
    have ha_pub : pub a := by simp [hpub, hdest]
    obtain ⟨ao, _, hmd⟩ := mBind_ok (by simpa only [hdest, memDest] using hlow)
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
    obtain ⟨zero, a₂, hzero⟩ := mBind_ok hrest
    obtain ⟨writes, a₃, hwrites⟩ := mBind_ok hzero.2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hwrites.2
    rw [← hcode]
    refine
      SafeFlatBr.seqs_cons .tick
        (SafeFlatBr.seqs_cons
          (safe_zeroBytes ha_pub (by simpa [hsw, show Width.w64.bytes = 8 by rfl] using hzero.1))
          (safe_mapM (SlotSet.bounded_mono hb (grows_zeroBytes' hzero.1).slots)
            (fun elem ai w ao hbi hw => ?_) hwrites.1))
    obtain ⟨rS, a₁', hsrc⟩ := mBind_ok hw
    rcases rS with ⟨_, src, _⟩
    obtain ⟨cp, a₂', hcp⟩ := mBind_ok hsrc.2
    obtain ⟨hcd, ha₂⟩ := M.pure_ok.1 hcp.2
    rw [← hcd, ← ha₂]
    exact safe_atomSrc_copy ⟨hsw, hbi, ha_pub⟩ hsrc.1 hcp.1
  | _ => exact (mRefuse_bind_ok (by simpa only [hdest, memDest] using hlow)).elim

/-- Lowered code of `.ctor ty tag pay` is `SafeFlat` into `pub`. -/
private theorem safe_ctor_code {pub scope alloc after dest code ty tag pay}
    (hsw : scope.width = .w64) (hb : pub.Bounded alloc.nextSlot) (hpub : pub = ctPub scope dest)
    (hlow : lowerExp scope (.ctor ty tag pay) dest alloc = .ok (code, after)) :
    SafeFlat pub code pub := by
  simp only [lowerExp_ctor, lowerCtor] at hlow
  cases hdest : dest with
  | none =>
    obtain ⟨hcode, _⟩ := M.pure_ok.1 (by simpa only [hdest] using hlow)
    rw [← hcode]
    exact .tick
  | mem a o =>
    have ha_pub : pub a := by simp [hpub, hdest]
    obtain ⟨ao, _, hmd⟩ := mBind_ok (by simpa only [hdest, memDest] using hlow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
    cases ty with
    | enum payloads _ =>
      have hr := mPure_bind_ok hmd.2
      cases hget : payloads.get? tag with
      | none => exact (mRefuse_bind_ok (by simpa only [hget] using hr)).elim
      | some pty =>
        have hr2 := mPure_bind_ok (by simpa only [hget] using hr)
        split at hr2
        · exact (mRefuse_bind_ok hr2).elim
        · obtain ⟨zero, a₂, hzero⟩ := mBind_ok hr2
          obtain ⟨tw, a₃, hacc⟩ := mBind_ok hzero.2
          obtain ⟨resS, a₄, hsrc⟩ := mBind_ok hacc.2
          rcases resS with ⟨_, src, _⟩
          obtain ⟨wr, a₅, hwr⟩ := mBind_ok hsrc.2
          obtain ⟨hcode, _⟩ := M.pure_ok.1 hwr.2
          obtain ⟨_, ha₃⟩ := accessOf_ok hacc.1
          rw [ha₃] at hsrc
          have hsc :=
            (safe_atomSrc_copy
                ⟨hsw, SlotSet.bounded_mono hb (grows_zeroBytes' hzero.1).slots, ha_pub⟩ hsrc.1
                hwr.1).1
          dsimp only at hcode
          rw [← hcode]
          exact
            .seq .tick
              (.seq
                (safe_zeroBytes ha_pub
                  (by simpa [hsw, show Width.w64.bytes = 8 by rfl] using hzero.1))
                (.seq (.store (w := tw) ha_pub) hsc))
    | _ => exact (mRefuse_bind_ok hmd.2).elim
  | _ => exact (mRefuse_bind_ok (by simpa only [hdest, memDest] using hlow)).elim

/-- All pure `SafeFlat` leaf expressions (`.brk`, `.cont`, `.atom`, `.ret`, `.un`, `.len`, `.mk`,
`.ctor`) preserve `RefAgree` and `SameLeak`. -/
private theorem safeFlat_leaf_sameLeak {pe : PairEnv} {e : Exp}
    (hcase :
      e = .brk ∨
        e = .cont ∨
        (∃ a, e = .atom a) ∨
        (∃ a, e = .ret a) ∨
        (∃ op ty a, e = .un op ty a) ∨
        (∃ p, e = .len p) ∨ (∃ ty args, e = .mk ty args) ∨ (∃ ty tag pay, e = .ctor ty tag pay)) :
    SameLeakHyp pe e := fun g hg => by
  refine
    ⟨by
      rcases hcase with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, _, rfl⟩ <;>
        exact
          leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1
            (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  let pub := ctPub g.low.scope g.low.dest
  have hsw := hg.ct.inv₁.scopeWidth
  have hb : pub.Bounded g.low.before.nextSlot := ctPub_bounded hg.ct.inv₁.allocated hg.hd
  have hlow := hg.r₁.before.lowered
  rcases hcase with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨op, ty, a, rfl⟩ | ⟨p, rfl⟩ |
    ⟨ty, args, rfl⟩ | ⟨ty, tag, pay, rfl⟩
  · simp only [lowerExp_brk] at hlow
    split at hlow
    · obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
      exact
        of_safeFlat (post := pub) hg
          (by
            rw [← hcode]
            exact .seq .tick (.br fun _ => False.elim))
    · exact (M.refuse_ok.1 hlow).elim
  · simp only [lowerExp_cont] at hlow
    split at hlow
    · obtain ⟨hcode, _⟩ := M.pure_ok.1 hlow
      exact
        of_safeFlat (post := pub) hg
          (by
            rw [← hcode]
            exact .seq .tick (.br fun _ => False.elim))
    · exact (M.refuse_ok.1 hlow).elim
  · exact of_safeFlat hg (safe_atom_code hg.ct hlow hg.hd)
  · rcases mBind_ok (by simpa only [lowerExp_ret] using hlow) with ⟨⟨_, src, _⟩, a₁, hsrc⟩
    obtain ⟨rc, a₂, hret⟩ := mBind_ok hsrc.2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 hret.2
    have hso := safe_atomSrc_step (pub := pub) hb hsrc.1
    exact
      of_safeFlat hg
        (by
          rw [← hcode]
          exact
            .seq .tick
              (.seq hso.safe
                (safe_emitReturn (post := pub) (src := src)
                  ⟨hsw, hso.bounded, fun _ hr => by
                    dsimp only [ExpCtx.ctState] at hr
                    exact hso.le _ (by simp [pub, hr]), fun _ _ hs => by simp [hs]⟩
                  hret.1)))
  · exact of_safeFlat hg (safe_un_code hsw hb rfl hlow)
  · exact of_safeFlat hg (safe_len_code hsw hb rfl hlow)
  · exact of_safeFlat hg (safe_mk_code hsw hb rfl hlow)
  · exact of_safeFlat hg (safe_ctor_code hsw hb rfl hlow)

/-! ## Binary, checked, read, and `refBound` expressions -/

/-- Proof-only lowering breakdown for `.bin op ty lhs rhs`. -/
private structure BinLowered {pe op ty lhs rhs} (g : ExpCtx pe (.bin op ty lhs rhs)) (resTy : Ty)
    (c1 c2 c3 : Flat.Stmt) (a b : Flat.Operand) (a₁ a₂ a₃ : Alloc) : Prop where
  /-- lowering the left operand produces `(c1, a)` -/
  lhsLow : Lower.atomOperand g.low.scope lhs g.low.before = .ok ((c1, a), a₁)
  /-- lowering the right operand produces `(c2, b)` -/
  rhsLow : Lower.atomOperand g.low.scope rhs a₁ = .ok ((c2, b), a₂)
  /-- lowering the destination write produces `c3` -/
  destLow : toDest .w64 resTy g.low.dest (fun t => binCode .w64 op ty t a b) a₂ = .ok (c3, a₃)
  /-- full code equals `.tick 1` followed by `c1`, `c2`, `c3` -/
  codeEq : seqs [.tick 1, c1, c2, c3] = g.low.code

/-- Variable-latency branch of `bin_sameLeak`, where `ctCheck` forces both operands to be public. -/
private theorem bin_varLatency_sameLeak {pe op ty lhs rhs resTy c1 c2 c3 a b a₁ a₂ a₃}
    {g : ExpCtx pe (.bin op ty lhs rhs)} (hg : g.Ok) (hvl : LabelCheck.isVarLatencyOp op = true)
    (hbl : BinLowered g resTy c1 c2 c3 a b a₁ a₂ a₃) :
    SameLeak pe.lctx₁ pe.lctx₂ g.low.code g.fst₁ g.fst₂ := by
  obtain ⟨ll, hll, hchk⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  obtain ⟨lr, hlr, hchk⟩ := exBind_ok hchk
  simp only [hvl, Bool.true_and] at hchk
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
  cases ha₁ : lhs.evalScalar .w64 g.st₁.cells ty <;> simp [ha₁] at ev₁
  cases hb₁ : rhs.evalScalar .w64 g.st₁.cells ty <;> simp [hb₁] at ev₁
  cases ha₂ : lhs.evalScalar .w64 g.st₂.cells ty <;> simp [ha₂] at ev₂
  cases hb₂ : rhs.evalScalar .w64 g.st₂.cells ty <;> simp [hb₂] at ev₂
  obtain ⟨_, _, hout₁⟩ := ev₁
  obtain ⟨_, _, hout₂⟩ := ev₂
  obtain ⟨ta⟩ :=
    twoAtom_pub_reaches hg.ct.tick hg.hd ⟨hbl.lhsLow, hbl.rhsLow⟩ ⟨hll, hlr, hns.1, hns.2, ha₁, hb₁⟩
  let pub := twoAtomPub g.low.dest a b
  have hsf :=
    safe_toDest (pub := pub) (dest := g.low.dest)
      ⟨ta.out.bounded, fun _ _ h => by simp [pub, twoAtomPub, h], fun t =>
        (safe_binCode (op := op) (ty := ty) (t := t) a b (fun _ => ta.out.readsA)
              (fun _ => ta.out.readsB)).weaken_post
          fun k hk => by
          by_cases h : k = t <;> simp [h] at hk ⊢
          exact hk⟩
      hbl.destLow
  exact
    CtTail.runTick hbl.codeEq.symm (hg.r₁.reachesNormal hout₁.symm hg.ct.ctx₁)
      (hg.r₂.reachesNormal hout₂.symm hg.ct.ctx₂) fun _ _ =>
      CtTail.seq_step ta.out.step₁
        (CtTail.seq_step ta.out.step₂ (CtTail.of_safeFlat hsf ta.out.agree))

/-- Binary scalar operations `.bin op ty lhs rhs` preserve `RefAgree` and `SameLeak`. -/
private theorem bin_sameLeak {pe : PairEnv} {op : Core.BinOp} {ty : Core.Scalar} {lhs rhs : Atom} :
    SameLeakHyp pe (.bin op ty lhs rhs) := fun g hg => by
  refine
    ⟨leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1 (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  have hsw := hg.ct.inv₁.scopeWidth
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨r1, a₁, h1⟩ :=
    mBind_ok (by simpa only [lowerExp_bin, lowerBin, hnw, ↓reduceIte] using hg.r₁.before.lowered)
  rcases r1 with ⟨c1, a⟩
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  rcases r2 with ⟨c2, b⟩
  obtain ⟨c3, a₃, h3⟩ := mBind_ok h2.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 h3.2
  have h3_64 := h3.1
  rw [hsw] at h3_64
  by_cases hvl : LabelCheck.isVarLatencyOp op = true
  · exact bin_varLatency_sameLeak hg hvl ⟨h1.1, h2.1, h3_64, hcode⟩
  · let pub := ctPub g.low.scope g.low.dest
    have hb : pub.Bounded g.low.before.nextSlot := ctPub_bounded hg.ct.inv₁.allocated hg.hd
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
                      (safe_binCode (op := op) (ty := ty) (t := t) a b (fun hv => absurd hv hvl)
                            (fun hv => absurd hv hvl)).weaken_post
                        fun k hk => by
                        by_cases h : k = t <;> simp [h] at hk ⊢
                        exact hk⟩
                    h3_64))))

/-- Proof-only premises for `checked_comp_safe`, bundling operand publicity and the lowered
computation block. -/
private structure CheckedCompIn (op : CheckedOp) (ty : Core.Scalar) (a₂ after : Alloc)
    (a b : Flat.Operand) (addr off : Nat) (code : Flat.Stmt) (cont : Flat.Stmt → M Flat.Stmt) :
    Prop where
  /-- left operand reads from the combined public set -/
  readsA : Operand.readsIn (twoAtomPub (.mem addr off) a b) a
  /-- right operand reads from the combined public set -/
  readsB : Operand.readsIn (twoAtomPub (.mem addr off) a b) b
  /-- lowered checked-operation continuation succeeds -/
  lowered :
    (match op with
        | .add =>
          let limit := ty.size .w64 - 1
          pure
              (seqs
                [.bin a₂.nextSlot .add a b,
                  if limit + 1 = 2 ^ Width.w64.bits then
                    .bin (a₂.nextSlot + 1) .ult (.slot a₂.nextSlot) a
                  else .bin (a₂.nextSlot + 1) .ult (.imm limit) (.slot a₂.nextSlot)]) >>=
            cont
        | .sub => pure (seqs [.bin a₂.nextSlot .sub a b, .bin (a₂.nextSlot + 1) .ult a b]) >>= cont
        | .mul =>
          let limit := ty.size .w64 - 1
          if limit + 1 = 2 ^ Width.w64.bits then do
            let q ← freshSlot
            let nz ← freshSlot
            pure
                  (seqs
                    [.bin a₂.nextSlot .mul a b, .bin q .udiv (.slot a₂.nextSlot) a,
                      .bin (a₂.nextSlot + 1) .ne (.slot q) b, .bin nz .ne a (.imm 0),
                      .bin (a₂.nextSlot + 1) .band (.slot (a₂.nextSlot + 1)) (.slot nz)]) >>=
                cont
          else
            pure
                (seqs
                  [.bin a₂.nextSlot .mul a b,
                    .bin (a₂.nextSlot + 1) .ult (.imm limit) (.slot a₂.nextSlot)]) >>=
              cont)
        { a₂ with nextSlot := a₂.nextSlot + 2 } =
      Except.ok (code, after)

/-- The checked-arithmetic computation block is `SafeFlat` when both operands are public. -/
private theorem checked_comp_safe {op : CheckedOp} {ty : Core.Scalar} {a₂ after : Alloc}
    {a b addr off code} {cont : Flat.Stmt → M Flat.Stmt}
    (h : CheckedCompIn op ty a₂ after a b addr off code cont) :
    ∃ comp a₆,
      (SafeFlat (twoAtomPub (.mem addr off) a b) comp
            (((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1)) ∧
          a₂.nextSlot + 2 ≤ a₆.nextSlot) ∧
        cont comp a₆ = .ok (code, after) := by
  have ha := h.readsA
  have hb := h.readsB
  have hlow := h.lowered
  have ha1 := Operand.readsIn_add a₂.nextSlot ha
  have hb1 := Operand.readsIn_add a₂.nextSlot hb
  cases op with
  | add =>
    refine ⟨_, _, ⟨.seq (SafeFlatBr.bin_pub ha hb) ?_, Nat.le_refl _⟩, mPure_bind_ok hlow⟩
    split
    · exact SafeFlatBr.bin_pub (by simp) ha1
    · exact SafeFlatBr.bin_pub (by simp) (by simp)
  | sub =>
    exact
      ⟨_, _, ⟨.seq (SafeFlatBr.bin_pub ha hb) (SafeFlatBr.bin_pub ha1 hb1), Nat.le_refl _⟩,
        mPure_bind_ok hlow⟩
  | mul =>
    dsimp only at hlow
    split at hlow
    · have hnz := freshSlot_bind_ok (freshSlot_bind_ok hlow)
      refine
        ⟨_, _,
          ⟨(SafeFlatBr.seq (SafeFlatBr.bin_pub ha hb)
                  (.seq (SafeFlatBr.bin_pub (by simp) ha1)
                    (.seq (SafeFlatBr.bin_pub (by simp) (Operand.readsIn_add _ hb1))
                      (.seq
                        (SafeFlatBr.bin_pub (Operand.readsIn_add _ (Operand.readsIn_add _ ha1))
                          (by simp))
                        (SafeFlatBr.bin_pub (by simp) (by simp)))))).weaken_post
              fun _ hk =>
              hk.elim Or.inl fun h =>
                h.elim (fun h => .inr (.inr (.inr (.inr (.inl h))))) fun h =>
                  .inr (.inr (.inr (.inr (.inr h)))),
            Nat.le_add_right _ 2⟩,
          mPure_bind_ok hnz⟩
    · exact
        ⟨_, _,
          ⟨.seq (SafeFlatBr.bin_pub ha hb) (SafeFlatBr.bin_pub (by simp) (by simp)), Nat.le_refl _⟩,
          mPure_bind_ok hlow⟩

/-- The checked-arithmetic memory-result tail is `SafeFlat`. -/
private theorem checked_mem_tail_safe {a₂ : Alloc} {ty a b addr off a₆ a₇ a₉ comp zero cp tw}
    (hb : (twoAtomPub (.mem addr off) a b).Bounded a₂.nextSlot)
    (hco :
      SafeFlat (twoAtomPub (.mem addr off) a b) comp
          (((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1)) ∧
        a₂.nextSlot + 2 ≤ a₆.nextSlot)
    (hzero :
      zeroBytes Width.w64.bytes ((Ty.result .unit (.scalar ty)).size .w64) addr off a₆ =
        .ok (zero, (a₇ : Alloc)))
    (hcp :
      copy .w64 (.scalar ty) (.word (.slot a₂.nextSlot))
          (.mem addr
            (off +
              Layout.payloadOffset .w64
                (TyList.shapes .w64 (.cons (.scalar ty) (.cons .unit .nil)))))
          a₇ =
        .ok (cp, (a₉ : Alloc))) :
    SafeFlat (twoAtomPub (.mem addr off) a b)
      (seqs
        [comp, zero,
          .ite (.slot (a₂.nextSlot + 1)) (.store (tw : Flat.Width) (.slot addr) off (.imm 1))
            (seqs [.store tw (.slot addr) off (.imm 0), cp])])
      ((((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1)).clear
        (destWrites (.mem addr off))) := by
  let pub' := ((twoAtomPub (.mem addr off) a b).add a₂.nextSlot).add (a₂.nextSlot + 1)
  have hb_pub' : pub'.Bounded a₆.nextSlot :=
    SlotSet.bounded_mono
      (SlotSet.bounded_add (SlotSet.bounded_add hb (Nat.le_refl _)) (Nat.le_refl _)) hco.2
  have haddr' : pub' addr := by simp [pub', twoAtomPub]
  have hcp_sf :=
    safe_copy
      ⟨SlotSet.bounded_mono hb_pub' (grows_zeroBytes' hzero).slots, by rintro _ _ ⟨⟩, fun _ _ heq =>
        by
        cases heq
        exact haddr', by rintro _ _ _ ⟨⟩ _⟩
      hcp
  exact
    .seq hco.1
      (.seq (safe_zeroBytes haddr' (by simpa [show Width.w64.bytes = 8 by rfl] using hzero))
        (.ite (by simp)
          ((SafeFlatBr.store (show Operand.readsIn pub' (.slot addr) from haddr')).weaken_post
            fun _ h' => h'.1)
          (.seq (.store (show Operand.readsIn pub' (.slot addr) from haddr')) hcp_sf)))

/-- Proof-only publicity premises for `checked_mem_sameLeak`. -/
private structure CheckedMemPub (cells : List LabelCheck.Cell) (lhs rhs : Atom)
    (ll lr : LabelTree) : Prop where
  /-- left operand label -/
  labelL : atomLabel cells lhs = .ok ll
  /-- right operand label -/
  labelR : atomLabel cells rhs = .ok lr
  /-- left operand is public -/
  pubL : ll.isSecret = false
  /-- right operand is public -/
  pubR : lr.isSecret = false

/-- Memory-destination branch of `checked_sameLeak`, where both operands are public. -/
private theorem checked_mem_sameLeak {pe op ty lhs rhs ll lr addr off}
    {g : ExpCtx pe (.checked op ty lhs rhs)} (hg : g.Ok) (hdest : g.low.dest = .mem addr off)
    (hpub : CheckedMemPub g.cells lhs rhs ll lr) :
    SameLeak pe.lctx₁ pe.lctx₂ g.low.code g.fst₁ g.fst₂ := by
  have hsw := hg.ct.inv₁.scopeWidth
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hsw]
    cases ty <;> decide
  obtain ⟨r1, a₁, h1⟩ :=
    mBind_ok
      (by simpa only [lowerExp_checked, lowerChecked, hnw, ↓reduceIte] using hg.r₁.before.lowered)
  rcases r1 with ⟨c1, a⟩
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  rcases r2 with ⟨c2, b⟩
  simp only [hdest] at h2
  obtain ⟨ao, _, hmd⟩ := mBind_ok (by simpa only [memDest, hsw] using h2.2)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmd.1
  have hlow1 := freshSlot_bind_ok hmd.2
  have hcomp := freshSlot_bind_ok hlow1
  rw [hsw] at hcomp
  dsimp only at hcomp
  rw [Nat.add_assoc] at hcomp
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
  cases ha₁ : lhs.evalScalar .w64 g.st₁.cells ty <;> simp [ha₁] at ev₁
  cases hb₁ : rhs.evalScalar .w64 g.st₁.cells ty <;> simp [hb₁] at ev₁
  cases ha₂ : lhs.evalScalar .w64 g.st₂.cells ty <;> simp [ha₂] at ev₂
  cases hb₂ : rhs.evalScalar .w64 g.st₂.cells ty <;> simp [hb₂] at ev₂
  obtain ⟨_, _, hout₁⟩ := ev₁
  obtain ⟨_, _, hout₂⟩ := ev₂
  have hdM : DestAgree g.low.before (.mem addr off) g.fst₁ g.fst₂ := by
    rw [← hdest]
    exact hg.hd
  obtain ⟨ta⟩ :=
    twoAtom_pub_reaches hg.ct.tick hdM ⟨h1.1, h2.1⟩
      ⟨hpub.labelL, hpub.labelR, hpub.pubL, hpub.pubR, ha₁, hb₁⟩
  obtain ⟨comp, a₆, hco⟩ :=
    checked_comp_safe (op := op) (ty := ty) (a₂ := a₂) (cont := _)
      ⟨ta.out.readsA, ta.out.readsB, hcomp⟩
  obtain ⟨zero, a₇, hzero⟩ := mBind_ok hco.2
  obtain ⟨tw, a₈, hacc⟩ := mBind_ok hzero.2
  obtain ⟨cp, a₉, hcp⟩ := mBind_ok hacc.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  obtain ⟨_, rfl⟩ := accessOf_ok hacc.1
  exact
    CtTail.runTick hcode.symm (hg.r₁.reachesNormal hout₁.symm hg.ct.ctx₁)
      (hg.r₂.reachesNormal hout₂.symm hg.ct.ctx₂) fun _ _ =>
      CtTail.seq_step ta.out.step₁
        (CtTail.seq_step ta.out.step₂
          (CtTail.of_safeFlat (checked_mem_tail_safe (tw := tw) ta.out.bounded hco.1 hzero.1 hcp.1)
            ta.out.agree))

/-- Checked arithmetic `.checked op ty lhs rhs` preserves `RefAgree` and `SameLeak`. -/
private theorem checked_sameLeak {pe : PairEnv} {op : CheckedOp} {ty : Core.Scalar}
    {lhs rhs : Atom} : SameLeakHyp pe (.checked op ty lhs rhs) := fun g hg => by
  refine
    ⟨leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1 (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  have hsw := hg.ct.inv₁.scopeWidth
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hsw]
    cases ty <;> decide
  have hll_hlr :
    ∃ ll,
      atomLabel g.cells lhs = .ok ll ∧
        ∃ lr, atomLabel g.cells rhs = .ok lr ∧ ll.isSecret = false ∧ lr.isSecret = false := by
    have hlowOk := hg.hlow
    simp only [ctLowerOk] at hlowOk
    cases h1 : atomLabel g.cells lhs <;> cases h2 : atomLabel g.cells rhs <;>
      simp [h1, h2] at hlowOk
    exact ⟨_, rfl, _, rfl, hlowOk⟩
  obtain ⟨ll, hll, hrest⟩ := hll_hlr
  obtain ⟨lr, hlr, hns⟩ := hrest
  obtain ⟨r1, a₁, h1⟩ :=
    mBind_ok
      (by simpa only [lowerExp_checked, lowerChecked, hnw, ↓reduceIte] using hg.r₁.before.lowered)
  rcases r1 with ⟨c1, a⟩
  obtain ⟨r2, a₂, h2⟩ := mBind_ok h1.2
  rcases r2 with ⟨c2, b⟩
  cases hdest : g.low.dest with
  | none =>
    simp only [hdest] at h2
    obtain ⟨hcode, _⟩ := M.pure_ok.1 h2.2
    let pub := ctPub g.low.scope g.low.dest
    have hb : pub.Bounded g.low.before.nextSlot := ctPub_bounded hg.ct.inv₁.allocated hg.hd
    exact
      of_safeFlat hg
        (by
          rw [← hcode]
          exact
            .seq .tick
              (.seq (safe_atomOperand hsw hb h1.1)
                (safe_atomOperand hsw (SlotSet.bounded_mono hb (grows_atomOperand' h1.1).slots)
                  h2.1)))
  | mem addr off => exact checked_mem_sameLeak hg hdest ⟨hll, hlr, hns.1, hns.2⟩
  | _ =>
    simp only [hdest] at h2
    exact (mRefuse_bind_ok (by simpa only [memDest] using h2.2)).elim

/-- Proof-only paired `OneRun` premises for `read_core_sameLeak`. -/
private structure ReadRunsIn (cs : CtState) (low : Lowered) (chk : Checked) (place : Core.Place)
    (v₁ v₂ : Val) : Prop where
  /-- lowered scope matches `cs.scope` -/
  scopeEq : low.scope = cs.scope
  /-- initial allocator matches `cs.alloc` -/
  beforeEq : low.before = cs.alloc
  /-- first `OneRun` reading `place` -/
  r₁ : OneRun ⟨cs.pr.run₁, low, chk, .read place, cs.st₁, cs.fst₁, ⟨.normal v₁, cs.st₁.tick⟩⟩
  /-- second `OneRun` reading `place` -/
  r₂ : OneRun ⟨cs.pr.run₂, low, chk, .read place, cs.st₂, cs.fst₂, ⟨.normal v₂, cs.st₂.tick⟩⟩

/-- Proof-only public place-label and destination agreement premises for `read_core_sameLeak`. -/
private structure ReadPlaceOk (cs : CtState) (low : Lowered) (place : Core.Place) (pl : PlaceLabel)
    (path : Path) : Prop where
  /-- `viewPlace` assigns label `pl` to `place` -/
  viewOk : viewPlace cs.cells place = .ok pl
  /-- all indices in `place` are public -/
  pubIdx : pl.index = false
  /-- `place` resolves to `path` in the first state -/
  resolve₁ : place.resolve .w64 cs.st₁ = some path
  /-- destination agrees before the read -/
  destAgree : DestAgree cs.alloc low.dest cs.fst₁ cs.fst₂

/-- Reading a place with a public index path emits equal leakage traces. -/
private theorem read_core_sameLeak {cs low chk place pl path v₁ v₂} (ct : CtInv cs)
    (hruns : ReadRunsIn cs low chk place v₁ v₂) (hpl : ReadPlaceOk cs low place pl path) :
    SameLeak cs.pr.lctx₁ cs.pr.lctx₂ low.code cs.fst₁ cs.fst₂ := by
  have hlow := hruns.r₁.before.lowered
  rw [hruns.scopeEq, hruns.beforeEq] at hlow
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_read] using hlow)
  obtain ⟨cp, a₂, hcp⟩ := mBind_ok hres.2
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hcp.2
  obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using hruns.r₁.before.typed)
  have hag_s : Agrees cs.scope chk.ctx := by simpa [← hruns.scopeEq] using hruns.r₁.before.agrees
  obtain ⟨m₁, m₂, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨chk.ctx, place, r, mid, pty, path⟩) place ct.tick
      ⟨⟨hag_s, hres.1, hpty, (Core.Place.resolve_addSteps _ cs.st₁ 1 place).trans hpl.resolve₁⟩,
        rfl, hpl.viewOk, hpl.pubIdx⟩
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct hpl.destAgree (grows_resolvePlace' hres.1) pok
  have hcp64 : Lower.copy .w64 r.ty r.loc.src low.dest mid = .ok (cp, a₂) := by
    have hc := hcp.1
    rw [ct.inv₁.scopeWidth] at hc
    cases hloc : r.loc <;> simpa [hloc, Loc.src, not_isWide_w64] using hc
  let pub := (SlotSet.ofDest low.dest).or (.ofLoc r.loc)
  have hsf :=
    safe_copy (pub := pub)
      ⟨hb_pub, fun a o hs => by
        cases hloc : r.loc <;> simp [hloc, Loc.src] at hs
        simp [pub, hloc, hs.1], fun _ _ h' => by simp [pub, h'], fun a o g hs hdg => by
        cases hloc : r.loc <;> simp [hloc, Loc.src] at hs
        have hty_eq := resolvePlace_ty hag_s place hres.1 hpty
        have hfits :=
          (hruns.r₁.before.dest pty
              (by
                have ht := hruns.r₁.before.typed
                simp only [Check.typeOf, hpty, bind, Except.bind, pure, Except.pure,
                  Except.ok.injEq] at ht
                exact ht.symm)).fits
        rw [hdg] at hfits
        have ⟨ex, el, hsp⟩ : ∃ ex el, pty = .slice ex el := by
          cases pty <;>
            first
            | exact ⟨_, _, rfl⟩
            | simp [destFits, not_isWide_w64] at hfits
        subst hsp
        have hat := pok.found₁.at_
        rw [hloc] at hat
        obtain ⟨_, hh, hty_h⟩ := hat
        rcases ct.inv₁.pathValue hh with ⟨_, v, _, bytes, enc, _⟩
        have henc :
          Ty.encodeIn .w64 (homeIn cs.pr.run₁ cs.scope) (.slice ex el) v = some bytes := by
          simpa [hty_h.1, hty_eq] using enc
        simp [Ty.encodeIn] at henc⟩
      hcp64
  exact
    CtTail.runTick hcode.symm (hruns.r₁.reachesNormal rfl ct.ctx₁)
      (hruns.r₂.reachesNormal rfl ct.ctx₂) fun _ _ =>
      CtTail.seq_step (pok.step ct.tick) (CtTail.of_safeFlat hsf hag)

/-- Place reads `.read p` preserve `RefAgree` and `SameLeak`. -/
private theorem read_sameLeak {pe : PairEnv} {p : Core.Place} : SameLeakHyp pe (.read p) :=
  fun g hg => by
  refine
    ⟨leaf_refAgree hg.ct (Exp.eval_leaf trivial hg.r₁.eval).1 (Exp.eval_leaf trivial hg.r₂.eval).1,
      ?_⟩
  obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hpl_idx
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
  cases hp₁ : p.resolve .w64 g.st₁ <;> simp [hp₁] at ev₁
  rename_i path₁
  cases hg₁ : g.st₁.get path₁ <;> simp [hg₁] at ev₁
  rename_i v₁
  cases hp₂ : p.resolve .w64 g.st₂ <;> simp [hp₂] at ev₂
  rename_i path₂
  cases hg₂ : g.st₂.get path₂ <;> simp [hg₂] at ev₂
  rename_i v₂
  exact
    read_core_sameLeak hg.ct
      ⟨rfl, rfl, by simpa only [ExpCtx.spec₁, ← ev₁, Outcome.value] using hg.r₁, by
        simpa only [ExpCtx.spec₂, ← ev₂, Outcome.value] using hg.r₂⟩
      ⟨viewPlace_of_placeLabel' hpl, by simpa using hpl_idx, hp₁, hg.hd⟩

/-- Shared inputs and proof assumptions for reference-bound initializer lemmas. This mixes data and
proof evidence. -/
private structure RefBoundIn (cs : CtState) where
  /-- reference-bound initializer expression -/
  bound : Exp
  /-- lowered initializer metadata -/
  low : Lowered
  /-- type-check and borrow-check metadata -/
  chk : Checked
  /-- first Core outcome -/
  out₁ : Core.Outcome
  /-- second Core outcome -/
  out₂ : Core.Outcome
  /-- scope matches `cs.scope` -/
  scopeEq : low.scope = cs.scope
  /-- initial allocator matches `cs.alloc` -/
  beforeEq : low.before = cs.alloc
  /-- first run executes `bound` -/
  r₁ : OneRun ⟨cs.pr.run₁, low, chk, bound, cs.st₁, cs.fst₁, out₁⟩
  /-- second run executes `bound` -/
  r₂ : OneRun ⟨cs.pr.run₂, low, chk, bound, cs.st₂, cs.fst₂, out₂⟩
  /-- destination agrees before `bound` -/
  destAgree : DestAgree cs.alloc low.dest cs.fst₁ cs.fst₂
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
  sameLeak : SameLeak cs.pr.lctx₁ cs.pr.lctx₂ req.low.code cs.fst₁ cs.fst₂
  /-- first Core outcome produces `v` -/
  val₁ : req.out₁ = .value v cs.st₁.tick
  /-- second Core outcome produces `v` -/
  val₂ : req.out₂ = .value v cs.st₂.tick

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

/-- Proof-only prefix steps and base-slot agreement premises for `refBound_slice_tail`. -/
private structure SliceTailPre {cs : CtState} (req : RefBoundIn cs) (r : Resolved)
    (a₁ a₃ a₄ : Alloc) (c1 c2 : Flat.Stmt) (l h : Flat.Operand) (bSlot : Nat)
    (m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂ : Flat.State 64) : Prop where
  /-- place-resolution step -/
  placeStep :
    StepSameLeak cs.pr.lctx₁ cs.pr.lctx₂ r.code { cs.fst₁ with cost := cs.fst₁.cost + 1 }
      { cs.fst₂ with cost := cs.fst₂.cost + 1 } m₁₀ m₂₀
  /-- two-atom step for the `lo` and `hi` bounds -/
  twoAtom : TwoAtomOut cs.pr a₁ a₃ req.low.dest c1 c2 l h m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂
  /-- base slot lies below `a₃.nextSlot` -/
  bSlotLt : bSlot < a₃.nextSlot
  /-- base slot agrees in both post-atom frames -/
  bSlotEq : m₁₂.frame.slots bSlot = m₂₂.frame.slots bSlot
  /-- allocator advances monotonically from `a₃` to `a₄` -/
  aLe : a₃.nextSlot ≤ a₄.nextSlot

/-- Proof-only tail lowering and base-computation safety premises for `refBound_slice_tail`. -/
private structure SliceTailOk {cs : CtState} (req : RefBoundIn cs) (r : Resolved) (a₄ : Alloc)
    (c1 c2 bc : Flat.Stmt) (l h : Flat.Operand) (bSlot bs : Nat) (el : Ty) (pub₄ : SlotSet) :
    Prop where
  /-- lowering the slice tail yields `(req.low.code, req.low.after)` -/
  lowered :
    sliceTailM cs.scope.width r.code c1 c2 l h req.low.dest (bc, bs, el) a₄ =
      .ok (req.low.code, req.low.after)
  /-- base-pointer computation `bc` is `SafeFlat` into `pub₄` -/
  safeBase : SafeFlat ((twoAtomPub req.low.dest l h).or (.ofSlot bSlot)) bc pub₄
  /-- `pub₄` preserves all previously public slots -/
  le : pub₄.Le ((twoAtomPub req.low.dest l h).or (.ofSlot bSlot))
  /-- resulting base slot `bs` is in `pub₄` -/
  bsPub : pub₄ bs

/-- Once the slice base pointer is established public, the shared slice tail emits equal leakage
traces and identical values. -/
private theorem refBound_slice_tail
    {cs req r a₁ a₃ a₄ c1 c2 bc l h bSlot bs el val pub₄ m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂} (ct : CtInv cs)
    (hpre : SliceTailPre req r a₁ a₃ a₄ c1 c2 l h bSlot m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂)
    (htail : SliceTailOk req r a₄ c1 c2 bc l h bSlot bs el pub₄)
    (hvals : req.out₁ = .value val cs.st₁.tick ∧ req.out₂ = .value val cs.st₂.tick) :
    ∃ v', RefBoundOut (cs := cs) req v' := by
  obtain ⟨rA, a₅, hac⟩ := mBind_ok (by simpa only [sliceTailM] using htail.lowered)
  rcases rA with ⟨ac, ptr⟩
  dsimp only at hac
  have hs1 := freshSlot_bind_ok hac.2
  have hs2 := freshSlot_bind_ok hs1
  have hs3 := freshSlot_bind_ok hs2
  obtain ⟨c3, a₉, hc3⟩ := mBind_ok hs3
  obtain ⟨hcode, _⟩ := M.pure_ok.1 hc3.2
  let pub₃ := (twoAtomPub req.low.dest l h).or (.ofSlot bSlot)
  have hb₃ : pub₃.Bounded a₃.nextSlot := fun k hk =>
    hk.elim (hpre.twoAtom.bounded k) fun heq => by
      subst heq
      exact hpre.bSlotLt
  obtain ⟨hac_sf, _⟩ :=
    safe_indexAddr (pub := pub₄) (by simpa using htail.bsPub)
      (by
        cases hlo : l with
        | imm _ => trivial
        | slot sl => exact htail.le sl (by simp [twoAtomPub, hlo]))
      hac.1
  have hc3_64 :
    copy .w64 (.slice false el) (.pair (a₅.nextSlot + 1)) req.low.dest
        { a₅ with nextSlot := a₅.nextSlot + 3 } =
      .ok (c3, a₉) := by
    rw [← ct.inv₁.scopeWidth]
    simpa [Nat.add_assoc] using hc3.1
  have hle5 : a₃.nextSlot ≤ a₅.nextSlot := Nat.le_trans hpre.aLe (grows_indexAddr' hac.1).slots
  have hsf :
    SafeFlat pub₃
      (seqs
        [bc, ac, .bin a₅.nextSlot .sub h l, .mov (a₅.nextSlot + 1) (.slot ptr),
          .mov (a₅.nextSlot + 1 + 1) (.slot a₅.nextSlot), c3])
      (pub₃.clear (destWrites req.low.dest)) :=
    .seq htail.safeBase
      (.seq (hac_sf.drop_add.weaken_post htail.le)
        (.seq ((SafeFlatBr.bin_nvl rfl).drop_noBr hb₃ hle5)
          (.seq (SafeFlatBr.mov.drop_noBr hb₃ (by omega))
            (.seq (SafeFlatBr.mov.drop_noBr hb₃ (by omega))
              (safe_copy
                ⟨SlotSet.bounded_mono hb₃ (Nat.le_trans hle5 (Nat.le_add_right _ 3)), by
                  rintro _ _ ⟨⟩, fun _ _ h' => by simp [twoAtomPub, h'], by rintro _a _o _g ⟨⟩ _⟩
                hc3_64)))))
  exact
    ⟨val,
      CtTail.runTick hcode.symm (req.r₁.reachesNormal hvals.1 ct.ctx₁)
        (req.r₂.reachesNormal hvals.2 ct.ctx₂) fun _ _ =>
        CtTail.seq_step hpre.placeStep
          (CtTail.seq_step hpre.twoAtom.step₁
            (CtTail.seq_step hpre.twoAtom.step₂
              (CtTail.of_safeFlat hsf
                (hpre.twoAtom.agree.or (FrameAgree.ofSlot hpre.twoAtom.agree.1 hpre.bSlotEq))))),
      hvals.1, hvals.2⟩

/-- Proof-only place and bound-lowering steps for `refBound_slice_base`. -/
private structure SliceBaseStep {cs : CtState} (req : RefBoundIn cs) (place : Core.Place)
    (r : Resolved) (a₁ a₃ : Alloc) (c1 c2 : Flat.Stmt) (l h : Flat.Operand)
    (m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂ : Flat.State 64) (path : Path) : Prop where
  /-- allocator grows across `resolvePlace` -/
  growsPlace : Alloc.Grows cs.alloc a₁
  /-- allocator grows across lowering `lo` and `hi` -/
  growsBounds : Alloc.Grows a₁ a₃
  /-- resolved base place evidence -/
  pok : PlaceOk cs.tick ⟨req.chk.ctx, place, r, a₁, r.ty, path⟩ m₁₀ m₂₀
  /-- lowered `lo` and `hi` operand evidence -/
  ta : TwoAtomOut cs.pr a₁ a₃ req.low.dest c1 c2 l h m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂

/-- Proof-only Core evaluation premises for `refBound_slice_base`. -/
private structure SliceBaseEval {cs : CtState} (req : RefBoundIn cs) (ex : Bool)
    (place : Core.Place) (lo hi : Atom) (path : Path) (lv hv : Nat) : Prop where
  /-- `req.bound` is `.slice ex place lo hi` -/
  boundEq : req.bound = .slice ex place lo hi
  /-- `place` resolves to `path` in the first state -/
  resolve₁ : place.resolve .w64 cs.st₁ = some path
  /-- `lo` evaluates to `lv` in the first state -/
  lo₁ : lo.evalScalar .w64 cs.st₁.cells .usize = some lv
  /-- `hi` evaluates to `hv` in the first state -/
  hi₁ : hi.evalScalar .w64 cs.st₁.cells .usize = some hv
  /-- `lo` evaluates to `lv` in the second state -/
  lo₂ : lo.evalScalar .w64 cs.st₂.cells .usize = some lv
  /-- `hi` evaluates to `hv` in the second state -/
  hi₂ : hi.evalScalar .w64 cs.st₂.cells .usize = some hv

/-- Proof-only array-shape and slice-tail lowering premises for `refBound_slice_arr`. -/
private structure SliceArrTail {cs : CtState} (req : RefBoundIn cs) (r : Resolved) (a₃ : Alloc)
    (c1 c2 : Flat.Stmt) (l h : Flat.Operand) (elem : Ty) (n a o : Nat) : Prop where
  /-- resolved place has array type `.arr elem n` -/
  tyEq : r.ty = .arr elem n
  /-- resolved place lives in memory at `(a, o)` -/
  locEq : r.loc = .mem a o
  /-- slice tail lowering succeeds -/
  tailLow :
    sliceTailM cs.scope.width r.code c1 c2 l h req.low.dest
        (.bin a₃.nextSlot .add (.slot a) (.imm o), a₃.nextSlot, elem)
        { a₃ with nextSlot := a₃.nextSlot + 1 } =
      .ok (req.low.code, req.low.after)

/-- Array-base branch of `refBound_slice_base`. -/
private theorem refBound_slice_arr
    {cs req ex place lo hi r a₁ a₃ c1 c2 l h m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂ path lv hv elem n a o}
    (ct : CtInv cs) (hstep : SliceBaseStep req place r a₁ a₃ c1 c2 l h m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂ path)
    (hev : SliceBaseEval req ex place lo hi path lv hv)
    (harr : SliceArrTail req r a₃ c1 c2 l h elem n a o) : ∃ v, RefBoundOut (cs := cs) req v := by
  have ev₁ := req.r₁.eval
  have ev₂ := req.r₂.eval
  have hres₂ := (Core.Place.resolve_addSteps _ cs.st₂ 1 place).symm.trans hstep.pok.resolve₂
  simp only [hev.boundEq, Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth, hev.resolve₁,
    hev.lo₁, hev.hi₁, hres₂, hev.lo₂, hev.hi₂] at ev₁ ev₂
  have hat₁ := hstep.pok.found₁.at_
  have hat₂ := hstep.pok.found₂.at_
  rw [harr.locEq] at hat₁ hat₂
  obtain ⟨_, hh₁, h1⟩ := hat₁
  obtain ⟨_, hh₂, h2⟩ := hat₂
  obtain ⟨_, gv₁, hl₁⟩ := arr_len_eq ct.inv₁ hh₁ (h1.1.trans harr.tyEq)
  obtain ⟨_, gv₂, hl₂⟩ := arr_len_eq ct.inv₂ hh₂ (h2.1.trans harr.tyEq)
  simp only [gv₁, hl₁] at ev₁
  simp only [gv₂, hl₂] at ev₂
  split at ev₁ <;> simp only [Option.some.injEq, reduceCtorEq] at ev₁
  rename_i hcond
  simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
  have ha_lt : a < a₁.nextSlot := (hstep.pok.found₁.below a (by simp [harr.locEq, locSlots])).1
  let pub₃ := (twoAtomPub req.low.dest l h).or (.ofSlot a)
  exact
    refBound_slice_tail ct
      ⟨hstep.pok.step ct.tick, hstep.ta, Nat.lt_of_lt_of_le ha_lt hstep.growsBounds.slots, by
        rw [hstep.ta.of₁.slots _ ha_lt, hstep.ta.of₂.slots _ ha_lt]
        exact hstep.pok.memEq _ o harr.locEq, Nat.le_succ _⟩
      ⟨harr.tailLow, SafeFlatBr.bin_pub (pub := pub₃) (by simp [pub₃]) (by simp), SlotSet.le_add _,
        by simp⟩
      ⟨ev₁.symm, ev₂.symm⟩

/-- Proof-only slice-shape and slice-tail lowering premises for `refBound_slice_subslice`. -/
private structure SliceSubTail {cs : CtState} (req : RefBoundIn cs) (r : Resolved) (a₃ : Alloc)
    (c1 c2 : Flat.Stmt) (l h : Flat.Operand) (sx : Bool) (elem : Ty) (f : Nat) : Prop where
  /-- resolved place has slice type `.slice sx elem` -/
  tyEq : r.ty = .slice sx elem
  /-- resolved place lives in slot pair `f` -/
  locEq : r.loc = .pair f
  /-- slice tail lowering succeeds -/
  tailLow :
    sliceTailM cs.scope.width r.code c1 c2 l h req.low.dest (.skip, f, elem) a₃ =
      .ok (req.low.code, req.low.after)

/-- Slice-base branch of `refBound_slice_base`. -/
private theorem refBound_slice_subslice
    {cs req ex place lo hi r a₁ a₃ c1 c2 l h m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂ path lv hv sx elem f}
    (ct : CtInv cs) (hstep : SliceBaseStep req place r a₁ a₃ c1 c2 l h m₁₀ m₂₀ m₁₁ m₂₁ m₁₂ m₂₂ path)
    (hev : SliceBaseEval req ex place lo hi path lv hv)
    (hsub : SliceSubTail req r a₃ c1 c2 l h sx elem f) : ∃ v, RefBoundOut (cs := cs) req v := by
  have ev₁ := req.r₁.eval
  have ev₂ := req.r₂.eval
  have hres₂ := (Core.Place.resolve_addSteps _ cs.st₂ 1 place).symm.trans hstep.pok.resolve₂
  simp only [hev.boundEq, Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth, hev.resolve₁,
    hev.lo₁, hev.hi₁, hres₂, hev.lo₂, hev.hi₂] at ev₁ ev₂
  have hat₁ := hstep.pok.found₁.at_
  rw [hsub.locEq] at hat₁
  obtain ⟨hsel, c, hrc⟩ := hat₁
  have cplace := hrc.2.1
  simp only [cellPlaceOf, Option.some.injEq] at cplace
  cases hg₁' : cs.st₁.get path with
  | none => simp [hg₁'] at ev₁
  | some
    v₁ =>
    rcases slice_place_holds ct ⟨hsel, hrc.1, cplace.symm, hrc.2.2.trans hsub.tyEq, hg₁'⟩ with
      ⟨_, _, _, spo⟩
    rw [spo.val₁] at hg₁'
    simp only [hg₁'] at ev₁
    simp only [spo.get₂] at ev₂
    split at ev₁ <;> simp only [Option.some.injEq, reduceCtorEq] at ev₁
    rename_i hcond
    simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
    have hf_lt : f < cs.alloc.nextSlot :=
      (ct.inv₁.allocated.slots f
          (List.mem_flatMap.2
            ⟨c, List.mem_of_getElem? (cellAt_index hrc.1).2, by
              simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
    exact
      refBound_slice_tail ct
        ⟨hstep.pok.step ct.tick, hstep.ta,
          Nat.lt_of_lt_of_le hf_lt (hstep.growsPlace.trans hstep.growsBounds).slots, by
          rw [hstep.ta.of₁.slots f (Nat.lt_of_lt_of_le hf_lt hstep.growsPlace.slots),
            hstep.ta.of₂.slots f (Nat.lt_of_lt_of_le hf_lt hstep.growsPlace.slots),
            hstep.pok.found₁.fresh.slots _ hf_lt, hstep.pok.found₂.fresh.slots _ hf_lt]
          exact spo.slotEq, Nat.le_refl _⟩
        ⟨hsub.tailLow, .skip, fun _ h => h, by simp [twoAtomPub]⟩ ⟨ev₁.symm, ev₂.symm⟩

/-- Reference-bound slice initializers emit equal leakage traces and identical slice values. -/
private theorem refBound_slice_sameLeak {cs : CtState} {req : RefBoundIn cs} {ex place lo hi}
    (ct : CtInv cs) (hb : req.bound = .slice ex place lo hi) : ∃ v, RefBoundOut req v := by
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
  have hlow := req.r₁.before.lowered
  rw [req.scopeEq, req.beforeEq, hb] at hlow
  obtain ⟨r, a₁, hres⟩ := mBind_ok (by simpa only [lowerExp_slice, lowerSlice] using hlow)
  obtain ⟨r1, a₂, hl_ok⟩ := mBind_ok hres.2
  rcases r1 with ⟨c1, l⟩
  obtain ⟨r2, a₃, hh_ok⟩ := mBind_ok hl_ok.2
  rcases r2 with ⟨c2, h⟩
  have htyped := req.r₁.before.typed
  rw [hb] at htyped
  obtain ⟨_, _, ht1⟩ := exBind_ok (by simpa only [Check.typeOf] using htyped)
  obtain ⟨_, _, ht2⟩ := exBind_ok ht1
  obtain ⟨pty, hpty, _⟩ := exBind_ok ht2
  have ev₁ := req.r₁.eval
  simp only [hb, Exp.eval, ct.inv₁.runOk.coreWidth] at ev₁
  cases hp₁ : place.resolve .w64 cs.st₁ <;> simp [hp₁] at ev₁
  cases hlo₁ : lo.evalScalar .w64 cs.st₁.cells .usize <;> simp [hlo₁] at ev₁
  cases hhi₁ : hi.evalScalar .w64 cs.st₁.cells .usize <;> simp [hhi₁] at ev₁
  rename_i path lv hv
  have hag : Agrees cs.scope req.chk.ctx := by simpa only [← req.scopeEq] using req.r₁.before.agrees
  obtain ⟨m₁₀, m₂₀, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨req.chk.ctx, place, r, a₁, r.ty, path⟩) place ct.tick
      ⟨⟨hag, hres.1, by rwa [resolvePlace_ty hag place hres.1 hpty],
          (Core.Place.resolve_addSteps _ cs.st₁ 1 place).trans hp₁⟩,
        rfl, viewPlace_of_placeLabel' hpl', hpi⟩
  have hlo₂ : lo.evalScalar .w64 cs.st₂.cells .usize = some lv := by
    rw [← Rel.atom_scalar (q := ⟨.w64, lo, llo⟩) ct.rel ⟨hllo, hnb.1⟩, hlo₁]
  have hhi₂ : hi.evalScalar .w64 cs.st₂.cells .usize = some hv := by
    rw [← Rel.atom_scalar (q := ⟨.w64, hi, lhi⟩) ct.rel ⟨hlhi, hnb.2⟩, hhi₁]
  have hg_r := grows_resolvePlace' hres.1
  have g12 := (grows_atomOperand' hl_ok.1).trans (grows_atomOperand' hh_ok.1)
  obtain ⟨ta⟩ :=
    twoAtom_pub_reaches (ct.tick.ofFresh hg_r pok.found₁.fresh pok.found₂.fresh)
      (DestAgree.of_onlyFresh (fst₁ := { cs.fst₁ with cost := cs.fst₁.cost + 1 }) (fst₂ :=
        { cs.fst₂ with cost := cs.fst₂.cost + 1 }) req.destAgree hg_r pok.found₁.fresh
        pok.found₂.fresh)
      ⟨hl_ok.1, hh_ok.1⟩ ⟨hllo, hlhi, hnb.1, hnb.2, hlo₁, hhi₁⟩
  cases hty : r.ty <;> cases hloc : r.loc
  all_goals try exact (mRefuse_bind_ok (by simpa only [hty, hloc] using hh_ok.2)).elim
  · exact
      refBound_slice_arr ct ⟨hg_r, g12, pok, ta.out⟩ ⟨hb, hp₁, hlo₁, hhi₁, hlo₂, hhi₂⟩
        ⟨hty, hloc, mPure_bind_ok (freshSlot_bind_ok (by simpa only [hty, hloc] using hh_ok.2))⟩
  · have ht := hh_ok.2
    simp only [hty, hloc] at ht
    exact
      refBound_slice_subslice ct ⟨hg_r, g12, pok, ta.out⟩ ⟨hb, hp₁, hlo₁, hhi₁, hlo₂, hhi₂⟩
        ⟨hty, hloc, mPure_bind_ok ht⟩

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
    have hlt₁ : idx < cs.st₁.cells.length := by rwa [ct.rel.holds₁.length]
    have hlt₂ : idx < cs.st₂.cells.length := by rwa [ct.rel.holds₂.length]
    have ev₁ := req.r₁.eval
    have ev₂ := req.r₂.eval
    simp only [hb, Exp.eval, Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
      ct.refAgree idx c hc' href] at ev₁ ev₂
    cases hv : cs.st₂.cells[idx]? <;> simp [hv] at ev₁ ev₂
    rename_i v
    refine
      ⟨v,
        read_core_sameLeak (pl := ⟨c.label, false, some (idx, [])⟩) (path :=
          ⟨cs.st₁.cells.length - 1 - idx, []⟩) ct
          ⟨req.scopeEq, req.beforeEq, by simpa only [hb, ← ev₁, Outcome.value] using req.r₁, by
            simpa only [hb, ← ev₂, Outcome.value] using req.r₂⟩
          ⟨by simp [viewPlace, viewLabel, hc'], rfl, by simp [Core.Place.resolve, hlt₁],
            req.destAgree⟩,
        ev₁.symm, ev₂.symm⟩

/-- Reference-bound borrows emit equal leakage traces and identical pointer values. -/
private theorem refBound_borrow_sameLeak {cs : CtState} {req : RefBoundIn cs} {ex place}
    (ct : CtInv cs) (hb : req.bound = .borrow ex place) : ∃ v, RefBoundOut req v := by
  obtain ⟨pl, hpl', hpi⟩ := req.idxOk place (by cases ex <;> simp [hb])
  have hlow := req.r₁.before.lowered
  rw [req.scopeEq, req.beforeEq, hb] at hlow
  obtain ⟨r, mid, hres⟩ := mBind_ok (by simpa only [lowerExp_borrow, lowerBorrow] using hlow)
  have htail := hres.2
  cases hloc : r.loc <;> try exact (M.refuse_ok.1 (by simpa only [hloc] using htail)).elim
  rename_i a o
  obtain ⟨c, a₂, htd⟩ := mBind_ok (by simpa only [hloc] using htail)
  obtain ⟨hcode, _⟩ := M.pure_ok.1 htd.2
  have htyped := req.r₁.before.typed
  rw [hb] at htyped
  obtain ⟨pty, hpty, _⟩ := exBind_ok (by simpa only [Check.typeOf] using htyped)
  have ev₁ := req.r₁.eval
  have ev₂ := req.r₂.eval
  simp only [hb, Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : place.resolve .w64 cs.st₁ <;> simp [hp₁] at ev₁
  rename_i path
  have hag_s : Agrees cs.scope req.chk.ctx := by simpa [← req.scopeEq] using req.r₁.before.agrees
  obtain ⟨m₁, m₂, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨req.chk.ctx, place, r, mid, pty, path⟩) place ct.tick
      ⟨⟨hag_s, hres.1, hpty, (Core.Place.resolve_addSteps _ cs.st₁ 1 place).trans hp₁⟩, rfl,
        viewPlace_of_placeLabel' hpl', hpi⟩
  simp only [(Core.Place.resolve_addSteps _ cs.st₂ 1 place).symm.trans pok.resolve₂,
    Option.map_some, Option.some.injEq] at ev₂
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct req.destAgree (grows_resolvePlace' hres.1) pok
  let pub := (SlotSet.ofDest req.low.dest).or (.ofLoc r.loc)
  have hsf :=
    safe_toDest (pub := pub) (dest := req.low.dest)
      ⟨hb_pub, fun _ _ h => by simp [pub, h], fun _ => SafeFlatBr.bin_nvl rfl⟩
      (by
        rw [← ct.inv₁.scopeWidth]
        exact htd.1)
  exact
    ⟨.ref path,
      CtTail.runTick hcode.symm (req.r₁.reachesNormal ev₁.symm ct.ctx₁)
        (req.r₂.reachesNormal ev₂.symm ct.ctx₂) fun _ _ =>
        CtTail.seq_step (pok.step ct.tick) (CtTail.of_safeFlat hsf hag),
      ev₁.symm, ev₂.symm⟩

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
        have ev₁ := req.r₁.eval
        have ev₂ := req.r₂.eval
        simp only [hbound, Exp.eval, Atom.eval, ct.refAgree idx c hc href] at ev₁ ev₂
        cases hv : cs.st₂.cells[idx]? <;> simp [hv] at ev₁ ev₂
        have hlow := req.r₁.before.lowered
        rw [req.scopeEq, req.beforeEq, hbound] at hlow
        exact
          ⟨_,
            sameLeak_of_safeFlat ct req.destAgree ⟨req.r₁.execOk ct.ctx₁, req.r₂.execOk ct.ctx₂⟩
              (safe_atom_code ct hlow req.destAgree),
            ev₁.symm, ev₂.symm⟩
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
    (heq : Flat.exec pe.run₁.flat f₁ c₁ { g.fst₁ with cost := g.fst₁.cost + 1 } = .normal fst₁')
    (fin₁ :
      Finish pe.run₁ g.low.scope g.low.before ty₁ .none { g.fst₁ with cost := g.fst₁.cost + 1 }
        ⟨.normal v₁, st₁'⟩ (Flat.exec pe.run₁.flat f₁ c₁ { g.fst₁ with cost := g.fst₁.cost + 1 })) :
    Check.typeOf g.chk.ctx e₂ = .ok g.chk.ty := by
  obtain ⟨ty₁', typed₁', hseq_ty⟩ :=
    exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  rw [typed₁, Except.ok.injEq] at typed₁'
  subst typed₁'
  rw [heq] at fin₁
  obtain ⟨t₁, ht₁, _⟩ := fin₁.2.1
  rw [ht₁] at hseq_ty
  dsimp only at hseq_ty
  split at hseq_ty
  · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hseq_ty
  exact hseq_ty

/-- Proof-only second-expression premises for `seq_snd_sameLeak`. -/
private structure SeqSndIn {pe e₁ e₂} (g : ExpCtx pe (.seq e₁ e₂)) (m₁ : Alloc) (c₁ c₂ : Flat.Stmt)
    (ty₁ : Option Ty) (o₂' : LabelCheck.Out) (out₁' out₂' : Core.Outcome) : Prop where
  /-- allocator grows across `e₁` -/
  grows₁ : Alloc.Grows g.low.before m₁
  /-- lowering `e₂` yields `(c₂, g.low.after)` -/
  lowered₂ : lowerExp g.low.scope e₂ g.low.dest m₁ = .ok (c₂, g.low.after)
  /-- `e₁` type-checks to `ty₁` -/
  typed₁ : Check.typeOf g.chk.ctx e₁ = .ok ty₁
  /-- `e₂` passes borrow checking -/
  borrow₂ : ∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter e₂ = .ok x
  /-- `e₂` passes `LabelCheck.ctCheck` -/
  chk₂ : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₂ = .ok o₂'
  /-- `e₂` passes `ctLowerOk` -/
  low₂ : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false e₂ = true
  /-- first Core run evaluates `e₁` to `out₁'` -/
  eval₁ : e₁.eval pe.run₁.core g.st₁.tick = some out₁'
  /-- second Core run evaluates `e₁` to `out₂'` -/
  eval₂ : e₁.eval pe.run₂.core g.st₂.tick = some out₂'
  /-- first Core sequencing match yields `g.out₁` -/
  seqEval₁ :
    (match some out₁' with
      | some ⟨.normal _, s⟩ => e₂.eval pe.run₁.core s
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) =
      some g.out₁
  /-- second Core sequencing match yields `g.out₂` -/
  seqEval₂ :
    (match some out₂' with
      | some ⟨.normal _, s⟩ => e₂.eval pe.run₂.core s
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) =
      some g.out₂

/-- Second-expression continuation of `seq_sameLeak` after normal termination of `e₁`. -/
private theorem seq_snd_sameLeak {pe e₁ e₂ m₁ c₁ c₂ ty₁ o₁' o₂' out₁' out₂'}
    {g : ExpCtx pe (.seq e₁ e₂)} (hg : g.Ok) (ih₂ : SameLeakHyp pe e₂)
    (h : SeqSndIn g m₁ c₁ c₂ ty₁ o₂' out₁' out₂')
    (n :
      SubExpNormal pe g.cells o₁' ⟨g.low.scope, .none, g.low.before, m₁, c₁⟩
        ⟨g.chk.ctx, ty₁, g.chk.loans, g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx e₂⟩
        { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 } 0 0 out₁'
        out₂') :
    RefAgree g.cells g.out₁.state g.out₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ c₂ n.fst₁' n.fst₂' := by
  have he₁' := h.eval₁
  have he₂' := h.eval₂
  have ev₁ := h.seqEval₁
  have ev₂ := h.seqEval₂
  have hne₁ : out₁' = ⟨.normal n.v₁, n.st₁'⟩ := n.eq₁
  have hne₂ : out₂' = ⟨.normal n.v₂, n.st₂'⟩ := n.eq₂
  rw [hne₁] at he₁' ev₁
  rw [hne₂] at he₂' ev₂
  have ct₂ :=
    hg.ct.update (cs' :=
      ⟨pe.toPairRuns, g.cells, g.low.scope, m₁, n.st₁', n.st₂', n.fst₁', n.fst₂'⟩) rfl
      ⟨n.fn₁.inv.realloc (hg.ct.inv₁.allocated.grow h.grows₁),
        n.fn₂.inv.realloc (hg.ct.inv₂.allocated.grow h.grows₁)⟩
      ⟨n.rel, n.refAgree⟩
  have typed₂ := seq_snd_typed hg h.typed₁ n.fn₁.eq (finish_uncharge_exec n.finC₁)
  have sw₂ : SitesWithin e₂ (.seq e₁ e₂) := by sites_within
  have mkR2 :
    ∀ {rn : Run .w64} {st st' : Core.State} {v : Val} {fst fst' : Flat.State 64}
      {out : Core.Outcome},
      OneRun ⟨rn, g.low, g.chk, .seq e₁ e₂, st, fst, out⟩ →
        Inv rn g.low.scope m₁ st' fst' →
        Keeps rn g.low.scope g.low.before ty₁ .none { fst with cost := fst.cost + 1 } fst' →
        e₁.eval rn.core st.tick = some ⟨.normal v, st'⟩ →
        e₂.eval rn.core st' = some out →
        OneRun ⟨rn, ⟨g.low.scope, g.low.dest, m₁, g.low.after, c₂⟩, g.chk, e₂, st', fst', out⟩ :=
    fun hr hi hk he1 he2 =>
    hr.sub
      ⟨rfl, h.lowered₂, hr.before.fits, hr.before.workFits, typed₂, h.borrow₂, hr.before.agrees,
        sw₂, hi, fun t ht => ((hr.before.dest t ht).keep (Keeps.tick.then hk.weaken) h.grows₁).1,
        he2, fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [he1, mv]))⟩
  exact
    ih₂
      ⟨g.retTree, g.cells, o₂', ⟨g.low.scope, g.low.dest, m₁, g.low.after, c₂⟩, g.chk, n.st₁',
        n.st₂', n.fst₁', n.fst₂', g.out₁, g.out₂⟩
      ⟨ct₂, hg.rctx.sub fun s sg m => sw₂.1 (s, sg) m, mkR2 hg.r₁ ct₂.inv₁ n.fn₁.keeps he₁' ev₁,
        mkR2 hg.r₂ ct₂.inv₂ n.fn₂.keeps he₂' ev₂, h.chk₂, h.low₂,
        destAgree_of_keeps hg.hd hg.hnc
          ⟨h.grows₁, Keeps.tick.then n.fn₁.keeps.weaken, Keeps.tick.then n.fn₂.keeps.weaken⟩
          (by simp [destWrites]),
        hg.hnc⟩

/-- Sequencing `.seq e₁ e₂` preserves `RefAgree` and `SameLeak`. -/
private theorem seq_sameLeak {pe : PairEnv} {e₁ e₂ : Exp} (ih₁ : SameLeakHyp pe e₁)
    (ih₂ : SameLeakHyp pe e₂) : SameLeakHyp pe (.seq e₁ e₂) := fun g hg => by
  obtain ⟨c₁, m₁, h1⟩ := mBind_ok (by simpa only [lowerExp_seq] using hg.r₁.before.lowered)
  obtain ⟨c₂, a₂, h2⟩ := mBind_ok h1.2
  obtain ⟨hcode, ha₂⟩ := M.pure_ok.1 h2.2
  have h2' : lowerExp g.low.scope e₂ g.low.dest m₁ = .ok (c₂, g.low.after) := by
    rw [← ha₂]
    exact h2.1
  have g₁ := grows_lowerExp' h1.1
  have g₂ := grows_lowerExp' h2'
  obtain ⟨ty₁, typed₁, _⟩ := exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, borrow₁, borrow₂⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨o₁', ho₁, hrest⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  simp only [ctCheck_exit_false' ho₁, Bool.or_false] at hrest
  obtain ⟨o₂', ho₂, _⟩ := bind_eq_ok hrest
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : e₁.eval pe.run₁.core g.st₁.tick <;> simp [hev₁] at ev₁
  cases hev₂ : e₁.eval pe.run₂.core g.st₂.tick <;> simp [hev₂] at ev₂
  rename_i out₁' out₂'
  have sw₁ : SitesWithin e₁ (.seq e₁ e₂) := by sites_within
  have hv₁ :
    ∀ {run : Run .w64} {st : Core.State} v,
      v ∈ Borrow.NoAlias.visits run.core e₁ st.tick →
        v ∈ Borrow.NoAlias.visits run.core (.seq e₁ e₂) st :=
    fun _ mv => by
    rw [Borrow.NoAlias.visits.eq_def]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ mv)
  let low₁ : Lowered := ⟨g.low.scope, .none, g.low.before, m₁, c₁⟩
  let chk₁ : Checked :=
    ⟨g.chk.ctx, ty₁, g.chk.loans, g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx e₂⟩
  have mkR1 :
    ∀ {rn : Run .w64} {st : Core.State} {fst : Flat.State 64} {out out' : Core.Outcome},
      OneRun ⟨rn, g.low, g.chk, .seq e₁ e₂, st, fst, out⟩ →
        e₁.eval rn.core st.tick = some out' →
        OneRun ⟨rn, low₁, chk₁, e₁, st.tick, { fst with cost := fst.cost + 1 }, out'⟩ :=
    fun hr hev =>
    hr.sub
      ⟨rfl, h1.1, Nat.le_trans g₂.size hr.before.fits, Nat.le_trans g₂.work hr.before.workFits,
        typed₁, ⟨_, borrow₁⟩, hr.before.agrees, sw₁, hr.before.inv.tick, fun _ _ => destOk_none,
        hev, hv₁⟩
  have hsub :=
    subExp_seq_sameLeak (low := low₁) (rest := c₂) (fst₁ := { g.fst₁ with cost := g.fst₁.cost + 1 })
      (fst₂ := { g.fst₂ with cost := g.fst₂.cost + 1 }) (charge₁ := 0) (charge₂ := 0) hg ih₁
      ⟨hg.ct.tick, mkR1 hg.r₁ hev₁, mkR1 hg.r₂ hev₂, fun s sg m => sw₁.1 (s, sg) m, ho₁, hlowOk.1,
        DestAgree.nonMem (by simp) (by simp), (fun _ _ h => by cases h),
        stopStates_of_match ev₁ ev₂⟩
      (seq_snd_sameLeak hg ih₂ ⟨g₁, h2', typed₁, ⟨_, borrow₂⟩, ho₂, hlowOk.2, hev₁, hev₂, ev₁, ev₂⟩)
  exact
    ⟨hsub.1, by
      rw [← hcode]
      exact SameLeak.tick_seq hsub.2⟩

/-- Visits during either selected branch of `.ite cond tExp eExp` are visits of the conditional. -/
private theorem ite_branch_visits {run : Run .w64} {cond tExp eExp branch st b}
    (hw : run.core.width = .w64) (hc : cond.evalScalar .w64 st.cells .bool = some b)
    (hbool : b = 0 ∨ b = 1) (hbr : branch = if b = 0 then eExp else tExp) :
    ∀ v ∈ Borrow.NoAlias.visits run.core branch st.tick,
      v ∈ Borrow.NoAlias.visits run.core (.ite cond tExp eExp) st := by
  intro _ mv
  rw [Borrow.NoAlias.visits.eq_def]
  rcases hbool with rfl | rfl <;>
    ( simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hbr
      subst hbr
      exact List.mem_cons_of_mem _ (by simp [hw, hc, mv]))

/-- Proof-only branch lowering, typing, borrow, and CT-check data for `ite_sameLeak`. -/
private structure IteBranches {pe cond tExp eExp} (g : ExpCtx pe (.ite cond tExp eExp))
    (m₁ m₂ : Alloc) (tc ec : Flat.Stmt) (tyT tyE : Option Ty) (oT oE : LabelCheck.Out) (b : Nat) :
    Prop where
  /-- allocator grows across lowering `cond` -/
  growsC : Alloc.Grows g.low.before m₁
  /-- lowering the `then` branch yields `(tc, m₂)` -/
  thenLow : lowerExp g.low.scope tExp g.low.dest m₁ = .ok (tc, m₂)
  /-- lowering the `else` branch yields `(ec, g.low.after)` -/
  elseLow : lowerExp g.low.scope eExp g.low.dest m₂ = .ok (ec, g.low.after)
  /-- `then` branch type-checks to `tyT` -/
  typedT : Check.typeOf g.chk.ctx tExp = .ok tyT
  /-- `else` branch type-checks to `tyE` -/
  typedE : Check.typeOf g.chk.ctx eExp = .ok tyE
  /-- branch result types agree with `g.chk.ty` -/
  joined : (∀ t, tyT = some t → g.chk.ty = some t) ∧ ∀ t, tyE = some t → g.chk.ty = some t
  /-- `then` branch passes borrow checking -/
  borrowT : ∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter tExp = .ok x
  /-- `else` branch passes borrow checking -/
  borrowE : ∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter eExp = .ok x
  /-- `then` branch passes `LabelCheck.ctCheck` -/
  chkT : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false tExp = .ok oT
  /-- `else` branch passes `LabelCheck.ctCheck` -/
  chkE : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false eExp = .ok oE
  /-- `then` branch passes `ctLowerOk` -/
  lowT : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false tExp = true
  /-- `else` branch passes `ctLowerOk` -/
  lowE : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false eExp = true
  /-- condition evaluates to `b` on both runs -/
  condEval :
    cond.evalScalar .w64 g.st₁.cells .bool = some b ∧
      cond.evalScalar .w64 g.st₂.cells .bool = some b

/-- Proof-only induction hypotheses for the `then` and `else` branches of `.ite`. -/
private structure IteHyps (pe : PairEnv) (tExp eExp : Exp) : Prop where
  /-- induction hypothesis for the `then` branch -/
  ihT : SameLeakHyp pe tExp
  /-- induction hypothesis for the `else` branch -/
  ihE : SameLeakHyp pe eExp

/-- Branch dispatch step of `ite_sameLeak` once `cond` has been lowered as a public boolean. -/
private theorem ite_dispatch {pe cond tExp eExp cC op m₁ m₂ tc ec tyT tyE oT oE lc b fst₁' fst₂'}
    {g : ExpCtx pe (.ite cond tExp eExp)} (hg : g.Ok) (ihs : IteHyps pe tExp eExp)
    (hbr : IteBranches g m₁ m₂ tc ec tyT tyE oT oE b)
    (aout : AtomPubOut g.ctState.tick ⟨cond, cC, op, m₁, lc, .bool, b⟩ fst₁' fst₂') :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (.ite op tc ec) fst₁' fst₂' := by
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂, hbr.condEval.1, hbr.condEval.2] at ev₁ ev₂
  by_cases hb0 : b = 0
  · simp only [hb0] at ev₁ ev₂
    obtain ⟨href, slE⟩ :=
      runBranch hg ihs.ihE
        ⟨hbr.growsC.trans (grows_lowerExp' hbr.thenLow), Alloc.Grows.refl _, aout.fresh₁,
          aout.fresh₂, hbr.chkE, hbr.lowE⟩
        ⟨hbr.elseLow, hbr.typedE, hbr.joined.2, hbr.borrowE, by sites_within, ev₁, ev₂,
          ite_branch_visits hg.width₁ hbr.condEval.1 (.inl hb0) (by simp [hb0]),
          ite_branch_visits hg.width₂ hbr.condEval.2 (.inl hb0) (by simp [hb0])⟩
    exact
      ⟨href,
        SameLeak.ite_false (by simp [aout.word₁, hb0, Scalar.word])
          (by simp [aout.word₂, hb0, Scalar.word]) slE⟩
  · have hb1 : b = 1 := by
      have := hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hbr.condEval.1)
      simp [Scalar.size] at this
      omega
    simp only [hb1] at ev₁ ev₂
    obtain ⟨href, slT⟩ :=
      runBranch hg ihs.ihT
        ⟨hbr.growsC, grows_lowerExp' hbr.elseLow, aout.fresh₁, aout.fresh₂, hbr.chkT, hbr.lowT⟩
        ⟨hbr.thenLow, hbr.typedT, hbr.joined.1, hbr.borrowT, by sites_within, ev₁, ev₂,
          ite_branch_visits hg.width₁ hbr.condEval.1 (.inr hb1) (by simp [hb1]),
          ite_branch_visits hg.width₂ hbr.condEval.2 (.inr hb1) (by simp [hb1])⟩
    exact
      ⟨href,
        SameLeak.ite_true (by simp [aout.word₁, hb1, Scalar.word])
          (by simp [aout.word₂, hb1, Scalar.word]) slT⟩

/-- Conditionals `.ite cond tExp eExp` preserve `RefAgree` and `SameLeak`. -/
private theorem ite_sameLeak {pe : PairEnv} {cond : Atom} {tExp eExp : Exp}
    (ihT : SameLeakHyp pe tExp) (ihE : SameLeakHyp pe eExp) :
    SameLeakHyp pe (.ite cond tExp eExp) := fun g hg => by
  obtain ⟨rC, m₁, hC⟩ := mBind_ok (by simpa only [lowerExp_ite] using hg.r₁.before.lowered)
  rcases rC with ⟨cC, op⟩
  obtain ⟨tc, m₂, hT⟩ := mBind_ok hC.2
  obtain ⟨ec, aE, hE⟩ := mBind_ok hT.2
  obtain ⟨hcode, haE⟩ := M.pure_ok.1 hE.2
  have hE' : lowerExp g.low.scope eExp g.low.dest m₂ = .ok (ec, g.low.after) := by
    rw [← haE]
    exact hE.1
  obtain ⟨_, _, ht1⟩ := exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  obtain ⟨tyT, typedT, ht2⟩ := exBind_ok ht1
  obtain ⟨tyE, typedE, joined⟩ := exBind_ok ht2
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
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
  have ev₁ := hg.r₁.eval
  simp only [Exp.eval, hg.width₁] at ev₁
  cases hc₁ : cond.evalScalar .w64 g.st₁.cells .bool <;> simp [hc₁] at ev₁
  rename_i b
  have hlc0 : lc.isSecret = false := Bool.eq_false_iff.2 hns
  have hc₂ : cond.evalScalar .w64 g.st₂.cells .bool = some b := by
    rw [← Rel.atom_scalar (q := ⟨.w64, cond, lc⟩) hg.ct.rel ⟨hlc, hlc0⟩, hc₁]
  obtain ⟨fst₁', fst₂', aout⟩ :=
    atomOperand_pub_eq (req := ⟨cond, cC, op, m₁, lc, .bool, b⟩) hg.ct.tick
      ⟨hC.1, hlc, hlc0, Atom.evalScalar_eval hc₁⟩
  obtain ⟨href, slIte⟩ :=
    ite_dispatch hg ⟨ihT, ihE⟩
      ⟨grows_atomOperand' hC.1, hT.1, hE', typedT, typedE, join_some joined, ⟨rT, bT⟩, ⟨rE, bE⟩,
        hoT, hoE, hlowOk.1, hlowOk.2, ⟨hc₁, hc₂⟩⟩
      aout
  exact
    ⟨href, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal aout.step slIte)⟩

/-- Proof-only temporary source and copy-lowering premises for `assign_copy_safe`. -/
private structure AssignCopyIn {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (tyP : Ty) (home : Home)
    (a₁ a₂ a₄ : Alloc) (td : Dest) (ts : Src) (res : Resolved) (cc : Flat.Stmt)
    (fstH₁ : Flat.State 64) : Prop where
  /-- allocator grows across initial place check -/
  grows₁ : Alloc.Grows g.low.before a₁
  /-- temporary source matches temporary destination -/
  tempSrc : TempSrc g.low.scope.width tyP td ts
  /-- copying from temporary to resolved place succeeds -/
  copyLow : copy g.low.scope.width res.ty ts res.loc.dest a₄ = .ok (cc, g.low.after)
  /-- first run's `LetHome` evidence for the temporary -/
  lh₁ : LetHome pe.run₁ g.low.scope a₁ a₂ ⟨tyP, home, true⟩ td fstH₁

/-- `SafeFlat` copy witness for `assign_normal_tail`. -/
private theorem assign_copy_safe
    {pe p rhs tyP home a₁ a₂ a₄ td ts res cc path stR₁ stR₂ fstH₁ fstR₁ fstR₂ fstP₁ fstP₂ a₃}
    {g : ExpCtx pe (.assign p rhs)} (hg : g.Ok)
    (hsrc : AssignCopyIn g tyP home a₁ a₂ a₄ td ts res cc fstH₁)
    (hpok :
      PlaceOk ⟨pe.toPairRuns, g.cells, g.low.scope, a₃, stR₁, stR₂, fstR₁, fstR₂⟩
          ⟨g.chk.ctx, p, res, a₄, tyP, path⟩ fstP₁ fstP₂ ∧
        DestAgree a₄ td fstP₁ fstP₂) :
    SafeFlat ((SlotSet.ofDest td).or (.ofLoc res.loc)) cc
      (((SlotSet.ofDest td).or (.ofLoc res.loc)).clear (destWrites res.loc.dest)) := by
  have hts_mem : ∀ a o, ts = .mem a o → td = .mem a o := fun a o hs => by
    rcases hsrc.tempSrc with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
      rw [h2] at hs <;>
      cases hs
    exact h1
  have hcc := hsrc.copyLow
  rw [hg.ct.inv₁.scopeWidth] at hcc
  exact
    safe_copy (pub := (SlotSet.ofDest td).or (.ofLoc res.loc))
      ⟨fun k hk =>
        hk.elim (hpok.2.bounded k) fun hk' => by
          cases hloc : res.loc <;> simp [hloc] at hk'
          subst hk'
          exact (hpok.1.found₁.below _ (by simp [hloc, locSlots])).1,
        fun a o hs => by simp [hts_mem a o hs], fun _ _ hdp => by
        cases hloc : res.loc <;> simp [hloc, Loc.dest] at hdp
        rcases hdp with ⟨rfl, rfl⟩
        simp, fun a o g' hs hdp => by
        have ha_ge := hsrc.lh₁.slotsAbove a (by simp [hts_mem a o hs, destSlots])
        cases hloc : res.loc <;> simp [hloc, Loc.dest] at hdp
        cases hdp
        have hat := hpok.1.found₁.at_
        rw [hloc] at hat
        obtain ⟨_, c', hrest⟩ := hat
        have cplace := hrest.2.1
        simp only [cellPlaceOf, Option.some.injEq] at cplace
        have hslot :=
          (hg.ct.inv₁.allocated.slots g'
              (List.mem_flatMap.2
                ⟨c', List.mem_of_getElem? (cellAt_index hrest.1).2, by
                  simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
        dsimp only [ExpCtx.ctState] at hslot
        have := hsrc.grows₁.slots
        omega⟩
      hcc

/-- Proof-only lowering and place-label premises for `assign_normal_tail`. -/
private structure AssignTailLow {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (tyP : Ty)
    (a₁ a₂ a₃ a₄ : Alloc) (td : Dest) (ts : Src) (res : Resolved) (cc : Flat.Stmt)
    (pl : PlaceLabel) : Prop where
  /-- allocator grows across initial place check -/
  grows₁ : Alloc.Grows g.low.before a₁
  /-- allocator grows across temporary allocation -/
  grows₂ : Alloc.Grows a₁ a₂
  /-- allocator grows across lowering `rhs` -/
  grows₃ : Alloc.Grows a₂ a₃
  /-- allocator grows across resolving target place `p` -/
  grows₄ : Alloc.Grows a₃ a₄
  /-- target place `p` has type `tyP` -/
  placeTy : Check.placeTy g.chk.ctx p = .ok tyP
  /-- temporary source matches temporary destination -/
  tempSrc : TempSrc g.low.scope.width tyP td ts
  /-- resolving `p` at `a₃` yields `(res, a₄)` -/
  resLow : resolvePlace g.low.scope p a₃ = .ok (res, a₄)
  /-- copying from temporary to `res.loc.dest` yields `(cc, g.low.after)` -/
  copyLow : copy g.low.scope.width res.ty ts res.loc.dest a₄ = .ok (cc, g.low.after)
  /-- `placeLabel` assigns `pl` to `p` -/
  placeLabel : placeLabel g.cells p = .ok pl
  /-- all indices in `p` are public -/
  pubIdx : pl.index = false

/-- Proof-only post-`rhs` invariant and frame-preservation premises for `assign_normal_tail`. -/
private structure AssignTailMid {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (tyP : Ty) (home : Home)
    (tyR : Option Ty) (a₁ a₂ : Alloc) (td : Dest) (stR₁ stR₂ : Core.State)
    (fstH₁ fstH₂ fstR₁ fstR₂ : Flat.State 64) : Prop where
  /-- first run's `LetHome` evidence for the temporary -/
  lh₁ : LetHome pe.run₁ g.low.scope a₁ a₂ ⟨tyP, home, true⟩ td fstH₁
  /-- temporary destination agrees before `rhs` -/
  hdA : DestAgree a₂ td fstH₁ fstH₂
  /-- temporary destination aliases no live cell -/
  hnc : DestNotCell pe.toPairRuns g.low.scope td
  /-- first run preserves untouched state across `rhs` -/
  keeps₁ : Keeps pe.run₁ g.low.scope a₂ tyR td fstH₁ fstR₁
  /-- first run's invariant after `rhs` -/
  inv₁ : Inv pe.run₁ g.low.scope a₂ stR₁ fstR₁
  /-- second run preserves untouched state across `rhs` -/
  keeps₂ : Keeps pe.run₂ g.low.scope a₂ tyR td fstH₂ fstR₂
  /-- second run's invariant after `rhs` -/
  inv₂ : Inv pe.run₂ g.low.scope a₂ stR₂ fstR₂
  /-- relational label invariant after `rhs` -/
  rel : LabelSound.Rel ⟨pe.lctx₁.labels, g.cells⟩ stR₁ stR₂
  /-- reference cells agree after `rhs` -/
  refAgree : RefAgree g.cells stR₁ stR₂

/-- Proof-only evaluation and tail-reaching premises for `assign_normal_tail`. -/
private structure AssignTailEnd {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (res : Resolved)
    (cc : Flat.Stmt) (stR₁ stR₂ : Core.State) (fstR₁ fstR₂ : Flat.State 64) (v₁ v₂ : Val) :
    Prop where
  /-- first Core state update produces `g.out₁` -/
  eval₁ :
    ((p.resolve .w64 stR₁).bind (fun path => stR₁.set path v₁)).map (Outcome.value .unit) =
      some g.out₁
  /-- second Core state update produces `g.out₂` -/
  eval₂ :
    ((p.resolve .w64 stR₂).bind (fun path => stR₂.set path v₂)).map (Outcome.value .unit) =
      some g.out₂
  /-- both Flat runs reach a normal end state through `seqs [res.code, cc]` -/
  reaches : ∃ e₁ e₂, PairReaches pe.lctx₁.ctx pe.lctx₂.ctx (seqs [res.code, cc]) fstR₁ fstR₂ e₁ e₂

/-- Resolving the target place and copying the temporary in `.assign p rhs` preserves `RefAgree`
and `SameLeak`. -/
private theorem assign_normal_tail
    {pe p rhs tyP home tyR a₁ a₂ a₃ a₄ td ts res cc pl stR₁ stR₂ fstH₁ fstH₂ fstR₁ fstR₂ v₁ v₂}
    {g : ExpCtx pe (.assign p rhs)} (hg : g.Ok)
    (hlow : AssignTailLow g tyP a₁ a₂ a₃ a₄ td ts res cc pl)
    (hmid : AssignTailMid g tyP home tyR a₁ a₂ td stR₁ stR₂ fstH₁ fstH₂ fstR₁ fstR₂)
    (hend : AssignTailEnd g res cc stR₁ stR₂ fstR₁ fstR₂ v₁ v₂) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (seqs [res.code, cc]) fstR₁ fstR₂ := by
  have ev₁ := hend.eval₁
  have ev₂ := hend.eval₂
  cases hp₁ : p.resolve .w64 stR₁ <;> simp [hp₁] at ev₁
  rename_i path
  have g13 := hlow.grows₁.trans (hlow.grows₂.trans hlow.grows₃)
  have ctR :=
    hg.ct.update (cs' := ⟨pe.toPairRuns, g.cells, g.low.scope, a₃, stR₁, stR₂, fstR₁, fstR₂⟩) rfl
      ⟨hmid.inv₁.realloc (hg.ct.inv₁.allocated.grow g13),
        hmid.inv₂.realloc (hg.ct.inv₂.allocated.grow g13)⟩
      ⟨hmid.rel, hmid.refAgree⟩
  obtain ⟨fstP₁, fstP₂, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨g.chk.ctx, p, res, a₄, tyP, path⟩) p ctR
      ⟨⟨hg.r₁.before.agrees, hlow.resLow, hlow.placeTy, hp₁⟩, rfl,
        viewPlace_of_placeLabel' hlow.placeLabel, hlow.pubIdx⟩
  have hdP :=
    (destAgree_of_keeps hmid.hdA hmid.hnc ⟨hlow.grows₃, hmid.keeps₁, hmid.keeps₂⟩ fun a o heq => by
          simp [heq, destWrites]).of_onlyFresh
      hlow.grows₄ pok.found₁.fresh pok.found₂.fresh
  have hdaP := pok.found₁.fresh.dataAddr.trans (ctR.dataAddrEq.trans pok.found₂.fresh.dataAddr.symm)
  have hagP : FrameAgree ((SlotSet.ofDest td).or (.ofLoc res.loc)) fstP₁ fstP₂ :=
    (hdP.frameAgree hdaP).or
      ⟨hdaP, fun _ hk => by
        cases hloc : res.loc <;> simp [hloc] at hk
        subst hk
        exact pok.memEq _ _ hloc⟩
  obtain ⟨st₁', hset₁, hout₁⟩ := ev₁
  simp only [pok.resolve₂, Option.map_eq_some_iff] at ev₂
  obtain ⟨st₂', hset₂, hout₂⟩ := ev₂
  obtain ⟨e₁, e₂, hrt⟩ := hend.reaches
  exact
    ⟨by
      rw [← hout₁, ← hout₂]
      exact
        hmid.refAgree.of_keepsRefs
          (set_keeps_refs hmid.rel.holds₁
            ⟨_, hmid.rel.holds₁.resolve (q := ⟨.w64, p, _, path⟩) ⟨hlow.placeLabel, hp₁⟩⟩ hset₁)
          (set_keeps_refs hmid.rel.holds₂
            ⟨_, hmid.rel.holds₂.resolve (q := ⟨.w64, p, _, path⟩) ⟨hlow.placeLabel, pok.resolve₂⟩⟩
            hset₂),
      (CtTail.seq_step (pok.step ctR)
          (CtTail.of_safeFlat
            (assign_copy_safe hg ⟨hlow.grows₁, hlow.tempSrc, hlow.copyLow, hmid.lh₁⟩ ⟨pok, hdP⟩)
            hagP))
        hrt⟩

/-- Proof-only home-preparation, code-equality, and evaluation premises for `assign_rhs_norm`. -/
private structure AssignNormIn {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (tyP : Ty) (home : Home)
    (a₁ a₂ : Alloc) (tc c cc : Flat.Stmt) (td : Dest) (res : Resolved) (outR₁ outR₂ : Core.Outcome)
    (fstH₁ fstH₂ : Flat.State 64) : Prop where
  /-- prepared temporary home -/
  hp :
    HomePrep pe.toPairRuns g.low.scope a₁ a₂ ⟨tyP, home, true⟩ tc td
      { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 } fstH₁ fstH₂
  /-- full lowered code equals the 5-stage assignment sequence -/
  codeEq : seqs [.tick 1, tc, c, res.code, cc] = g.low.code
  /-- Core evaluation of `.assign p rhs` on the first run -/
  ev₁ :
    (match some outR₁ with
      | some ⟨.normal v, s⟩ =>
        match p.resolve .w64 s with
        | some path => (s.set path v).map (Outcome.value .unit)
        | none => none
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) =
      some g.out₁
  /-- Core evaluation of `.assign p rhs` on the second run -/
  ev₂ :
    (match some outR₂ with
      | some ⟨.normal v, s⟩ =>
        match p.resolve .w64 s with
        | some path => (s.set path v).map (Outcome.value .unit)
        | none => none
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) =
      some g.out₂

/-- Continuation step of `assign_sameLeak` after normal termination of `rhs`. -/
private theorem assign_rhs_norm
    {pe p rhs tyP home tyR oR liveR a₁ a₂ a₃ a₄ tc c td ts res cc pl outR₁ outR₂ fstH₁ fstH₂}
    {g : ExpCtx pe (.assign p rhs)} (hg : g.Ok)
    (hlow : AssignTailLow g tyP a₁ a₂ a₃ a₄ td ts res cc pl)
    (hnorm : AssignNormIn g tyP home a₁ a₂ tc c cc td res outR₁ outR₂ fstH₁ fstH₂)
    (n :
      SubExpNormal pe g.cells oR ⟨g.low.scope, td, a₂, a₃, c⟩ ⟨g.chk.ctx, tyR, g.chk.loans, liveR⟩
        fstH₁ fstH₂ pe.run₁.work pe.run₂.work outR₁ outR₂) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (seqs [res.code, cc]) n.fst₁' n.fst₂' := by
  have ev₁ := hnorm.ev₁
  have ev₂ := hnorm.ev₂
  have hne₁ : outR₁ = ⟨.normal n.v₁, n.st₁'⟩ := n.eq₁
  have hne₂ : outR₂ = ⟨.normal n.v₂, n.st₂'⟩ := n.eq₂
  rw [hne₁] at ev₁
  rw [hne₂] at ev₂
  have normEv :
    ∀ {st' : Core.State} {v : Val} {out : Core.Outcome},
      (match p.resolve .w64 st' with
          | some path => (st'.set path v).map (Outcome.value .unit)
          | none => none) =
          some out →
        Option.map (Outcome.value .unit) ((p.resolve .w64 st').bind fun path => st'.set path v) =
          some out :=
    fun {st' _ _} he => by
    cases h : p.resolve .w64 st'
    · simp [h] at he
    · simpa [h] using he
  have ev₁' := normEv ev₁
  have ev₂' := normEv ev₂
  have rtail :
    ∃ e₁ e₂, PairReaches pe.lctx₁.ctx pe.lctx₂.ctx (seqs [res.code, cc]) n.fst₁' n.fst₂' e₁ e₂ := by
    obtain ⟨_, _, hout₁⟩ := Option.map_eq_some_iff.1 ev₁'
    obtain ⟨_, _, hout₂⟩ := Option.map_eq_some_iff.1 ev₂'
    obtain ⟨e₁, re₁⟩ := hg.r₁.reachesNormal hout₁.symm hg.ct.ctx₁
    obtain ⟨e₂, re₂⟩ := hg.r₂.reachesNormal hout₂.symm hg.ct.ctx₂
    dsimp only [ExpCtx.spec₁, ExpCtx.spec₂] at re₁ re₂
    rw [← hnorm.codeEq] at re₁ re₂
    exact
      ⟨e₁, e₂,
        Reaches.seq_tail
          (Reaches.seq_tail (Reaches.seq_tail re₁ (Reaches.tick _ 1)) hnorm.hp.step.reach₁)
          n.step.reach₁,
        Reaches.seq_tail
          (Reaches.seq_tail (Reaches.seq_tail re₂ (Reaches.tick _ 1)) hnorm.hp.step.reach₂)
          n.step.reach₂⟩
  exact
    assign_normal_tail hg hlow
      ⟨hnorm.hp.lh₁, hnorm.hp.hdA, hnorm.hp.hnc, n.fn₁.keeps, n.fn₁.inv, n.fn₂.keeps, n.fn₂.inv,
        n.rel, n.refAgree⟩
      ⟨ev₁', ev₂', rtail⟩

/-- Proof-only lowering and check unpacking for `.assign p rhs`. -/
private structure AssignReady {pe p rhs} (g : ExpCtx pe (.assign p rhs)) (t : Ty) (tyR : Option Ty)
    (oR : LabelCheck.Out) (pl : PlaceLabel) (a₁ a₂ a₃ a₄ : Alloc) (tc c cc : Flat.Stmt) (td : Dest)
    (ts : Src) (r : Resolved) (home : Home) (liveR : List Nat) : Prop where
  /-- allocator grows across initial place check -/
  grows₁ : Alloc.Grows g.low.before a₁
  /-- allocator grows across temporary allocation -/
  grows₂ : Alloc.Grows a₁ a₂
  /-- allocator grows across lowering `rhs` -/
  grows₃ : Alloc.Grows a₂ a₃
  /-- allocator grows across resolving `p` -/
  grows₄ : Alloc.Grows a₃ a₄
  /-- allocator grows across copying to `p` -/
  grows₅ : Alloc.Grows a₄ g.low.after
  /-- `p` has type `t` -/
  placeTy : Check.placeTy g.chk.ctx p = .ok t
  /-- `rhs` has type `tyR` -/
  rhsTy : Check.typeOf g.chk.ctx rhs = .ok tyR
  /-- any normal type of `rhs` matches `t` -/
  rhsEq : ∀ t', tyR = some t' → t' = t
  /-- `rhs` passes borrow checking -/
  borrowR : ∃ x, Borrow.borrowExp g.chk.ctx g.chk.loans liveR rhs = .ok x
  /-- `rhs` passes `LabelCheck.ctCheck` -/
  chkR : LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false rhs = .ok oR
  /-- `placeLabel` assigns public-index `pl` to `p` -/
  placePub : placeLabel g.cells p = .ok pl ∧ pl.index = false
  /-- temporary home shape -/
  shape : HomeShape g.low.scope.width t a₁ home tc td a₂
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

/-- Executing an unpacked `.assign p rhs` via `prepIntoHome` and `subExp_seq_sameLeak`. -/
private theorem assign_run {pe p rhs t tyR oR pl a₁ a₂ a₃ a₄ tc c cc td ts r home liveR}
    {g : ExpCtx pe (.assign p rhs)} (hg : g.Ok) (ihR : SameLeakHyp pe rhs)
    (ar : AssignReady g t tyR oR pl a₁ a₂ a₃ a₄ tc c cc td ts r home liveR) : g.Goal := by
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
  cases hev₁ : rhs.eval pe.run₁.core g.st₁.tick <;> simp [hev₁] at ev₁
  cases hev₂ : rhs.eval pe.run₂.core g.st₂.tick <;> simp [hev₂] at ev₂
  rename_i outR₁ outR₂
  have swR : SitesWithin rhs (.assign p rhs) := by sites_within
  rcases
    prepIntoHome (nv := ⟨t, home, true⟩) hg
      ⟨ar.grows₁, ar.grows₂,
        Nat.le_trans (ar.grows₃.trans (ar.grows₄.trans ar.grows₅)).size hg.r₁.before.fits,
        Nat.le_trans (ar.grows₃.trans (ar.grows₄.trans ar.grows₅)).size hg.r₂.before.fits,
        Nat.le_trans (ar.grows₄.trans ar.grows₅).size hg.r₁.before.fits,
        Nat.le_trans (ar.grows₄.trans ar.grows₅).size hg.r₂.before.fits,
        Nat.le_trans (ar.grows₄.trans ar.grows₅).work hg.r₁.before.workFits,
        Nat.le_trans (ar.grows₄.trans ar.grows₅).work hg.r₂.before.workFits, ar.shape⟩
      ⟨ar.rhsLow, ar.rhsTy, ar.rhsEq, ar.borrowR, swR, hev₁, hev₂, fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ mv⟩ with
    ⟨fstH₁, fstH₂, po⟩
  have hsub :=
    subExp_seq_sameLeak (rest := seqs [r.code, cc]) (fst₁ := fstH₁) (fst₂ := fstH₂) (charge₁ :=
      pe.run₁.work) (charge₂ := pe.run₂.work) hg ihR
      ⟨po.ctP, po.rP₁, po.rP₂, fun s sg m => swR.1 (s, sg) m, ar.chkR, hg.hlow, po.hp.hdA,
        po.hp.hnc, stopStates_of_match ev₁ ev₂⟩
      (assign_rhs_norm hg
        ⟨ar.grows₁, ar.grows₂, ar.grows₃, ar.grows₄, ar.placeTy, ar.srcIs, ar.resLow, ar.copyLow,
          ar.placePub.1, ar.placePub.2⟩
        ⟨po.hp, ar.codeEq, ev₁, ev₂⟩)
  exact
    ⟨hsub.1, by
      rw [← ar.codeEq]
      exact SameLeak.tick_seq (SameLeak.seq_normal po.hp.step hsub.2)⟩

/-- Assignments `.assign p rhs` preserve `RefAgree` and `SameLeak`. -/
private theorem assign_sameLeak {pe : PairEnv} {p : Core.Place} {rhs : Exp}
    (ihR : SameLeakHyp pe rhs) : SameLeakHyp pe (.assign p rhs) := fun g hg => by
  obtain ⟨r₀, a₁, r₀Ok⟩ := mBind_ok (by simpa only [lowerExp_assign] using hg.r₁.before.lowered)
  obtain ⟨rt, a₂, tempOk⟩ := mBind_ok r₀Ok.2
  rcases rt with ⟨tc, td, ts⟩
  obtain ⟨c, a₃, cOk⟩ := mBind_ok tempOk.2
  obtain ⟨r, a₄, rOk⟩ := mBind_ok cOk.2
  obtain ⟨cc, a₅, ccOk⟩ := mBind_ok rOk.2
  obtain ⟨hcode, ha₅⟩ := M.pure_ok.1 ccOk.2
  have ccOk' : copy g.low.scope.width r.ty ts r.loc.dest a₄ = .ok (cc, g.low.after) := by
    rw [← ha₅]
    exact ccOk.1
  rcases typed_assign hg.r₁.before.typed with ⟨_, t, tyR, hta⟩
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, borrowR, _⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨oR, hoR, hchk1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  obtain ⟨pl, hpl, hchk2⟩ := exBind_ok hchk1
  split at hchk2
  · simp [LabelCheck.refuse] at hchk2
  rename_i hi
  have g₅ :=
    grows_copy'
      (by
        rw [← hg.ct.inv₁.scopeWidth]
        exact ccOk')
  obtain ⟨home, shape, srcIs⟩ :=
    tempFor_shape (ty := t) ⟨tc, td, ts, a₂⟩
      (by
        rw [← resolvePlace_ty hg.r₁.before.agrees p r₀Ok.1 hta.place]
        exact tempOk.1)
  exact
    assign_run hg ihR
      ⟨grows_resolvePlace' r₀Ok.1, grows_tempFor' tempOk.1, grows_lowerExp' cOk.1,
        grows_resolvePlace' rOk.1, g₅, hta.place, hta.rhs, fun t' ht => (hta.someImp t' ht).1,
        ⟨_, borrowR⟩, hoR, ⟨hpl, Bool.eq_false_iff.2 hi⟩, shape, srcIs, cOk.1, rOk.1, ccOk', hcode⟩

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

/-- Proof-only allocator and lowering premises for `letIn_bound_push`. -/
private structure LetPushData (run : Run .w64) (scope : Lower.Scope)
    (a₀ aBound aBody aAfter : Alloc) (ty : Ty) (vhome : Home) (body : Exp) (dest : Dest)
    (bodyCode : Flat.Stmt) : Prop where
  /-- allocator grows across home allocation -/
  growsHome : Alloc.Grows a₀ aBound
  /-- allocator grows across initializer lowering -/
  growsBound : Alloc.Grows aBound aBody
  /-- final frame usage fits in `run.dataBytes` -/
  fits : aAfter.dataMax ≤ run.dataBytes
  /-- lowering `body` in the pushed scope succeeds -/
  bodyLow : lowerExp (scope.push ⟨ty, vhome, true⟩) body dest aBody = .ok (bodyCode, aAfter)

/-- Proof-only pre-state and `LetHome` premises for `letIn_bound_push`. -/
private structure LetPushIn (run : Run .w64) (scope : Lower.Scope) (a₀ aBound : Alloc) (ty : Ty)
    (vhome : Home) (tyB : Option Ty) (hdH : Dest) (body : Exp) (st stB : Core.State) (v : Val)
    (fst fstH : Flat.State 64) : Prop where
  /-- Core and Flat invariant before the `letIn` -/
  inv : Inv run scope a₀ st fst
  /-- home setup modifies only fresh slots above `a₀` -/
  ofH : OnlyFresh a₀ { fst with cost := fst.cost + 1 } fstH
  /-- `LetHome` evidence for the new variable -/
  lh : LetHome run scope a₀ aBound ⟨ty, vhome, true⟩ hdH fstH
  /-- any normal initializer type equals `ty` -/
  tyEq : ∀ t', tyB = some t' → t' = ty
  /-- borrow soundness holds for `body` in `stB.push v` -/
  sound : Borrow.NoAlias.Visit.sound .w64 ⟨body, stB.push v⟩ = true

/-- One side of pushing the normal initializer result onto `Inv` and outer `Keeps` in `letIn`. -/
private theorem letIn_bound_push {run : Run .w64}
    {scope a₀ aBound aBody aAfter ty vhome tyB hdH boundCode body dest bodyCode st stB v fst fstH
      fstB fB}
    (hdata : LetPushData run scope a₀ aBound aBody aAfter ty vhome body dest bodyCode)
    (hin : LetPushIn run scope a₀ aBound ty vhome tyB hdH body st stB v fst fstH)
    (hfe : Flat.exec run.flat fB boundCode fstH = .normal fstB)
    (finB :
      Finish run scope aBound tyB hdH { fstH with cost := fstH.cost + run.work } ⟨.normal v, stB⟩
        (Flat.exec run.flat fB boundCode { fstH with cost := fstH.cost + run.work })) :
    Inv run (scope.push ⟨ty, vhome, true⟩) aBody (stB.push v) fstB ∧
      Keeps run scope a₀ none .none fst fstB := by
  have finU := finish_uncharge_exec finB
  rw [hfe] at finU
  obtain ⟨_, fn⟩ := finish_normal_inv finU
  obtain rfl := Flat.Outcome.normal.inj fn.eq
  have hfin_c :
    Finish run scope aBound tyB hdH { fstH with cost := fstH.cost + run.work } ⟨.normal v, stB⟩
      ((Flat.Outcome.normal fstB).addCost run.work) := by
    have heq :=
      (exec_addCost (width := Width.w64.bits) run.flat run.work fB boundCode fstH).trans
        (congrArg (Flat.Outcome.addCost run.work) hfe)
    rwa [heq] at finB
  obtain ⟨hval, invAhead, _⟩ := hfin_c.2
  obtain ⟨t', ht', unitOk⟩ := hval
  have ht_eq := hin.tyEq t' ht'
  rw [ht_eq] at ht' unitOk
  have fh :=
    hin.lh.fresh aBody hdata.growsBound
      (Nat.le_trans (grows_lowerExp' hdata.bodyLow).size hdata.fits)
  exact
    ⟨((fn.inv.realloc hin.inv.allocated).push (nv := ⟨ty, vhome, true⟩) fh
            (hin.lh.holds _ _ _ (fn.keeps.reads hin.lh.dest) unitOk (fn.holds _ · ht'))
            ((Bool.and_eq_true _ _).mp hin.sound).1).withCost
        (Nat.le_trans (Nat.le_add_right fstB.cost run.work) invAhead.cost),
      (Keeps.tick.then hin.ofH.keeps).then
        (fn.keeps.fromFresh hdata.growsHome (fun n hn => hin.lh.slotsAbove n hn)
          fun t cell ht hc s hs pos => by
          rw [ht'] at ht
          cases ht
          exact hin.lh.bytesAbove cell (by simpa [destCell] using hc) s hs pos)⟩

/-- Proof-only lowering, typing, and borrow premises for `letIn_runBody`. -/
private structure LetBodyLow {pe ty bound body} (g : ExpCtx pe (.letIn ty bound body))
    (aBound aBody aAfter : Alloc) (bodyCode : Flat.Stmt) (vhome : Home) (tyB : Option Ty)
    (loans : List Borrow.Loan) : Prop where
  /-- allocator grows across home allocation -/
  growsHome : Alloc.Grows g.low.before aBound
  /-- allocator grows across initializer lowering -/
  growsBound : Alloc.Grows aBound aBody
  /-- final frame usage fits in the first run -/
  fits₁ : aAfter.dataMax ≤ pe.run₁.dataBytes
  /-- final frame usage fits in the second run -/
  fits₂ : aAfter.dataMax ≤ pe.run₂.dataBytes
  /-- final work fits in the first run -/
  work₁ : aAfter.work ≤ pe.run₁.work
  /-- final work fits in the second run -/
  work₂ : aAfter.work ≤ pe.run₂.work
  /-- normal initializer typing implies `ty` and body typing -/
  someImp :
    ∀ t', tyB = some t' → t' = ty ∧ Check.typeOf (g.chk.ctx.push ty .local) body = .ok g.chk.ty
  /-- `body` passes borrow checking under `loans` -/
  borrowBody : ∃ rB, Borrow.borrowExp (g.chk.ctx.push ty .local) loans g.chk.liveAfter body = .ok rB
  /-- lowering `body` in the pushed scope produces `(bodyCode, aAfter)` -/
  bodyLow :
    lowerExp (g.low.scope.push ⟨ty, vhome, true⟩) body g.low.dest aBody = .ok (bodyCode, aAfter)

/-- Proof-only post-initializer runtime and CT-check premises for `letIn_runBody`. -/
private structure LetBodyRun {pe ty bound body} (g : ExpCtx pe (.letIn ty bound body))
    (cell : LabelCheck.Cell) (aBound : Alloc) (hc boundCode : Flat.Stmt) (vhome : Home) (hdH : Dest)
    (tyB : Option Ty) (ctOutBody : LabelCheck.Out) (stB₁ stB₂ : Core.State) (v₁ v₂ : Val)
    (fstH₁ fstH₂ fstB₁ fstB₂ : Flat.State 64) (f₁ f₂ : Nat) : Prop where
  /-- home setup evidence -/
  hp :
    HomePrep pe.toPairRuns g.low.scope g.low.before aBound ⟨ty, vhome, true⟩ hc hdH
      { g.fst₁ with cost := g.fst₁.cost + 1 } { g.fst₂ with cost := g.fst₂.cost + 1 } fstH₁ fstH₂
  /-- first Core run evaluates `bound` to `⟨.normal v₁, stB₁⟩` -/
  eval₁ : bound.eval pe.run₁.core g.st₁.tick = some ⟨.normal v₁, stB₁⟩
  /-- second Core run evaluates `bound` to `⟨.normal v₂, stB₂⟩` -/
  eval₂ : bound.eval pe.run₂.core g.st₂.tick = some ⟨.normal v₂, stB₂⟩
  /-- first uncharged Flat run reaches `fstB₁` -/
  exec₁ : Flat.exec pe.run₁.flat f₁ boundCode fstH₁ = .normal fstB₁
  /-- second uncharged Flat run reaches `fstB₂` -/
  exec₂ : Flat.exec pe.run₂.flat f₂ boundCode fstH₂ = .normal fstB₂
  /-- first charged `Finish` evidence for `bound` -/
  finC₁ :
    Finish pe.run₁ g.low.scope aBound tyB hdH { fstH₁ with cost := fstH₁.cost + pe.run₁.work }
      ⟨.normal v₁, stB₁⟩
      (Flat.exec pe.run₁.flat f₁ boundCode { fstH₁ with cost := fstH₁.cost + pe.run₁.work })
  /-- second charged `Finish` evidence for `bound` -/
  finC₂ :
    Finish pe.run₂ g.low.scope aBound tyB hdH { fstH₂ with cost := fstH₂.cost + pe.run₂.work }
      ⟨.normal v₂, stB₂⟩
      (Flat.exec pe.run₂.flat f₂ boundCode { fstH₂ with cost := fstH₂.cost + pe.run₂.work })
  /-- relational label invariant in the pushed cell stack -/
  rel : LabelSound.Rel ⟨pe.lctx₁.labels, cell :: g.cells⟩ (stB₁.push v₁) (stB₂.push v₂)
  /-- reference cells agree in the pushed cell stack -/
  refAgree : RefAgree (cell :: g.cells) (stB₁.push v₁) (stB₂.push v₂)
  /-- `body` passes `LabelCheck.ctCheck` in the pushed cell stack -/
  chkBody :
    LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (cell :: g.cells) false body = .ok ctOutBody
  /-- `body` passes `ctLowerOk` in the pushed cell stack -/
  lowBody : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ (cell :: g.cells) false body = true

/-- Executing the body of `.letIn ty bound body` after a normal initializer yields `RefAgree` and
`SameLeak` on `bodyCode`. -/
private theorem letIn_runBody
    {pe ty bound body cell aBound aBody aAfter hc boundCode bodyCode vhome hdH tyB loans ctOutBody
      stB₁ stB₂ v₁ v₂ fstH₁ fstH₂ fstB₁ fstB₂ f₁ f₂}
    {g : ExpCtx pe (.letIn ty bound body)} (hg : g.Ok) (ihBody : SameLeakHyp pe body)
    (hlow : LetBodyLow g aBound aBody aAfter bodyCode vhome tyB loans)
    (hrun :
      LetBodyRun g cell aBound hc boundCode vhome hdH tyB ctOutBody stB₁ stB₂ v₁ v₂ fstH₁ fstH₂
        fstB₁ fstB₂ f₁ f₂) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ bodyCode fstB₁ fstB₂ := by
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hrun.eval₁, hrun.eval₂] at ev₁ ev₂
  obtain ⟨outBody₁, evBody₁, hout₁⟩ := Option.map_eq_some_iff.1 ev₁
  obtain ⟨outBody₂, evBody₂, hout₂⟩ := Option.map_eq_some_iff.1 ev₂
  have hvB :
    ∀ {run : Run .w64} {st stB : Core.State} {v : Val},
      bound.eval run.core st.tick = some ⟨.normal v, stB⟩ →
        ∀ x ∈ Borrow.NoAlias.visits run.core body (stB.push v),
          x ∈ Borrow.NoAlias.visits run.core (.letIn ty bound body) st :=
    fun he _ mv => by
    rw [Borrow.NoAlias.visits.eq_def]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [he, mv]))
  have typedBody : Check.typeOf (g.chk.ctx.push ty .local) body = .ok g.chk.ty := by
    have finU := finish_uncharge_exec hrun.finC₁
    rw [hrun.exec₁] at finU
    obtain ⟨t', ht', _⟩ := finU.2.1
    exact (hlow.someImp t' ht').2
  obtain ⟨invPush₁, keeps₁⟩ :=
    letIn_bound_push ⟨hlow.growsHome, hlow.growsBound, hlow.fits₁, hlow.bodyLow⟩
      ⟨hg.r₁.before.inv, hrun.hp.of₁, hrun.hp.lh₁, fun t' ht => (hlow.someImp t' ht).1,
        (hg.r₁.before.sound _ (hvB hrun.eval₁ _ (visits_self _ _ _))).1⟩
      hrun.exec₁ hrun.finC₁
  obtain ⟨invPush₂, keeps₂⟩ :=
    letIn_bound_push ⟨hlow.growsHome, hlow.growsBound, hlow.fits₂, hlow.bodyLow⟩
      ⟨hg.r₂.before.inv, hrun.hp.of₂, hrun.hp.lh₂, fun t' ht => (hlow.someImp t' ht).1,
        (hg.r₂.before.sound _ (hvB hrun.eval₂ _ (visits_self _ _ _))).1⟩
      hrun.exec₂ hrun.finC₂
  have gBody := grows_lowerExp' hlow.bodyLow
  obtain ⟨hrefPop, slBody⟩ :=
    runPushedBody (cell := cell) (nv := ⟨ty, vhome, true⟩) (binder := .local) (loans := loans) hg
      ihBody
      ⟨hrun.hp.lh₁.fresh aBody hlow.growsBound (Nat.le_trans gBody.size hlow.fits₁),
        hrun.hp.lh₂.fresh aBody hlow.growsBound (Nat.le_trans gBody.size hlow.fits₂), keeps₁,
        keeps₂, invPush₁, invPush₂, hrun.rel, hrun.refAgree, hlow.fits₁, hlow.fits₂, hlow.work₁,
        hlow.work₂, rfl⟩
      ⟨hlow.bodyLow, typedBody, fun _ h => h, hlow.borrowBody, by sites_within, evBody₁, evBody₂,
        hvB hrun.eval₁, hvB hrun.eval₂, hrun.chkBody, hrun.lowBody⟩
  exact ⟨by simpa [← hout₁, ← hout₂, Outcome.pop] using hrefPop, slBody⟩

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

/-- Proof-only induction hypotheses for `bound` and `body` of `.letIn`. -/
private structure LetHyps (pe : PairEnv) (bound body : Exp) : Prop where
  /-- induction hypothesis for the initializer `bound` -/
  ihB : SameLeakHyp pe bound
  /-- induction hypothesis for the body `body` -/
  ihBody : SameLeakHyp pe body

/-- Proof-only prepared home, body lowering, and evaluation premises for `letIn_dispatch`. -/
private structure LetDispatchIn {pe ty bound body} (g : ExpCtx pe (.letIn ty bound body))
    (aBound aBody aAfter : Alloc) (hc boundCode bodyCode : Flat.Stmt) (vhome : Home) (hdH : Dest)
    (tyB : Option Ty) (loans : List Borrow.Loan) (outB₁ outB₂ : Core.Outcome)
    (fstH₁ fstH₂ : Flat.State 64) : Prop where
  /-- body lowering, typing, and borrow premises -/
  low : LetBodyLow g aBound aBody aAfter bodyCode vhome tyB loans
  /-- prepared home output for `bound` -/
  po :
    PrepHomeOut g bound g.low.before aBound aBody ⟨ty, vhome, true⟩ hc boundCode hdH tyB
      (g.chk.liveAfter ++ Borrow.usedLevels (g.chk.ctx.push ty .local) body) outB₁ outB₂ fstH₁ fstH₂
  /-- Core evaluation of `.letIn` on the first run -/
  ev₁ :
    (match some outB₁ with
      | some ⟨.normal v, s⟩ => (body.eval pe.run₁.core (s.push v)).map Outcome.pop
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) =
      some g.out₁
  /-- Core evaluation of `.letIn` on the second run -/
  ev₂ :
    (match some outB₂ with
      | some ⟨.normal v, s⟩ => (body.eval pe.run₂.core (s.push v)).map Outcome.pop
      | some ⟨sig, s⟩ => some ⟨sig, s⟩
      | none => none) =
      some g.out₂

/-- Reference-bound branch of `letIn_sameLeak`, where `refBound` succeeds with `(cell, direct)`. -/
private theorem letIn_refBound_branch
    {pe ty bound body cell direct aBound aBody aAfter hc boundCode bodyCode vhome hdH tyB loans
      outB₁ outB₂ fstH₁ fstH₂}
    {g : ExpCtx pe (.letIn ty bound body)} (hg : g.Ok) (ihBody : SameLeakHyp pe body)
    (hrb : refBound g.cells bound = some (.ok (cell, direct)))
    (d :
      LetDispatchIn g aBound aBody aAfter hc boundCode bodyCode vhome hdH tyB loans outB₁ outB₂
        fstH₁ fstH₂) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (seqs [boundCode, bodyCode]) fstH₁ fstH₂ := by
  obtain ⟨hchkBody, hlowBody, idxOk⟩ := letIn_refBound_ok hrb hg.hchk hg.hlow
  obtain ⟨v, rbo⟩ :=
    refBound_sameLeak (req :=
      ⟨bound, ⟨g.low.scope, hdH, aBound, aBody, boundCode⟩,
        ⟨g.chk.ctx, tyB, g.chk.loans,
          g.chk.liveAfter ++ Borrow.usedLevels (g.chk.ctx.push ty .local) body⟩,
        outB₁, outB₂, rfl, rfl, d.po.rP₁, d.po.rP₂, d.po.hp.hdA, ⟨cell, direct, hrb⟩, idxOk⟩)
      d.po.ctP
  obtain ⟨f₁P, finC₁⟩ := d.po.rP₁.finish
  obtain ⟨f₂P, finC₂⟩ := d.po.rP₂.finish
  have hev₁ := d.po.rP₁.eval
  have hev₂ := d.po.rP₂.eval
  have hv₁ := rbo.val₁
  have hv₂ := rbo.val₂
  dsimp only at hv₁ hv₂ finC₁ finC₂ hev₁ hev₂
  have fin₁ := finish_uncharge_exec finC₁
  have fin₂ := finish_uncharge_exec finC₂
  rw [hv₁] at fin₁ finC₁ hev₁
  rw [hv₂] at fin₂ finC₂ hev₂
  obtain ⟨fstB₁, fn₁⟩ := finish_normal_inv fin₁
  obtain ⟨fstB₂, fn₂⟩ := finish_normal_inv fin₂
  obtain ⟨_, h1, top₁⟩ :=
    LabelSound.refBound_run (s :=
      ⟨g.cells, bound, cell, direct, pe.run₁.core, g.st₁.tick, .value v g.st₁.tick.tick⟩) hrb
      hg.ct.tick.rel.holds₁ hev₁
  obtain ⟨_, h2, top₂⟩ :=
    LabelSound.refBound_run (s :=
      ⟨g.cells, bound, cell, direct, pe.run₂.core, g.st₂.tick, .value v g.st₂.tick.tick⟩) hrb
      hg.ct.tick.rel.holds₂ hev₂
  cases h1
  cases h2
  obtain ⟨hrefEnd, slBody⟩ :=
    letIn_runBody hg ihBody d.low
      ⟨d.po.hp, hev₁, hev₂, fn₁.eq, fn₂.eq, finC₁, finC₂,
        LabelSound.Rel.push (p := ⟨cell, v, v⟩) hg.ct.tick.tick.rel
          ⟨top₁, top₂, fun _ _ => rfl, fun _ => ValAgree.refl _ _, fun _i _p _t _u _v _w h1 h2 => by
            dsimp only at h1 h2
            rw [h1] at h2
            cases h2
            rfl⟩,
        fun idx c hc' href => by
        cases idx with
        | zero => simp [Core.State.push]
        | succ k => exact hg.ct.refAgree k c hc' href,
        hchkBody, hlowBody⟩
  exact
    ⟨hrefEnd,
      SameLeak.seq_normal
        ⟨hg.ct.reach₁ ⟨f₁P, fn₁.eq⟩, hg.ct.reach₂ ⟨f₂P, fn₂.eq⟩, rbo.sameLeak.uncharge⟩ slBody⟩

/-- Non-reference branch of `letIn_sameLeak`, where `refBound` returns `none`. -/
private theorem letIn_plain_branch
    {pe ty bound body aBound aBody aAfter hc boundCode bodyCode vhome hdH tyB loans outB₁ outB₂
      fstH₁ fstH₂}
    {g : ExpCtx pe (.letIn ty bound body)} (hg : g.Ok) (ihs : LetHyps pe bound body)
    (hrb : refBound g.cells bound = none)
    (d :
      LetDispatchIn g aBound aBody aAfter hc boundCode bodyCode vhome hdH tyB loans outB₁ outB₂
        fstH₁ fstH₂) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (seqs [boundCode, bodyCode]) fstH₁ fstH₂ := by
  have hchk := hg.hchk
  have hlowOk := hg.hlow
  simp only [LabelCheck.ctCheck, hrb, ctLowerOk] at hchk hlowOk
  obtain ⟨ob, hob, hretry⟩ := bind_eq_ok hchk
  simp only [hob, ctCheck_exit_false' hob, Bool.or_false, Bool.and_eq_true] at hretry hlowOk
  obtain ⟨_, hretry', _⟩ := bind_eq_ok hretry
  have swB : SitesWithin bound (.letIn ty bound body) := by sites_within
  exact
    subExp_seq_sameLeak (rest := bodyCode) (fst₁ := fstH₁) (fst₂ := fstH₂) (charge₁ := pe.run₁.work)
      (charge₂ := pe.run₂.work) hg ihs.ihB
      ⟨d.po.ctP, d.po.rP₁, d.po.rP₂, fun s sg m => swB.1 (s, sg) m, hob, hlowOk.1, d.po.hp.hdA,
        d.po.hp.hnc, stopStates_of_match d.ev₁ d.ev₂⟩
      fun n => by
      have he₁' := d.po.rP₁.eval
      have he₂' := d.po.rP₂.eval
      have hne₁ : outB₁ = ⟨.normal n.v₁, n.st₁'⟩ := n.eq₁
      have hne₂ : outB₂ = ⟨.normal n.v₂, n.st₂'⟩ := n.eq₂
      dsimp only at he₁' he₂'
      rw [hne₁] at he₁'
      rw [hne₂] at he₂'
      have mkRf :
        ∀ {o : Oracle} {run : Run .w64} {st st' : Core.State} {v : Val},
          run.core = ⟨.w64, pe.env o, o⟩ →
            LabelSound.Holds g.cells st →
            bound.eval run.core st.tick = some ⟨.normal v, st'⟩ → Borrow.NoAlias.refFree v = true :=
        fun {_ _ st st' v} heq hh hevB => by
        simpa [Signal.free] using
          (LabelSound.runMode (env := pe.env) (s :=
              ⟨.w64, _, ⟨⟨pe.lctx₁.labels, g.retTree⟩, g.cells, none, false⟩, bound, ob, st.tick,
                ⟨.normal v, st'⟩⟩)
              hg.rctx.envOk (ctCheck_implies_check' hob) hh.tick (eval_of_coreEq heq hevB)).free
      let tLet :=
        retryLetTree
          (fun t =>
            LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (⟨t, false⟩ :: g.cells) false body)
          (tyLeafCount ty + 1) ob.tree
      exact
        letIn_runBody hg ihs.ihBody d.low
          ⟨d.po.hp, he₁', he₂', n.fn₁.eq, n.fn₂.eq, n.finC₁, n.finC₂,
            LabelSound.Rel.push_free (p := ⟨tLet, n.v₁, n.v₂⟩) n.rel
              ⟨mkRf hg.rctx.env₁ hg.ct.rel.holds₁ he₁', mkRf hg.rctx.env₂ hg.ct.rel.holds₂ he₂',
                letIn_retry_mono n.valAgree⟩,
            refAgree_push_nonref n.refAgree, retryLetTree_ok hretry', hlowOk.2⟩

/-- Dispatching between the reference-bound and plain branches of `letIn_sameLeak`. -/
private theorem letIn_dispatch
    {pe ty bound body aBound aBody aAfter hc boundCode bodyCode vhome hdH tyB loans outB₁ outB₂
      fstH₁ fstH₂}
    {g : ExpCtx pe (.letIn ty bound body)} (hg : g.Ok) (ihs : LetHyps pe bound body)
    (d :
      LetDispatchIn g aBound aBody aAfter hc boundCode bodyCode vhome hdH tyB loans outB₁ outB₂
        fstH₁ fstH₂) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (seqs [boundCode, bodyCode]) fstH₁ fstH₂ := by
  cases hrb : refBound g.cells bound with
  | some label =>
    cases label with
    | error _ =>
      have hk := hg.hchk
      simp [LabelCheck.ctCheck, LabelCheck.checkLetRef, hrb, bind, Except.bind] at hk
    | ok cd =>
      rcases cd with ⟨cell, direct⟩
      exact letIn_refBound_branch hg ihs.ihBody hrb d
  | none => exact letIn_plain_branch hg ihs hrb d

/-- Local bindings `.letIn ty bound body` preserve `RefAgree` and `SameLeak`. -/
private theorem letIn_sameLeak {pe : PairEnv} {ty : Ty} {bound body : Exp}
    (ihB : SameLeakHyp pe bound) (ihBody : SameLeakHyp pe body) :
    SameLeakHyp pe (.letIn ty bound body) := fun g hg => by
  obtain ⟨_, inner, hafter⟩ :=
    withinScope_ok (by simpa only [lowerExp_letIn] using hg.r₁.before.lowered)
  obtain ⟨vhome, aHome, homeOk⟩ := mBind_ok inner
  obtain ⟨rh, aBound, destOk⟩ := mBind_ok homeOk.2
  rcases rh with ⟨hc, hdH⟩
  obtain ⟨boundCode, aBody, boundOk⟩ := mBind_ok destOk.2
  obtain ⟨bodyCode, aAfter, bodyOk⟩ := mBind_ok boundOk.2
  obtain ⟨hcode, haAfter⟩ := M.pure_ok.1 bodyOk.2
  have fitsAll₁ : aAfter.dataMax ≤ pe.run₁.dataBytes := by
    simpa [haAfter, hafter] using hg.r₁.before.fits
  have fitsAll₂ : aAfter.dataMax ≤ pe.run₂.dataBytes := by
    simpa [haAfter, hafter] using hg.r₂.before.fits
  have workAll₁ : aAfter.work ≤ pe.run₁.work := by
    simpa [haAfter, hafter] using hg.r₁.before.workFits
  have workAll₂ : aAfter.work ≤ pe.run₂.work := by
    simpa [haAfter, hafter] using hg.r₂.before.workFits
  obtain ⟨tyB, htl⟩ := typed_let hg.r₁.before.typed
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨loansB, borrowB, hb2⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, borrowBody, _⟩ := exBind_ok hb2
  have gH := (grows_homeFor' homeOk.1).trans (grows_homeDest' destOk.1)
  have gB := grows_lowerExp' boundOk.1
  have gBody := grows_lowerExp' bodyOk.1
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : bound.eval pe.run₁.core g.st₁.tick <;> simp [hev₁] at ev₁
  cases hev₂ : bound.eval pe.run₂.core g.st₂.tick <;> simp [hev₂] at ev₂
  rename_i outB₁ outB₂
  let loans :=
    loansB.map (fun x => { holder := (g.chk.ctx.push ty .local).vars.length - 1, target := x }) ++
      g.chk.loans
  rcases
    prepIntoHome (nv := ⟨ty, vhome, true⟩) hg
      ⟨Alloc.Grows.refl _, gH, Nat.le_trans (gB.trans gBody).size fitsAll₁,
        Nat.le_trans (gB.trans gBody).size fitsAll₂, Nat.le_trans gBody.size fitsAll₁,
        Nat.le_trans gBody.size fitsAll₂, Nat.le_trans gBody.work workAll₁,
        Nat.le_trans gBody.work workAll₂,
        homeShape ⟨g.low.scope.width, ty, g.low.before, aHome, aBound, vhome, hc, hdH⟩ homeOk.1
          destOk.1⟩
      ⟨boundOk.1, htl.bound, fun t' ht => (htl.someImp t' ht).1, ⟨_, borrowB⟩, by sites_within,
        hev₁, hev₂, fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ mv)⟩ with
    ⟨fstH₁, fstH₂, po⟩
  have htail :=
    letIn_dispatch hg ⟨ihB, ihBody⟩
      ⟨⟨gH, gB, fitsAll₁, fitsAll₂, workAll₁, workAll₂, htl.someImp, ⟨_, borrowBody⟩, bodyOk.1⟩, po,
        ev₁, ev₂⟩
  exact
    ⟨htail.1, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal po.hp.step htail.2)⟩

/-! ## Multi-way branches: `switch` and `matchEnum` -/

/-- Proof-only unpacked lowering, typing, borrow, and CT-check data for `switch_sameLeak`. -/
private structure SwitchCtx {pe scrut cases arms dflt}
    (g : ExpCtx pe (.switch scrut cases arms dflt)) (sScrut : Core.Scalar) (c₁ : Flat.Stmt)
    (op : Flat.Operand) (dfltCode chain : Flat.Stmt) (m₀ m₁ m₂ : Alloc) (la : LabelTree)
    (oArms oDflt : LabelCheck.Out) (n : Nat) : Prop where
  /-- allocator grows across `atomSrc` -/
  grows₀ : Alloc.Grows g.low.before m₀
  /-- lowering the scrutinee operand yields `(c₁, op)` -/
  opLow : Lower.atomOperand g.low.scope scrut m₀ = .ok ((c₁, op), m₁)
  /-- lowering the default branch yields `(dfltCode, m₂)` -/
  dfltLow : lowerExp g.low.scope dflt g.low.dest m₁ = .ok (dfltCode, m₂)
  /-- lowering the case chain yields `(chain, g.low.after)` -/
  chainLow : lowerCases g.low.scope cases arms dfltCode op g.low.dest m₂ = .ok (chain, g.low.after)
  /-- scrutinee scalar is not `i32` -/
  notI32 : sScrut ≠ .i32
  /-- every case constant fits in `sScrut` -/
  fits : ∀ c ∈ cases, c < sScrut.size g.chk.ctx.width
  /-- default branch typing and type-join implication -/
  dfltTyped :
    ∃ dfltTy, Check.typeOf g.chk.ctx dflt = .ok dfltTy ∧ ∀ t, dfltTy = some t → g.chk.ty = some t
  /-- per-arm typing and type-join implication -/
  armTypedAt :
    ∀ k arm,
      armAt arms k = some arm →
        ∃ tyArm, Check.typeOf g.chk.ctx arm = .ok tyArm ∧ ∀ t, tyArm = some t → g.chk.ty = some t
  /-- borrow checking succeeds for `arms` and `dflt` -/
  borrowed :
    (∃ rA, Borrow.borrowCases g.chk.ctx g.chk.loans g.chk.liveAfter arms = .ok rA) ∧
      ∃ rD, Borrow.borrowExp g.chk.ctx g.chk.loans g.chk.liveAfter dflt = .ok rD
  /-- `ctCheck` succeeds on `arms` and `dflt` -/
  ctChecked :
    LabelCheck.ctCheckArms ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false arms = .ok oArms ∧
      LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false dflt = .ok oDflt
  /-- `ctLowerOk` succeeds on `arms` and `dflt` -/
  lowOk :
    ctLowerOkArms ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false arms = true ∧
      ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ g.cells false dflt = true
  /-- scrutinee evaluates to `(.scalar sScrut n)` in both states -/
  evalScrut :
    scrut.eval .w64 g.st₁.cells = some (.scalar sScrut n) ∧
      scrut.eval .w64 g.st₂.cells = some (.scalar sScrut n)
  /-- scrutinee label `la` is public -/
  labelPub : atomLabel g.cells scrut = .ok la ∧ la.isSecret = false

/-- Proof-only single-side scrutinee invariant and value premises for `switch_chainReady`. -/
private structure SwitchSideIn (run : Run .w64) (scope : Lower.Scope) (scrut : Atom)
    (sScrut : Core.Scalar) (op : Flat.Operand) (m₀ : Alloc) (n : Nat) (st : Core.State)
    (fst0 fst' : Flat.State 64) : Prop where
  /-- pre-operand lowering invariant -/
  inv₀ : Inv run scope m₀ st.tick fst0
  /-- scrutinee operand evaluates to `n` -/
  ew : op.eval fst'.frame = BitVec.ofNat 64 n
  /-- scrutinee evaluates to `.scalar sScrut n` -/
  vs : scrut.eval .w64 st.cells = some (.scalar sScrut n)

/-- Building `ChainReady` for one side of `switch_dispatch`. -/
private theorem switch_chainReady
    {pe scrut cases arms dflt sScrut c₁ op dfltCode chain m₀ m₁ m₂ la oArms oDflt n run st fst0
      fst'}
    {g : ExpCtx pe (.switch scrut cases arms dflt)} (hg : g.Ok)
    (sc : SwitchCtx g sScrut c₁ op dfltCode chain m₀ m₁ m₂ la oArms oDflt n)
    (side : SwitchSideIn run g.low.scope scrut sScrut op m₀ n st fst0 fst') :
    ChainReady m₂ fst' op cases n := by
  have hle : sScrut.size .w64 ≤ 2 ^ 64 := by cases sScrut <;> decide
  exact
    ⟨by decide, side.ew, fun j hj =>
      Nat.lt_of_lt_of_le
        (atomOperand_below (c := ⟨run, g.low.scope, m₀, st.tick, fst0⟩) side.inv₀ ⟨scrut, c₁, j, m₁⟩
          (by simpa [hj] using sc.opLow))
        (grows_lowerExp' sc.dfltLow).slots,
      Nat.lt_of_lt_of_le (side.inv₀.atom_lt side.vs) hle, fun c' hc' =>
      Nat.lt_of_lt_of_le (sc.fits c' hc')
        (by
          rw [hg.r₁.before.agrees.width, hg.ct.inv₁.scopeWidth]
          exact hle)⟩

/-- Proof-only induction hypotheses for the arms and default branch of `.switch`. -/
private structure SwitchHyps (pe : PairEnv) (arms : ExpList) (dflt : Exp) : Prop where
  /-- induction hypothesis for the switch arms -/
  ihArms : SameLeakArmsHyp pe arms
  /-- induction hypothesis for the default branch -/
  ihDflt : SameLeakHyp pe dflt

/-- Case-chain dispatch step of `switch_sameLeak` after lowering the scrutinee operand. -/
private theorem switch_dispatch
    {pe scrut cases arms dflt sScrut c₁ op dfltCode chain m₀ m₁ m₂ la oArms oDflt n fst₁' fst₂'}
    {g : ExpCtx pe (.switch scrut cases arms dflt)} (hg : g.Ok) (ihs : SwitchHyps pe arms dflt)
    (sc : SwitchCtx g sScrut c₁ op dfltCode chain m₀ m₁ m₂ la oArms oDflt n)
    (aout :
      AtomPubOut
        (g.ctState.tick.withFresh m₀ { g.fst₁ with cost := g.fst₁.cost + 1 }
          { g.fst₂ with cost := g.fst₂.cost + 1 })
        ⟨scrut, c₁, op, m₁, la, sScrut, n⟩ fst₁' fst₂') :
    RefAgree g.cells g.out₁.state g.out₂.state ∧ SameLeak pe.lctx₁ pe.lctx₂ chain fst₁' fst₂' := by
  have g₁ := grows_atomOperand' sc.opLow
  have g₂ := grows_lowerExp' sc.dfltLow
  have g12 := sc.grows₀.trans (g₁.trans g₂)
  have g₃ :=
    lowerCases_grows arms g.low.scope cases dfltCode op g.low.dest m₂ chain g.low.after sc.chainLow
  have hn₁ : scrut.evalNat .w64 g.st₁.cells = some n := by simp [Atom.evalNat, sc.evalScrut.1]
  have hn₂ : scrut.evalNat .w64 g.st₂.cells = some n := by simp [Atom.evalNat, sc.evalScrut.2]
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂, hn₁, hn₂] at ev₁ ev₂
  obtain ⟨_, dfltTyped, dfltJoin⟩ := sc.dfltTyped
  have ct₀ := hg.ct.tick.ofFresh sc.grows₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  have ew₁ := aout.word₁
  have ew₂ := aout.word₂
  rw [Scalar.word_of_ne .w64 sc.notI32] at ew₁ ew₂
  exact
    cases_sameLeak (P := RefAgree g.cells g.out₁.state g.out₂.state) cases arms
      ⟨sc.chainLow, switch_chainReady hg sc ⟨ct₀.inv₁, ew₁, sc.evalScrut.1⟩,
        switch_chainReady hg sc ⟨ct₀.inv₂, ew₂, sc.evalScrut.2⟩⟩
      ⟨fun hnone f1 f2 of1 of2 => by
        simp only [hnone] at ev₁ ev₂
        exact
          runBranch hg ihs.ihDflt
            ⟨sc.grows₀.trans g₁, g₃, (aout.fresh₁.mono sc.grows₀.slots).trans (of1.mono g12.slots),
              (aout.fresh₂.mono sc.grows₀.slots).trans (of2.mono g12.slots), sc.ctChecked.2,
              sc.lowOk.2⟩
            ⟨sc.dfltLow, dfltTyped, dfltJoin, sc.borrowed.2, by sites_within, ev₁, ev₂, fun _ mv =>
              by
              rw [Borrow.NoAlias.visits.eq_def]
              exact List.mem_cons_of_mem _ (by simp [hg.width₁, hn₁, hnone, mv]), fun _ mv => by
              rw [Borrow.NoAlias.visits.eq_def]
              exact List.mem_cons_of_mem _ (by simp [hg.width₂, hn₂, hnone, mv])⟩,
        fun k arm mA mA' armCode f1 f2 hfirst hat hlowA gA₀ gA₁ of1 of2 => by
        have ar := armAt_some hat
        simp only [hfirst, ar.eval] at ev₁ ev₂
        obtain ⟨tyArm, armTyped, armJoin⟩ := sc.armTypedAt k arm hat
        obtain ⟨oArm, hoA⟩ := ctCheckArms_at sc.ctChecked.1 hat
        exact
          runBranch hg (sameLeakArmsHyp_at ihs.ihArms hat)
            ⟨g12.trans gA₀, gA₁, (aout.fresh₁.mono sc.grows₀.slots).trans (of1.mono g12.slots),
              (aout.fresh₂.mono sc.grows₀.slots).trans (of2.mono g12.slots), hoA,
              ctLowerOkArms_at sc.lowOk.1 hat⟩
            ⟨hlowA, armTyped, armJoin,
              borrowCases_at_ok ⟨g.chk.ctx, g.chk.loans, g.chk.liveAfter, arms, k, arm⟩
                sc.borrowed.1.choose_spec hat,
              ⟨fun _ m => by simp [callSites, ar.calls _ m], fun _ m => by
                simp [externSites, ar.externs _ m], fun _ m => by
                simp [syscallSites, ar.syscalls _ m]⟩,
              ev₁, ev₂, fun _ mv => by
              rw [Borrow.NoAlias.visits.eq_def]
              exact List.mem_cons_of_mem _ (by simp [hg.width₁, hn₁, hfirst, ar.visit, mv]),
              fun _ mv => by
              rw [Borrow.NoAlias.visits.eq_def]
              exact List.mem_cons_of_mem _ (by simp [hg.width₂, hn₂, hfirst, ar.visit, mv])⟩⟩

/-- Switches `.switch scrut cases arms dflt` preserve `RefAgree` and `SameLeak`. -/
private theorem switch_sameLeak {pe scrut cases arms dflt} (ihArms : SameLeakArmsHyp pe arms)
    (ihDflt : SameLeakHyp pe dflt) : SameLeakHyp pe (.switch scrut cases arms dflt) := fun g hg =>
  by
  rcases mBind_ok (by simpa only [lowerExp_switch] using hg.r₁.before.lowered) with
    ⟨⟨_, _, scrutTyL⟩, m₀, h₀⟩
  have hnw : Ty.isWide g.low.scope.width scrutTyL = false := by
    rw [hg.ct.inv₁.scopeWidth]
    exact not_isWide_w64 scrutTyL
  rcases mBind_ok (by simpa only [hnw, Bool.false_eq_true, ↓reduceIte] using h₀.2) with
    ⟨⟨c₁, op⟩, m₁, h₁⟩
  obtain ⟨dfltCode, m₂, h₂⟩ := mBind_ok h₁.2
  obtain ⟨chain, a₃, h₃⟩ := mBind_ok h₂.2
  obtain ⟨hcode, ha₃⟩ := M.pure_ok.1 h₃.2
  have ⟨sScrut, armsTy, dfltTy, scrutTy, notI32, fits, armsTyped, dfltTyped, joined⟩ :=
    typed_switch ⟨scrut, cases, arms, dflt⟩ hg.r₁.before.typed
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, _, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨rB_arms, borrowArms, hb2⟩ := exBind_ok hb1
  obtain ⟨rB_dflt, borrowDflt, _⟩ := exBind_ok hb2
  obtain ⟨la, hla, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  obtain ⟨_, hoa, hchk2⟩ := exBind_ok hchk
  obtain ⟨_, hod, _⟩ := exBind_ok hchk2
  have hlowOk := hg.hlow
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have hla0 : la.isSecret = false := Bool.eq_false_iff.2 hns
  have ev₁ := hg.r₁.eval
  simp only [Exp.eval, hg.width₁] at ev₁
  cases hn₁ : scrut.evalNat .w64 g.st₁.cells <;> simp [hn₁] at ev₁
  rename_i n
  obtain ⟨s', vScrut₁⟩ : ∃ s', scrut.eval .w64 g.st₁.cells = some (.scalar s' n) := by
    cases h : Atom.eval .w64 g.st₁.cells scrut <;> simp only [Atom.evalNat, h] at hn₁
    · cases hn₁
    cases ‹Val› <;> cases hn₁
    exact ⟨_, rfl⟩
  rw [hg.ct.inv₁.tick.atom_scalar hg.r₁.before.agrees scrutTy vScrut₁] at vScrut₁
  have vScrut₂ : scrut.eval .w64 g.st₂.cells = some (.scalar sScrut n) := by
    rw [← Rel.atom_eq (q := ⟨.w64, scrut, la⟩) hg.ct.rel ⟨hla, hla0⟩, vScrut₁]
  have g₀ := grows_atomSrc' h₀.1
  obtain ⟨fst₁', fst₂', aout⟩ :=
    atomOperand_pub_eq (req := ⟨scrut, c₁, op, m₁, la, sScrut, n⟩)
      (hg.ct.tick.ofFresh g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)) ⟨h₁.1, hla, hla0, vScrut₁⟩
  obtain ⟨href, slChain⟩ :=
    switch_dispatch hg ⟨ihArms, ihDflt⟩
      ⟨g₀, h₁.1, h₂.1, by simpa [ha₃] using h₃.1, notI32, fits,
        ⟨dfltTy, dfltTyped, (join_some joined).2⟩, fun k arm hat => by
        obtain ⟨tyArm, armTyped, same⟩ := casesTy_at armsTyped hat
        exact ⟨tyArm, armTyped, fun t ht => (join_some joined).1 t (same t ht)⟩,
        ⟨⟨rB_arms, borrowArms⟩, ⟨rB_dflt, borrowDflt⟩⟩, ⟨hoa, hod⟩, hlowOk, ⟨vScrut₁, vScrut₂⟩,
        ⟨hla, hla0⟩⟩
      aout
  exact
    ⟨href, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal aout.step slChain)⟩

/-- Proof-only evidence that an enum scrutinee resolves to memory home `eh` at slot `a` + `o`. -/
private structure EnumHomeAt (rn : Run .w64) (scope : Lower.Scope) (path : Path) (eh : PathHome)
    (payloads : TyList) (lin : Bool) (fstP : Flat.State Width.w64.bits) (a o : Nat) : Prop where
  /-- `homeIn` maps `path` to `eh` -/
  homeEq : homeIn rn scope path = some eh
  /-- `eh` holds the enum type -/
  tyEq : eh.ty = .enum payloads lin
  /-- when the enum is non-empty, `fstP.frame.slots a + o = eh.addr` -/
  addrEq : 0 < (Ty.enum payloads lin).size .w64 → (fstP.frame.slots a).toNat + o = eh.addr

/-- Shared `matchEnum` context after resolving the scrutinee enum and loading its tag. This mixes
data and proof evidence. -/
private structure MatchCtx {pe scrut arms} (g : ExpCtx pe (.matchEnum scrut arms)) where
  /-- active arm expression selected by `tag` -/
  arm : Exp
  /-- enum payload types -/
  payloads : TyList
  /-- linearity flag of the enum type -/
  lin : Bool
  /-- resolved Core path of the scrutinee -/
  path : Path
  /-- active enum variant tag -/
  tag : Nat
  /-- base address slot of the resolved scrutinee -/
  a : Nat
  /-- byte offset of the resolved scrutinee -/
  o : Nat
  /-- active enum payload value -/
  payload : Val
  /-- active payload type -/
  pty : Ty
  /-- constant-time check output for the active arm -/
  oArm : Out
  /-- allocator after `resolvePlace` -/
  m₁ : Alloc
  /-- first Flat state after `resolvePlace` -/
  fstP₁ : Flat.State 64
  /-- second Flat state after `resolvePlace` -/
  fstP₂ : Flat.State 64
  /-- first enum memory home -/
  eh₁ : PathHome
  /-- second enum memory home -/
  eh₂ : PathHome
  /-- first encoded payload bytes -/
  pb₁ : List UInt8
  /-- second encoded payload bytes -/
  pb₂ : List UInt8
  /-- first arm Core outcome before popping the payload -/
  outArm₁ : Core.Outcome
  /-- second arm Core outcome before popping the payload -/
  outArm₂ : Core.Outcome
  /-- induction hypothesis for `arms` -/
  ihArms : SameLeakArmsHyp pe arms
  /-- first Core scrutinee resolution -/
  resolve₁ : scrut.resolve .w64 g.st₁ = some path
  /-- second Core scrutinee resolution -/
  resolve₂ : scrut.resolve .w64 g.st₂ = some path
  /-- first Core enum value at `path` -/
  get₁ : g.st₁.get path = some (.enum tag payload)
  /-- second Core enum value at `path` -/
  get₂ : g.st₂.get path = some (.enum tag payload)
  /-- active arm lookup at `tag` -/
  armAt : armAt arms tag = some arm
  /-- active payload type lookup at `tag` -/
  payloadTy : payloads.get? tag = some pty
  /-- first Core arm evaluation -/
  evalArm₁ : arm.eval pe.run₁.core (g.st₁.tick.push payload) = some outArm₁
  /-- second Core arm evaluation -/
  evalArm₂ : arm.eval pe.run₂.core (g.st₂.tick.push payload) = some outArm₂
  /-- payload value is reference-free -/
  refFree : Borrow.NoAlias.refFree payload = true
  /-- typing of `arms` -/
  armsTyped : Check.armsTy g.chk.ctx payloads arms = .ok g.chk.ty
  /-- borrow checking of `arms` -/
  armsBorrowed :
    ∃ brRes, Borrow.borrowArms g.chk.ctx g.chk.loans g.chk.liveAfter payloads arms = .ok brRes
  /-- `ctCheck` for the active arm -/
  armChk :
    LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false arm =
      .ok oArm
  /-- `ctLowerOk` for the active arm -/
  armLowOk :
    ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false arm = true
  /-- allocator grows across `resolvePlace` -/
  growsP : Alloc.Grows g.low.before m₁
  /-- first `resolvePlace` freshness -/
  freshP₁ : OnlyFresh g.low.before { g.fst₁ with cost := g.fst₁.cost + 1 } fstP₁
  /-- second `resolvePlace` freshness -/
  freshP₂ : OnlyFresh g.low.before { g.fst₂ with cost := g.fst₂.cost + 1 } fstP₂
  /-- base address slot lies below `m₁.nextSlot` -/
  aLt : a < m₁.nextSlot
  /-- base address slot agrees in `fstP₁` and `fstP₂` -/
  aEq : fstP₁.frame.slots a = fstP₂.frame.slots a
  /-- first run's enum home placement -/
  home₁ : EnumHomeAt pe.run₁ g.low.scope path eh₁ payloads lin fstP₁ a o
  /-- second run's enum home placement -/
  home₂ : EnumHomeAt pe.run₂ g.low.scope path eh₂ payloads lin fstP₂ a o
  /-- first run's `EnumAtInfo` -/
  enum₁ :
    EnumAtInfo pe.run₁ g.low.scope { g.fst₁ with cost := g.fst₁.cost + 1 } eh₁ payloads tag payload
      pty pb₁
  /-- second run's `EnumAtInfo` -/
  enum₂ :
    EnumAtInfo pe.run₂ g.low.scope { g.fst₂ with cost := g.fst₂.cost + 1 } eh₂ payloads tag payload
      pty pb₂

/-- In `matchEnum`, a public scrutinee evaluates to the same enum value in both states. -/
private theorem matchEnum_get_eq {labels cells st₁ st₂ scrut path tag payload pl}
    (rel : LabelSound.Rel ⟨labels, cells⟩ st₁ st₂) (hpl : placeLabel cells scrut = .ok pl)
    (hpub : pl.tree.isSecret = false)
    (hev : scrut.resolve .w64 st₁ = some path ∧ st₁.get path = some (.enum tag payload)) :
    st₂.get path = some (.enum tag payload) := by
  obtain ⟨tc, hli⟩ := rel.holds₁.resolve (q := ⟨.w64, scrut, pl, path⟩) ⟨hpl, hev.1⟩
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
  have hget₁ := hev.2
  rw [hgt₁] at hget₁
  rw [hgt₂]
  cases hc₁ : st₁.cells[cells.length - 1 - path.root]? <;> simp [hc₁] at hget₁
  rename_i c₁
  cases hc₂ : st₂.cells[cells.length - 1 - path.root]? with
  | none =>
    have hlen₂ : st₂.cells.length = cells.length := rel.holds₂.length
    have hlt : path.root < cells.length := hli.rootLt
    exact absurd (List.getElem?_eq_none_iff.1 hc₂) (by omega)
  | some c₂ =>
    simp only [Option.bind_some]
    rw [←
      ValAgree.get_eq_of_not_isSecret ((rel.same _ _ hli.cell).2 hli.noRef c₁ c₂ hc₁ hc₂)
        (by rwa [hli.labelEq]),
      hget₁]

/-- Proof-only pre-load invariant and freshness premises for `matchEnum_load_tag`. -/
private structure MatchTagInv (rn : Run .w64) (scope : Lower.Scope) (before : Alloc)
    (st : Core.State) (fst fstP : Flat.State Width.w64.bits) (path : Path) (eh : PathHome)
    (payloads : TyList) (lin : Bool) (a o : Nat) : Prop where
  /-- Core and Flat invariant at the ticked pre-state -/
  inv : Inv rn scope before (Core.State.tick st) { fst with cost := fst.cost + 1 }
  /-- `resolvePlace` modifies only fresh slots above `before` -/
  fresh : OnlyFresh before { fst with cost := fst.cost + 1 } fstP
  /-- enum home placement at `a` + `o` -/
  home : EnumHomeAt rn scope path eh payloads lin fstP a o

/-- Loading an enum tag from memory reaches a frame with `dst = BitVec.ofNat 64 tag`. -/
private theorem matchEnum_load_tag {rn : Run .w64} {fst fstP : Flat.State Width.w64.bits}
    {scope before st path eh payloads lin tag payload pty pb a o dst tagW}
    (hinv : MatchTagInv rn scope before st fst fstP path eh payloads lin a o)
    (eo : EnumAtInfo rn scope { fst with cost := fst.cost + 1 } eh payloads tag payload pty pb)
    (htw : Flat.Width.bytes tagW = Width.w64.bytes) :
    Reaches rn.flat (.load dst tagW (.slot a) o) fstP
      { fstP with frame := fstP.frame.set dst (BitVec.ofNat Width.w64.bits tag) } := by
  have hpos : 0 < (Ty.enum payloads lin).size .w64 := by
    rw [← hinv.home.tyEq]
    have : Width.w64.bytes = 8 := rfl
    have := eo.sizeGe
    omega
  have r :=
    Reaches.load (ctx := rn.flat) (st := fstP) (dst := dst) (width := tagW) (base := .slot a)
      (offset := o)
      (by
        rw [Operand.eval_slot,
          effectiveAddr_of_fits (size := Width.w64.bytes) (by decide)
            (by
              have := (hinv.inv.pathValue hinv.home.homeEq).1
              have : Width.w64.bits = 64 := rfl
              have := eo.sizeGe
              rw [hinv.home.addrEq hpos]
              omega),
          hinv.home.addrEq hpos])
      (by
        rw [htw, hinv.fresh.mem]
        simpa using
          readable_within (hinv.inv.homeReadable hinv.home.homeEq) (start := 0) (len :=
            Width.w64.bytes) eo.sizeGe)
  rwa [show
      BitVec.ofNat Width.w64.bits (fstP.mem.readNat eh.addr tagW.bytes) =
        BitVec.ofNat Width.w64.bits tag
      by
      rw [readNat_eq_bytesToNat, htw, hinv.fresh.mem, eo.tagRead, Layout.bytesToNat_natBytes,
        Width.pow_bytes, Nat.mod_eq_of_lt eo.small]] at
    r

/-- Proof-only state and enum-home premises for `matchEnum_copy_ready`. -/
private structure MatchCopyReadyIn (rn : Run .w64) (scope : Lower.Scope) (before a₀ aHome : Alloc)
    (st : Core.State) (fst fstP fstA fstH : Flat.State Width.w64.bits) (payloads : TyList)
    (lin : Bool) (pty : Ty) (nvH : Home) (hdH : Dest) (path : Path) (a o tag : Nat) (payload : Val)
    (eh : PathHome) (pb : List UInt8) : Prop where
  /-- allocator grows across home allocation -/
  growsHome : Alloc.Grows a₀ aHome
  /-- `aHome.dataMax` fits in `rn.dataBytes` -/
  fitsHome : aHome.dataMax ≤ rn.dataBytes
  /-- scrutinee base slot lies below `a₀.nextSlot` -/
  aLt : a < a₀.nextSlot
  /-- invariant at `fstA` -/
  invA : Inv rn scope a₀ st.tick fstA
  /-- `fstA` modifies only fresh slots above `before` -/
  ofA : OnlyFresh before { fst with cost := fst.cost + 1 } fstA
  /-- home setup modifies only fresh slots above `a₀` -/
  ofH : OnlyFresh a₀ fstA fstH
  /-- `LetHome` evidence for the payload variable -/
  lh : LetHome rn scope a₀ aHome ⟨pty, nvH, false⟩ hdH fstH
  /-- base slot `a` is unchanged between `fstP` and `fstH` -/
  slotEq : fstH.frame.slots a = fstP.frame.slots a
  /-- enum home placement at `a` + `o` -/
  home : EnumHomeAt rn scope path eh payloads lin fstP a o
  /-- `EnumAtInfo` for the active variant -/
  eo : EnumAtInfo rn scope { fst with cost := fst.cost + 1 } eh payloads tag payload pty pb

/-- `CopyReady` witness for copying an active enum payload into a fresh local home. -/
private theorem matchEnum_copy_ready
    {rn scope before a₀ aHome fst fstP fstA fstH payloads lin pty nvH hdH path a o tag payload eh
      pb}
    {st : Core.State}
    (hin :
      MatchCopyReadyIn rn scope before a₀ aHome st fst fstP fstA fstH payloads lin pty nvH hdH path
        a o tag payload eh pb) :
    CopyReady (homeIn rn scope) aHome aHome fstH pty payload
      (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) hdH := by
  let readyH : StoreReady rn scope aHome st.tick fstH pty hdH :=
    ⟨(hin.ofH.inv hin.invA).realloc (hin.invA.allocated.grow hin.growsHome), hin.lh.dest,
      hin.fitsHome⟩
  have hpos : 0 < (Ty.enum payloads lin).size .w64 := by
    rw [← hin.home.tyEq]
    have :=
      Layout.roundUp_ge Width.w64.bytes (Layout.maxAlign (payloads.shapes .w64))
        (Layout.maxAlign_pos _)
    have := hin.eo.payIn
    simp only [Layout.payloadOffset] at this
    have : Width.w64.bytes = 8 := rfl
    omega
  have srcAt :
    (fstH.frame.slots a).toNat + (o + Layout.payloadOffset .w64 (payloads.shapes .w64)) =
      eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64) := by
    rw [hin.slotEq, ← hin.home.addrEq hpos]
    omega
  have hmem : fstH.mem = fst.mem := hin.ofH.mem.trans hin.ofA.mem
  refine
    ⟨Nat.le_refl _,
      ⟨pb, hin.eo.penc, fun _ => by
        rw [srcAt]
        have := (hin.invA.pathValue hin.home.homeEq).1
        have := hin.eo.payIn
        omega, by simpa [srcAt, hmem] using hin.eo.payRd, by
        simpa [srcAt, hmem] using hin.eo.payRead⟩,
      fun n hn => by
      simp only [srcSlots, List.mem_singleton] at hn
      rw [hn]
      exact Nat.lt_of_lt_of_le hin.aLt hin.growsHome.slots, hin.lh.dest.reads, hin.lh.dest.fits,
      fun _ _ h' pos => DestOk.room (by rwa [h'] at readyH) pos,
      ⟨nofun, nofun, fun _ _ _ ha hhd heq => by
        cases ha
        have hlt :=
          hin.lh.slotsAbove a
            (by
              rw [heq]
              simp [destSlots, hhd])
        have := hin.aLt
        omega⟩,
      fun _a _o _b _p hs hd' => by
      cases hs
      rw [srcAt]
      have hdest := hin.lh.dest
      rw [hd'] at hdest
      have hpay := hin.eo.payIn
      rw [Ty.encodeIn_length .w64 (homeIn rn scope) _ _ _ hin.eo.penc] at hpay
      exact
        (hdest.freshApart hin.home.homeEq (y :=
              eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64))
              ⟨Nat.le_add_right _ _, by
                rw [Nat.add_assoc]
                exact Nat.add_le_add_left hpay eh.addr⟩).imp_right
          .inl⟩

/-- Proof-only lowering and allocator premises for `matchEnum_copy_payload`. -/
private structure MatchCopyLow (rn : Run .w64) (low : Lowered) (a₀ aHome aBind aBody : Alloc)
    (payloads : TyList) (pty : Ty) (nvH : Home) (hdH : Dest) (bindCode bodyCode : Flat.Stmt)
    (arm : Exp) (a o : Nat) : Prop where
  /-- allocator grows from `low.before` to `a₀` -/
  grows₀ : Alloc.Grows low.before a₀
  /-- allocator grows across home allocation -/
  growsHome : Alloc.Grows a₀ aHome
  /-- `aBody.dataMax` fits in `rn.dataBytes` -/
  fits : aBody.dataMax ≤ rn.dataBytes
  /-- `aBody.work` fits in `rn.work` -/
  workFits : aBody.work ≤ rn.work
  /-- scrutinee base slot lies below `a₀.nextSlot` -/
  aLt : a < a₀.nextSlot
  /-- copying payload into `hdH` produces `(bindCode, aBind)` -/
  bindLow :
    copy .w64 pty (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) hdH aHome =
      .ok (bindCode, aBind)
  /-- lowering `arm` in the pushed scope produces `(bodyCode, aBody)` -/
  bodyLow : lowerExp (low.scope.push ⟨pty, nvH, false⟩) arm low.dest aBind = .ok (bodyCode, aBody)

/-- Proof-only pre-copy invariant and borrow-soundness premises for `matchEnum_copy_payload`. -/
private structure MatchCopyState (rn : Run .w64) (low : Lowered) (a₀ aHome : Alloc)
    (st : Core.State) (fst fstP fstA fstH : Flat.State Width.w64.bits) (payloads : TyList)
    (lin : Bool) (pty : Ty) (nvH : Home) (hdH : Dest) (arm : Exp) (path : Path) (a o tag : Nat)
    (payload : Val) (eh : PathHome) (pb : List UInt8) : Prop where
  /-- invariant before the `matchEnum` -/
  inv : Inv rn low.scope low.before st fst
  /-- invariant at `fstA` -/
  invA : Inv rn low.scope a₀ st.tick fstA
  /-- `fstA` modifies only fresh slots above `low.before` -/
  ofA : OnlyFresh low.before { fst with cost := fst.cost + 1 } fstA
  /-- home setup modifies only fresh slots above `a₀` -/
  ofH : OnlyFresh a₀ fstA fstH
  /-- `LetHome` evidence for the payload variable -/
  lh : LetHome rn low.scope a₀ aHome ⟨pty, nvH, false⟩ hdH fstH
  /-- base slot `a` is unchanged between `fstP` and `fstH` -/
  slotEq : fstH.frame.slots a = fstP.frame.slots a
  /-- enum home placement at `a` + `o` -/
  home : EnumHomeAt rn low.scope path eh payloads lin fstP a o
  /-- borrow soundness holds for `arm` with pushed payload -/
  sound : Borrow.NoAlias.Visit.sound .w64 ⟨arm, st.tick.push payload⟩ = true
  /-- `EnumAtInfo` for the active variant -/
  eo : EnumAtInfo rn low.scope { fst with cost := fst.cost + 1 } eh payloads tag payload pty pb

/-- Copying the active enum payload into a fresh local home pushes it onto `Inv`. -/
private theorem matchEnum_copy_payload
    {rn low fst fstP fstA fstH a₀ aHome aBind aBody payloads lin pty nvH hdH bindCode bodyCode arm
      path a o tag payload eh pb}
    {st : Core.State}
    (halloc :
      MatchCopyLow rn low a₀ aHome aBind aBody payloads pty nvH hdH bindCode bodyCode arm a o)
    (hin :
      MatchCopyState rn low a₀ aHome st fst fstP fstA fstH payloads lin pty nvH hdH arm path a o tag
        payload eh pb) :
    ∃ fstB : Flat.State Width.w64.bits,
      Reaches rn.flat bindCode fstH fstB ∧
        (Inv rn (low.scope.push ⟨pty, nvH, false⟩) aBind (st.tick.push payload) fstB ∧
          Keeps rn low.scope low.before none .none fst fstB) := by
  have gBind := grows_copy' halloc.bindLow
  have gBody := grows_lowerExp' halloc.bodyLow
  have hcr :=
    matchEnum_copy_ready
      ⟨halloc.growsHome, Nat.le_trans (gBind.trans gBody).size halloc.fits, halloc.aLt, hin.invA,
        hin.ofA, hin.ofH, hin.lh, hin.slotEq, hin.home, hin.eo⟩
  let readyH : StoreReady rn low.scope aHome st.tick fstH pty hdH :=
    ⟨(hin.ofH.inv hin.invA).realloc (hin.invA.allocated.grow halloc.growsHome), hin.lh.dest,
      Nat.le_trans (gBind.trans gBody).size halloc.fits⟩
  obtain ⟨fstB, ch, hcs⟩ := copy_stored (ctx := rn.flat) hcr halloc.bindLow
  have unitImp : pty = .unit → payload = .unit := fun h' => by
    have hp := hin.eo.penc
    rw [h'] at hp
    cases hpay : payload <;> simp only [hpay, Ty.encodeIn, Option.some.injEq, reduceCtorEq] at hp
    rfl
  obtain ⟨kB, invB, holdsB⟩ := stored_fresh readyH hcs.2.2
  have hcost : ch ≤ rn.work := by
    have := hcs.1
    have := gBody.work
    have := halloc.workFits
    omega
  have hcb : fstB.cost + ch ≤ (rn.work + 1) * st.tick.steps := by
    simpa [hcs.2.2.cost, hin.ofH.cost, hin.ofA.cost, Core.State.tick] using
      charge_le hin.inv.cost hcost
  exact
    ⟨{ fstB with cost := fstB.cost + ch }, hcs.2.1,
      ((invB.realloc hin.inv.allocated).withCost (cost := fstB.cost + ch) hcb).push
        ((hin.lh.fresh aBind gBind (Nat.le_trans gBody.size halloc.fits)).mono halloc.grows₀)
        (hin.lh.holds _ _ _ (kB.reads hin.lh.dest) unitImp holdsB)
        ((Bool.and_eq_true _ _).mp hin.sound).1,
      (Keeps.tick.then (hin.ofA.trans (hin.ofH.mono halloc.grows₀.slots)).keeps).then
        (Keeps.fromFresh ⟨kB.slots, kB.bytes⟩ (halloc.grows₀.trans halloc.growsHome)
          (fun n hn => Nat.le_trans halloc.grows₀.slots (hin.lh.slotsAbove n hn))
          fun _ cell ht hc s hs pos => by
          cases ht
          have := hin.lh.bytesAbove cell (by simpa [destCell] using hc) s hs pos
          have := halloc.grows₀.top
          omega)⟩

/-- Proof-only body-fit and lowering premises for `matchEnum_arm_body`. -/
private structure MatchArmFit {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    (mc : MatchCtx g) (vhome : Home) (aBind aBody : Alloc) (bodyCode : Flat.Stmt) : Prop where
  /-- `aBody.dataMax` fits in the first run's frame -/
  fits₁ : aBody.dataMax ≤ pe.run₁.dataBytes
  /-- `aBody.dataMax` fits in the second run's frame -/
  fits₂ : aBody.dataMax ≤ pe.run₂.dataBytes
  /-- `aBody.work` fits in the first run's work budget -/
  work₁ : aBody.work ≤ pe.run₁.work
  /-- `aBody.work` fits in the second run's work budget -/
  work₂ : aBody.work ≤ pe.run₂.work
  /-- lowering `mc.arm` in the pushed scope yields `(bodyCode, aBody)` -/
  bodyLow :
    lowerExp (g.low.scope.push ⟨mc.pty, vhome, false⟩) mc.arm g.low.dest aBind =
      .ok (bodyCode, aBody)

/-- Proof-only post-payload-copy `FreshHome`, `Inv`, and `Keeps` premises for
`matchEnum_arm_body`. -/
private structure MatchArmPush {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    (mc : MatchCtx g) (vhome : Home) (aBind : Alloc) (fstB₁ fstB₂ : Flat.State 64) : Prop where
  /-- first run's fresh home for the payload variable -/
  fresh₁ : FreshHome pe.run₁ g.low.before aBind ⟨mc.pty, vhome, false⟩
  /-- second run's fresh home for the payload variable -/
  fresh₂ : FreshHome pe.run₂ g.low.before aBind ⟨mc.pty, vhome, false⟩
  /-- first run's invariant after payload copy -/
  inv₁ :
    Inv pe.run₁ (g.low.scope.push ⟨mc.pty, vhome, false⟩) aBind (g.st₁.tick.push mc.payload) fstB₁
  /-- second run's invariant after payload copy -/
  inv₂ :
    Inv pe.run₂ (g.low.scope.push ⟨mc.pty, vhome, false⟩) aBind (g.st₂.tick.push mc.payload) fstB₂
  /-- first run preserves outer untouched state -/
  keeps₁ : Keeps pe.run₁ g.low.scope g.low.before none .none g.fst₁ fstB₁
  /-- second run preserves outer untouched state -/
  keeps₂ : Keeps pe.run₂ g.low.scope g.low.before none .none g.fst₂ fstB₂

/-- Body-execution stage of `matchEnum_arm_sameLeak` after payload copy into a fresh home. -/
private theorem matchEnum_arm_body {pe scrut arms vhome aBind aBody bodyCode fstB₁ fstB₂}
    {g : ExpCtx pe (.matchEnum scrut arms)} (hg : g.Ok) (mc : MatchCtx g)
    (hfit : MatchArmFit mc vhome aBind aBody bodyCode)
    (hpush : MatchArmPush mc vhome aBind fstB₁ fstB₂) :
    RefAgree g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ bodyCode fstB₁ fstB₂ := by
  have ar := armAt_some mc.armAt
  have hvArm :
    ∀ {run : Run .w64} {st : Core.State},
      run.core.width = .w64 →
        scrut.resolve .w64 st = some mc.path →
        st.get mc.path = some (.enum mc.tag mc.payload) →
        ∀ v ∈ Borrow.NoAlias.visits run.core mc.arm (st.tick.push mc.payload),
          v ∈ Borrow.NoAlias.visits run.core (.matchEnum scrut arms) st :=
    fun hw hr hgt _ mv => by
    rw [Borrow.NoAlias.visits.eq_def]
    exact List.mem_cons_of_mem _ (by simp [hw, hr, hgt, ar.visit, mv])
  obtain ⟨tyArm, typedArm, same⟩ := armsTy_at mc.armsTyped mc.armAt mc.payloadTy
  obtain ⟨_, br⟩ := mc.armsBorrowed
  obtain ⟨_, borrowArm⟩ :=
    borrowArms_at_ok
      ⟨g.chk.ctx, g.chk.loans, g.chk.liveAfter, mc.payloads, arms, mc.tag, mc.arm, mc.pty⟩ br
      mc.armAt mc.payloadTy
  exact
    runPushedBody (cell := ⟨.leaf false, false⟩) (nv := ⟨mc.pty, vhome, false⟩) (binder := .payload)
      (loans := g.chk.loans) hg (sameLeakArmsHyp_at mc.ihArms mc.armAt)
      ⟨hpush.fresh₁, hpush.fresh₂, hpush.keeps₁, hpush.keeps₂, hpush.inv₁, hpush.inv₂,
        LabelSound.Rel.push_free (p := ⟨.leaf false, mc.payload, mc.payload⟩) hg.ct.rel.tick
          ⟨mc.refFree, mc.refFree, ValAgree.refl (.leaf false) _⟩,
        refAgree_push_nonref hg.ct.tick.refAgree, hfit.fits₁, hfit.fits₂, hfit.work₁, hfit.work₂,
        rfl⟩
      ⟨hfit.bodyLow, typedArm, same, ⟨_, borrowArm⟩,
        ⟨fun _ m => by simpa [callSites] using ar.calls _ m, fun _ m => by
          simpa [externSites] using ar.externs _ m, fun _ m => by
          simpa [syscallSites] using ar.syscalls _ m⟩,
        mc.evalArm₁, mc.evalArm₂, hvArm hg.width₁ mc.resolve₁ mc.get₁,
        hvArm hg.width₂ mc.resolve₂ mc.get₂, mc.armChk, mc.armLowOk⟩

/-- `SafeFlat` witness for copying the enum payload into the arm's fresh home. -/
private theorem matchEnum_bind_safe
    {pe scrut arms m₀ aHome aBind vhome hc hdH bindCode fstA₁ fstA₂ fstH₁ fstH₂}
    {g : ExpCtx pe (.matchEnum scrut arms)} (mc : MatchCtx g)
    (hp :
      HomePrep pe.toPairRuns g.low.scope m₀ aHome ⟨mc.pty, vhome, false⟩ hc hdH fstA₁ fstA₂ fstH₁
        fstH₂)
    (hge : Alloc.Grows m₀ aHome ∧ mc.a < m₀.nextSlot)
    (bindOk64 :
      copy .w64 mc.pty (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) hdH
          aHome =
        .ok (bindCode, aBind)) :
    SafeFlat ((SlotSet.ofSlot mc.a).or (.ofDest hdH)) bindCode
      (((SlotSet.ofSlot mc.a).or (.ofDest hdH)).clear (destWrites hdH)) :=
  safe_copy (pub := (SlotSet.ofSlot mc.a).or (.ofDest hdH))
    ⟨fun k hk =>
      hk.elim
        (fun h' => by
          subst h'
          exact Nat.lt_of_lt_of_le hge.2 hge.1.slots)
        (hp.hdA.bounded k),
      fun _ _ hs => by
      cases hs
      simp, fun _ _ hdp => by simp [hdp], fun _ _ g' hs hdp => by
      obtain ⟨h1, _⟩ := Src.mem.inj hs
      rw [← h1]
      have hgt := hp.lh₁.slotsAbove g' (by simp [hdp, destSlots])
      omega⟩
    bindOk64

/-- Proof-only lowering and allocator premises for `matchEnum_arm_bind`. -/
private structure MatchArmBindIn {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    (mc : MatchCtx g) (m₀ aHome aBind aBody : Alloc) (vhome : Home) (hdH : Dest)
    (bindCode bodyCode : Flat.Stmt) : Prop where
  /-- allocator grows from the tag-load state to `m₀` -/
  growsArm : Alloc.Grows { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 } m₀
  /-- allocator grows across home allocation -/
  growsHome : Alloc.Grows m₀ aHome
  /-- `aBody.dataMax` fits in the first run's frame -/
  fits₁ : aBody.dataMax ≤ pe.run₁.dataBytes
  /-- `aBody.dataMax` fits in the second run's frame -/
  fits₂ : aBody.dataMax ≤ pe.run₂.dataBytes
  /-- `aBody.work` fits in the first run's work budget -/
  work₁ : aBody.work ≤ pe.run₁.work
  /-- `aBody.work` fits in the second run's work budget -/
  work₂ : aBody.work ≤ pe.run₂.work
  /-- payload copy lowering succeeds -/
  bindLow :
    copy .w64 mc.pty (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) hdH
        aHome =
      .ok (bindCode, aBind)
  /-- arm body lowering succeeds -/
  bodyLow :
    lowerExp (g.low.scope.push ⟨mc.pty, vhome, false⟩) mc.arm g.low.dest aBind =
      .ok (bodyCode, aBody)

/-- Proof-only freshness and `HomePrep` premises for `matchEnum_arm_bind`. -/
private structure MatchArmPrepIn {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    (mc : MatchCtx g) (m₀ aHome : Alloc) (vhome : Home) (hc : Flat.Stmt) (hdH : Dest)
    (fstA₁ fstA₂ fstH₁ fstH₂ : Flat.State 64) : Prop where
  /-- first arm entry state is fresh above `g.low.before` -/
  freshA₁ : OnlyFresh g.low.before { g.fst₁ with cost := g.fst₁.cost + 1 } fstA₁
  /-- second arm entry state is fresh above `g.low.before` -/
  freshA₂ : OnlyFresh g.low.before { g.fst₂ with cost := g.fst₂.cost + 1 } fstA₂
  /-- first arm entry state is fresh above the tag-load state -/
  freshT₁ :
    OnlyFresh { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 }
      { mc.fstP₁ with frame := mc.fstP₁.frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.tag) } fstA₁
  /-- second arm entry state is fresh above the tag-load state -/
  freshT₂ :
    OnlyFresh { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 }
      { mc.fstP₂ with frame := mc.fstP₂.frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.tag) } fstA₂
  /-- home setup evidence -/
  hp :
    HomePrep pe.toPairRuns g.low.scope m₀ aHome ⟨mc.pty, vhome, false⟩ hc hdH fstA₁ fstA₂ fstH₁
      fstH₂

/-- Payload-bind and body execution stage of `matchEnum_arm_sameLeak` after home setup. -/
private theorem matchEnum_arm_bind
    {pe scrut arms m₀ aHome aBind aBody vhome hc hdH bindCode bodyCode fstA₁ fstA₂ fstH₁ fstH₂}
    {g : ExpCtx pe (.matchEnum scrut arms)} (hg : g.Ok) (mc : MatchCtx g)
    (hbind : MatchArmBindIn mc m₀ aHome aBind aBody vhome hdH bindCode bodyCode)
    (hprep : MatchArmPrepIn mc m₀ aHome vhome hc hdH fstA₁ fstA₂ fstH₁ fstH₂) :
    RefAgree g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ (seqs [bindCode, bodyCode]) fstH₁ fstH₂ := by
  have gM₀ := (mc.growsP.trans (Alloc.Grows.bump _ 1)).trans hbind.growsArm
  have ctA := hg.ct.tick.ofFresh gM₀ hprep.freshA₁ hprep.freshA₂
  have hp := hprep.hp
  have ha_m0 : mc.a < m₀.nextSlot :=
    Nat.lt_of_lt_of_le mc.aLt (Nat.le_trans (Nat.le_succ _) hbind.growsArm.slots)
  have aEq :
    ∀ {fstP fstA fstH : Flat.State 64},
      OnlyFresh { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 }
          { fstP with frame := fstP.frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.tag) } fstA →
        OnlyFresh m₀ fstA fstH → fstH.frame.slots mc.a = fstP.frame.slots mc.a :=
    fun h1 h2 => by
    simpa [CtState.tick, CtState.withFresh,
      h1.slots mc.a (Nat.lt_of_lt_of_le mc.aLt (Nat.le_succ _)), Flat.Frame.set,
      Nat.ne_of_lt mc.aLt] using h2.slots mc.a ha_m0
  have hvSelf :
    ∀ {run : Run .w64} {st : Core.State},
      run.core.width = .w64 →
        scrut.resolve .w64 st = some mc.path →
        st.get mc.path = some (.enum mc.tag mc.payload) →
        ⟨mc.arm, st.tick.push mc.payload⟩ ∈
          Borrow.NoAlias.visits run.core (.matchEnum scrut arms) st :=
    fun hw hr hgt => by
    rw [Borrow.NoAlias.visits.eq_def]
    exact List.mem_cons_of_mem _ (by simp [hw, hr, hgt, (armAt_some mc.armAt).visit, visits_self])
  rcases
    matchEnum_copy_payload
      ⟨gM₀, hbind.growsHome, hbind.fits₁, hbind.work₁, ha_m0, hbind.bindLow, hbind.bodyLow⟩
      ⟨hg.r₁.before.inv, ctA.inv₁, hprep.freshA₁, hp.of₁, hp.lh₁, aEq hprep.freshT₁ hp.of₁,
        mc.home₁, (hg.r₁.before.sound _ (hvSelf hg.width₁ mc.resolve₁ mc.get₁)).1, mc.enum₁⟩ with
    ⟨fstB₁, rB₁, invB₁, keepsB₁⟩
  rcases
    matchEnum_copy_payload
      ⟨gM₀, hbind.growsHome, hbind.fits₂, hbind.work₂, ha_m0, hbind.bindLow, hbind.bodyLow⟩
      ⟨hg.r₂.before.inv, ctA.inv₂, hprep.freshA₂, hp.of₂, hp.lh₂, aEq hprep.freshT₂ hp.of₂,
        mc.home₂, (hg.r₂.before.sound _ (hvSelf hg.width₂ mc.resolve₂ mc.get₂)).1, mc.enum₂⟩ with
    ⟨fstB₂, rB₂, invB₂, keepsB₂⟩
  have hdaH := hp.of₁.dataAddr.trans (ctA.dataAddrEq.trans hp.of₂.dataAddr.symm)
  have slBind :=
    ((matchEnum_bind_safe mc hp ⟨hbind.growsHome, ha_m0⟩ hbind.bindLow).reaches
        ((FrameAgree.ofSlot hdaH
              ((aEq hprep.freshT₁ hp.of₁).trans (mc.aEq.trans (aEq hprep.freshT₂ hp.of₂).symm))).or
          (hp.hdA.frameAgree hdaH))
        ⟨hg.ct.reach₁ rB₁, hg.ct.reach₂ rB₂⟩).1
  have gcp := grows_copy' hbind.bindLow
  have gbd := (grows_lowerExp' hbind.bodyLow).size
  obtain ⟨hrefEnd, slBody⟩ :=
    matchEnum_arm_body hg mc ⟨hbind.fits₁, hbind.fits₂, hbind.work₁, hbind.work₂, hbind.bodyLow⟩
      ⟨(hp.lh₁.fresh aBind gcp (Nat.le_trans gbd hbind.fits₁)).mono gM₀,
        (hp.lh₂.fresh aBind gcp (Nat.le_trans gbd hbind.fits₂)).mono gM₀, invB₁, invB₂, keepsB₁,
        keepsB₂⟩
  exact ⟨hrefEnd, SameLeak.seq_normal ⟨hg.ct.reach₁ rB₁, hg.ct.reach₂ rB₂, slBind⟩ slBody⟩

/-- Proof-only allocator and tag-chain freshness premises for `matchEnum_arm_sameLeak`. -/
private structure MatchArmStepIn {pe scrut arms} {g : ExpCtx pe (.matchEnum scrut arms)}
    (mc : MatchCtx g) (m₀ m₀' : Alloc) (fstA₁ fstA₂ : Flat.State 64) : Prop where
  /-- allocator grows from the tag-load state to `m₀` -/
  growsArm : Alloc.Grows { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 } m₀
  /-- allocator grows from `m₀'` to `g.low.after` -/
  growsEnd : Alloc.Grows m₀' g.low.after
  /-- first arm entry state is fresh above the tag-load state -/
  freshT₁ :
    OnlyFresh { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 }
      { mc.fstP₁ with frame := mc.fstP₁.frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.tag) } fstA₁
  /-- second arm entry state is fresh above the tag-load state -/
  freshT₂ :
    OnlyFresh { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 }
      { mc.fstP₂ with frame := mc.fstP₂.frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.tag) } fstA₂

/-- A single selected `matchEnum` arm after tag dispatch preserves `RefAgree` and `SameLeak`. -/
private theorem matchEnum_arm_sameLeak {pe scrut arms m₀ m₀' armCode fstA₁ fstA₂}
    {g : ExpCtx pe (.matchEnum scrut arms)} (hg : g.Ok) (mc : MatchCtx g)
    (hlowA :
      lowerArms g.low.scope mc.payloads (.cons mc.arm .nil) mc.tag (.slot mc.m₁.nextSlot)
          (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) g.low.dest m₀ =
        .ok (armCode, m₀'))
    (hstep : MatchArmStepIn mc m₀ m₀' fstA₁ fstA₂) :
    RefAgree g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ armCode fstA₁ fstA₂ := by
  obtain ⟨_, _, hpty⟩ := mBind_ok (by simpa only [lowerArms_cons, mc.payloadTy] using hlowA)
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hpty.1
  obtain ⟨_, _, hwithin⟩ := mBind_ok hpty.2
  obtain ⟨hcodeA, htopA⟩ := M.pure_ok.1 hwithin.2
  obtain ⟨_, inner, hwithin_top⟩ := withinScope_ok hwithin.1
  obtain ⟨vhome, aFor, homeOk⟩ := mBind_ok inner
  obtain ⟨rh, aHome, destOk⟩ := mBind_ok homeOk.2
  rcases rh with ⟨hc, hdH⟩
  obtain ⟨bindCode, aBind, bindOk⟩ := mBind_ok destOk.2
  obtain ⟨bodyCode, aBody, bodyOk⟩ := mBind_ok bindOk.2
  obtain ⟨codeEq, haBody⟩ := M.pure_ok.1 bodyOk.2
  have gM := mc.growsP.trans (Alloc.Grows.bump _ 1)
  have gM₀ := gM.trans hstep.growsArm
  have gHome := (grows_homeFor' homeOk.1).trans (grows_homeDest' destOk.1)
  have bindOk64 :
    copy .w64 mc.pty (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) hdH
        aHome =
      .ok (bindCode, aBind) := by
    have hb := bindOk.1
    dsimp only at hb
    rwa [hg.ct.inv₁.scopeWidth] at hb
  have freshA₁ :=
    (mc.freshP₁.trans (OnlyFresh.set mc.growsP.slots (BitVec.ofNat 64 mc.tag))).trans
      (hstep.freshT₁.mono gM.slots)
  have freshA₂ :=
    (mc.freshP₂.trans (OnlyFresh.set mc.growsP.slots (BitVec.ofNat 64 mc.tag))).trans
      (hstep.freshT₂.mono gM.slots)
  have ctA := hg.ct.tick.ofFresh gM₀ freshA₁ freshA₂
  have fits₁ : aBody.dataMax ≤ pe.run₁.dataBytes := by
    simpa [haBody, ← htopA, hwithin_top] using Nat.le_trans hstep.growsEnd.size hg.r₁.before.fits
  have fits₂ : aBody.dataMax ≤ pe.run₂.dataBytes := by
    simpa [haBody, ← htopA, hwithin_top] using Nat.le_trans hstep.growsEnd.size hg.r₂.before.fits
  have work₁ : aBody.work ≤ pe.run₁.work := by
    simpa [haBody, ← htopA, hwithin_top] using
      Nat.le_trans hstep.growsEnd.work hg.r₁.before.workFits
  have work₂ : aBody.work ≤ pe.run₂.work := by
    simpa [haBody, ← htopA, hwithin_top] using
      Nat.le_trans hstep.growsEnd.work hg.r₂.before.workFits
  have gBB := (grows_copy' bindOk64).trans (grows_lowerExp' bodyOk.1)
  obtain ⟨fstH₁, fstH₂, hp⟩ :=
    homeShape_sameLeak (nv := ⟨mc.pty, vhome, false⟩) ctA
      (homeShape ⟨g.low.scope.width, mc.pty, m₀, aFor, aHome, vhome, hc, hdH⟩ homeOk.1 destOk.1)
      ⟨Nat.le_trans gBB.size fits₁, Nat.le_trans gBB.size fits₂⟩
  obtain ⟨hrefEnd, slRest⟩ :=
    matchEnum_arm_bind hg mc ⟨hstep.growsArm, gHome, fits₁, fits₂, work₁, work₂, bindOk64, bodyOk.1⟩
      ⟨freshA₁, freshA₂, hstep.freshT₁, hstep.freshT₂, hp⟩
  rw [← hcodeA, ← codeEq]
  exact ⟨hrefEnd, SameLeak.seq_normal hp.step slRest⟩

/-- Loading the tag word and walking the lowered arm chain for `matchEnum_sameLeak`. -/
private theorem matchEnum_dispatch_arms {pe scrut arms tagW chain}
    {g : ExpCtx pe (.matchEnum scrut arms)} (hg : g.Ok) (mc : MatchCtx g)
    (htagW : Flat.Width.bytes tagW = Width.w64.bytes)
    (hchain :
      lowerArms g.low.scope mc.payloads arms 0 (.slot mc.m₁.nextSlot)
          (.mem mc.a (mc.o + Layout.payloadOffset .w64 (mc.payloads.shapes .w64))) g.low.dest
          { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 } =
        .ok (chain, g.low.after)) :
    RefAgree g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ (seqs [.load mc.m₁.nextSlot tagW (.slot mc.a) mc.o, chain])
        mc.fstP₁ mc.fstP₂ := by
  have r₁L :=
    hg.ct.reach₁
      (matchEnum_load_tag (dst := mc.m₁.nextSlot) ⟨hg.ct.inv₁.tick, mc.freshP₁, mc.home₁⟩ mc.enum₁
        htagW)
  have r₂L :=
    hg.ct.reach₂
      (matchEnum_load_tag (dst := mc.m₁.nextSlot) ⟨hg.ct.inv₂.tick, mc.freshP₂, mc.home₂⟩ mc.enum₂
        htagW)
  have slL :=
    ((SafeFlatBr.load (pub := .ofSlot mc.a) (brs := noBr) (by simp)).reaches
        (FrameAgree.ofSlot
          (mc.freshP₁.dataAddr.trans (hg.ct.dataAddrEq.trans mc.freshP₂.dataAddr.symm)) mc.aEq)
        ⟨r₁L, r₂L⟩).1
  let fstL₁ : Flat.State 64 :=
    { mc.fstP₁ with frame := mc.fstP₁.frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.tag) }
  let fstL₂ : Flat.State 64 :=
    { mc.fstP₂ with frame := mc.fstP₂.frame.set mc.m₁.nextSlot (BitVec.ofNat 64 mc.tag) }
  have mkCR :
    ∀ fstL : Flat.State 64,
      fstL.frame.slots mc.m₁.nextSlot = BitVec.ofNat 64 mc.tag →
        ChainReady { mc.m₁ with nextSlot := mc.m₁.nextSlot + 1 } fstL (.slot mc.m₁.nextSlot) []
          mc.tag :=
    fun _ hs =>
    ⟨by decide, by simp [hs], fun _ hj => by
      cases hj
      exact Nat.lt_succ_self _, mc.enum₁.small, by simp⟩
  obtain ⟨href, slChain⟩ :=
    arms_sameLeak (P := RefAgree g.cells mc.outArm₁.state.pop mc.outArm₂.state.pop) arms
      ⟨hchain, mkCR fstL₁ (by simp [fstL₁, Flat.Frame.set]),
        mkCR fstL₂ (by simp [fstL₂, Flat.Frame.set]), Nat.zero_le _, by simp [mc.armAt]⟩
      fun arm₀ m₀ m₀' armCode fstA₁ fstA₂ hat₀ lowA g₀ g₁' freshT₁ freshT₂ => by
      simp only [Nat.sub_zero, mc.armAt, Option.some.injEq] at hat₀
      subst hat₀
      exact matchEnum_arm_sameLeak hg mc lowA ⟨g₀, g₁', freshT₁, freshT₂⟩
  exact ⟨href, SameLeak.seq_normal ⟨r₁L, r₂L, slL⟩ slChain⟩

/-- Proof-only Core evaluation facts for `matchEnum_enum_branch`. -/
private structure MatchEnumCore {pe scrut arms} (g : ExpCtx pe (.matchEnum scrut arms))
    (path : Path) (tag : Nat) (payload : Val) (arm : Exp) (outArm₁ outArm₂ : Core.Outcome) :
    Prop where
  /-- first scrutinee resolution -/
  resolve₁ : scrut.resolve .w64 g.st₁ = some path
  /-- second scrutinee resolution -/
  resolve₂ : scrut.resolve .w64 g.st₂ = some path
  /-- first enum value at `path` -/
  get₁ : g.st₁.get path = some (.enum tag payload)
  /-- second enum value at `path` -/
  get₂ : g.st₂.get path = some (.enum tag payload)
  /-- selected arm at `tag` -/
  armAt : armAt arms tag = some arm
  /-- first Core arm evaluation -/
  eval₁ : arm.eval pe.run₁.core (g.st₁.tick.push payload) = some outArm₁
  /-- second Core arm evaluation -/
  eval₂ : arm.eval pe.run₂.core (g.st₂.tick.push payload) = some outArm₂

/-- Proof-only typing, borrow, constant-time, and place-lowering premises for
`matchEnum_enum_branch`. -/
private structure MatchEnumChecks {pe scrut arms} (g : ExpCtx pe (.matchEnum scrut arms))
    (rcode : Flat.Stmt) (a o : Nat) (payloads : TyList) (lin : Bool) (m₁ : Alloc) (path : Path)
    (pl : PlaceLabel) (oa : LabelCheck.Out) (fstP₁ fstP₂ : Flat.State 64) : Prop where
  /-- resolved place step output -/
  pok :
    PlaceOk g.ctState.tick
      ⟨g.chk.ctx, scrut, ⟨rcode, .mem a o, .enum payloads lin⟩, m₁, .enum payloads lin, path⟩ fstP₁
      fstP₂
  /-- scrutinee place label -/
  placeLabel : placeLabel g.cells scrut = .ok pl
  /-- typing of `arms` -/
  armsTyped : Check.armsTy g.chk.ctx payloads arms = .ok g.chk.ty
  /-- borrow checking of `arms` -/
  armsBorrowed :
    ∃ brRes, Borrow.borrowArms g.chk.ctx g.chk.loans g.chk.liveAfter payloads arms = .ok brRes
  /-- `ctCheckArms` on `arms` -/
  ctArms :
    LabelCheck.ctCheckArms ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false
        arms =
      .ok oa
  /-- `ctLowerOkArms` on `arms` -/
  lowArms :
    ctLowerOkArms ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false arms = true
  /-- allocator grows across place resolution -/
  growsP : Alloc.Grows g.low.before m₁
  /-- lowering the enum tag load and arm chain succeeds -/
  tailLow :
    (do
          let t ← freshSlot
          let tw ← accessOf g.low.scope.width.bytes
          let chain ←
            lowerArms g.low.scope payloads arms 0 (.slot t)
                (.mem a
                  (o + Layout.payloadOffset g.low.scope.width (payloads.shapes g.low.scope.width)))
                g.low.dest
          pure (seqs [.tick 1, rcode, .load t tw (.slot a) o, chain]))
        m₁ =
      .ok (g.low.code, g.low.after)

/-- Building `MatchCtx` and dispatching arms for `matchEnum_sameLeak`. -/
private theorem matchEnum_enum_branch
    {pe scrut arms rcode a o payloads lin m₁ path tag payload arm outArm₁ outArm₂ pl oa fstP₁ fstP₂}
    {g : ExpCtx pe (.matchEnum scrut arms)} (hg : g.Ok) (ihArms : SameLeakArmsHyp pe arms)
    (hcore : MatchEnumCore g path tag payload arm outArm₁ outArm₂)
    (hchk : MatchEnumChecks g rcode a o payloads lin m₁ path pl oa fstP₁ fstP₂) :
    RefAgree g.cells outArm₁.state.pop outArm₂.state.pop ∧
      SameLeak pe.lctx₁ pe.lctx₂ g.low.code g.fst₁ g.fst₂ := by
  have hsw := hg.ct.inv₁.scopeWidth
  obtain ⟨tagW, _, tagOk⟩ := mBind_ok (freshSlot_bind_ok hchk.tailLow)
  obtain ⟨chain, aC, chainOk⟩ := mBind_ok tagOk.2
  obtain ⟨hcode, haC⟩ := M.pure_ok.1 chainOk.2
  obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk.1
  rw [hsw] at chainOk tagBytes
  have hchain :
    lowerArms g.low.scope payloads arms 0 (.slot m₁.nextSlot)
        (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) g.low.dest
        { m₁ with nextSlot := m₁.nextSlot + 1 } =
      .ok (chain, g.low.after) := by
    rw [← haC]
    exact chainOk.1
  obtain ⟨eh₁, hhh₁, heh₁⟩ := hchk.pok.found₁.at_
  obtain ⟨eh₂, hhh₂, heh₂⟩ := hchk.pok.found₂.at_
  obtain ⟨pty, pb₁, eo₁⟩ :=
    Inv.enumAtInfo
      ⟨g.low.before, g.st₁.tick, { g.fst₁ with cost := g.fst₁.cost + 1 }, path, eh₁, payloads, lin,
        tag, payload⟩
      ⟨hg.ct.inv₁.tick, hhh₁, heh₁.1, hcore.get₁⟩
  obtain ⟨_, pb₂, eo₂⟩ :=
    Inv.enumAtInfo
      ⟨g.low.before, g.st₂.tick, { g.fst₂ with cost := g.fst₂.cost + 1 }, path, eh₂, payloads, lin,
        tag, payload⟩
      ⟨hg.ct.inv₂.tick, hhh₂, heh₂.1, hcore.get₂⟩
  have hk₂ := eo₂.getTy
  rw [eo₁.getTy, Option.some.injEq] at hk₂
  subst hk₂
  obtain ⟨oArm, hoArm⟩ := ctCheckArms_at hchk.ctArms hcore.armAt
  have hrf : Borrow.NoAlias.refFree payload = true := by
    simpa [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] using
      hg.ct.rel.holds₁.get_free (pr := ⟨path, pl.tree, .enum tag payload⟩)
        (hg.ct.rel.holds₁.resolve (q := ⟨.w64, scrut, pl, path⟩) ⟨hchk.placeLabel, hcore.resolve₁⟩)
        hcore.get₁
  let mc : MatchCtx g :=
    ⟨arm, payloads, lin, path, tag, a, o, payload, pty, oArm, m₁, fstP₁, fstP₂, eh₁, eh₂, pb₁, pb₂,
      outArm₁, outArm₂, ihArms, hcore.resolve₁, hcore.resolve₂, hcore.get₁, hcore.get₂, hcore.armAt,
      eo₁.getTy, hcore.eval₁, hcore.eval₂, hrf, hchk.armsTyped, hchk.armsBorrowed, hoArm,
      ctLowerOkArms_at hchk.lowArms hcore.armAt, hchk.growsP, hchk.pok.found₁.fresh,
      hchk.pok.found₂.fresh, (hchk.pok.found₁.below a (by simp [locSlots])).1,
      hchk.pok.memEq a o rfl, ⟨hhh₁, heh₁.1, heh₁.2.1⟩, ⟨hhh₂, heh₂.1, heh₂.2.1⟩, eo₁, eo₂⟩
  obtain ⟨href, slRest⟩ := matchEnum_dispatch_arms hg mc tagBytes hchain
  exact
    ⟨href, by
      rw [← hcode]
      exact SameLeak.tick_seq (SameLeak.seq_normal (hchk.pok.step hg.ct.tick) slRest)⟩

/-- Enum pattern matching `.matchEnum scrut arms` preserves `RefAgree` and `SameLeak`. -/
private theorem matchEnum_sameLeak {pe : PairEnv} {scrut : Core.Place} {arms : ExpList}
    (ihArms : SameLeakArmsHyp pe arms) : SameLeakHyp pe (.matchEnum scrut arms) := fun g hg => by
  obtain ⟨r, m₁, rOk⟩ := mBind_ok (by simpa only [lowerExp_matchEnum] using hg.r₁.before.lowered)
  obtain ⟨_, typedP, armsTyOk⟩ := exBind_ok (by simpa only [Check.typeOf] using hg.r₁.before.typed)
  obtain ⟨_, hb⟩ := hg.r₁.before.borrowed
  obtain ⟨_, -, hb1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, typedP', borrowedArms⟩ := exBind_ok hb1
  rw [typedP', Except.ok.injEq] at typedP
  subst typedP
  obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  split at hchk
  · simp [LabelCheck.refuse] at hchk
  rename_i hns
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  obtain ⟨oa, hoa', _⟩ := exBind_ok hchk
  have hoa := unbind_ok hoa'
  have hlowOk := hg.hlow
  simp only [ctLowerOk] at hlowOk
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
  cases hres₁ : scrut.resolve .w64 g.st₁ <;> simp [hres₁] at ev₁
  rename_i path
  have hres₂ : scrut.resolve .w64 g.st₂ = some path := by
    rw [←
      Rel.resolve_eq (pc := ⟨.w64, scrut, pl⟩) hg.ct.rel
        ⟨hpl, LabelTree.not_allSecret_of_not_isSecret hns.1, hns.2⟩,
      hres₁]
  cases hget₁ : g.st₁.get path <;> simp [hget₁] at ev₁
  rename_i v₁
  cases v₁ <;> simp only [reduceCtorEq, Option.map_eq_some_iff] at ev₁
  rename_i tag payload
  obtain ⟨outArm₁, evalArms₁, hout₁⟩ := ev₁
  have hget₂ := matchEnum_get_eq hg.ct.rel hpl hns.1 ⟨hres₁, hget₁⟩
  simp only [hres₂, hget₂, Option.map_eq_some_iff] at ev₂
  obtain ⟨outArm₂, evalArms₂, hout₂⟩ := ev₂
  obtain ⟨arm, hat, evalA₁⟩ := evalArm_some evalArms₁
  have evalA₂ : arm.eval pe.run₂.core (g.st₂.tick.push payload) = some outArm₂ := by
    rwa [← (armAt_some hat).eval]
  have hrty := resolvePlace_ty hg.r₁.before.agrees scrut rOk.1 typedP'
  obtain ⟨fstP₁, fstP₂, pok⟩ :=
    resolvePlace_sameLeak (q := ⟨g.chk.ctx, scrut, r, m₁, r.ty, path⟩) scrut hg.ct.tick
      ⟨⟨hg.r₁.before.agrees, rOk.1, by rwa [hrty],
          (Core.Place.resolve_addSteps .w64 g.st₁ 1 scrut).trans hres₁⟩,
        rfl, viewPlace_of_placeLabel' hpl, hns.2⟩
  have g₁ := grows_resolvePlace' rOk.1
  have rest := rOk.2
  rcases r with ⟨rcode, loc, rty⟩
  simp only at hrty rest pok armsTyOk borrowedArms
  subst hrty
  cases rty <;> cases loc <;> try exact (M.refuse_ok.1 rest).elim
  obtain ⟨href, sl⟩ :=
    matchEnum_enum_branch hg ihArms ⟨hres₁, hres₂, hget₁, hget₂, hat, evalA₁, evalA₂⟩
      ⟨pok, hpl, armsTyOk, ⟨_, borrowedArms⟩, hoa, hlowOk, g₁, rest⟩
  exact
    ⟨by
      rw [← hout₁, ← hout₂]
      exact href, sl⟩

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
        exact ⟨off, _, _, w, offOk.1, rfl, rfl, wBytes, rfl, rfl⟩, innerOk.1, after, codeEq.symm⟩

/-- Proof-only slot equality premises for `loop_iter_exit`. -/
private structure LoopExitSlots (c : LoopCode) (i h : Nat) (f₁ f₂ : Flat.State 64) : Prop where
  /-- first counter slot equals `i` -/
  counter₁ : f₁.frame.slots c.counter = BitVec.ofNat 64 i
  /-- first bound slot equals `h` -/
  bound₁ : f₁.frame.slots c.bound = BitVec.ofNat 64 h
  /-- second counter slot equals `i` -/
  counter₂ : f₂.frame.slots c.counter = BitVec.ofNat 64 i
  /-- second bound slot equals `h` -/
  bound₂ : f₂.frame.slots c.bound = BitVec.ofNat 64 h

/-- When `h ≤ i`, a loop iteration immediately exits via `br 1` with equal leakage traces. -/
private theorem loop_iter_exit {lctx₁ lctx₂ : Flat.LeakCtx 64} {c : LoopCode} {i h : Nat}
    {f₁ f₂ : Flat.State 64} (hbnd : i < 2 ^ 64 ∧ h < 2 ^ 64 ∧ h ≤ i)
    (hslots : LoopExitSlots c i h f₁ f₂) : SameLeak lctx₁ lctx₂ (.loop c.iteration) f₁ f₂ := by
  have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 h) = 0#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbnd.1, Nat.mod_eq_of_lt hbnd.2.1,
      Nat.not_lt.2 hbnd.2.2]
  have mkExit :
    ∀ {ctx : Flat.Ctx 64} {f : Flat.State 64},
      f.frame.slots c.counter = BitVec.ofNat 64 i →
        f.frame.slots c.bound = BitVec.ofNat 64 h →
        ∃ fe, IsLoopStop (Flat.exec ctx fe c.iteration f) :=
    fun {ctx f} hc hb =>
    ⟨4, by
      simp only [LoopCode.iteration, seqs, Flat.exec, Flat.execSimple, Flat.Operand.eval, hc, hb,
        hult, Frame.set_slots, ↓reduceIte, IsLoopStop]
      exact .inr (.inl ⟨0, _, rfl⟩)⟩
  refine
    SameLeak.loop_stop ⟨mkExit hslots.counter₁ hslots.bound₁, mkExit hslots.counter₂ hslots.bound₂⟩
      ?_
  simp only [LoopCode.iteration, seqs]
  refine SameLeak.bin_nvl_seq rfl ?_
  simp only [Flat.Operand.eval, hslots.counter₁, hslots.bound₁, hslots.counter₂, hslots.bound₂,
    hult]
  have hs :
    ∀ (ctx : Flat.Ctx 64) (f : Flat.State 64),
      IsSeqStop
        (Flat.exec ctx 2 (.ite (.slot c.test) .skip (.br 1))
          { f with frame := f.frame.set c.test 0#64 }) :=
    fun _ _ => by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots, IsSeqStop]
  exact
    SameLeak.seq_stop ⟨⟨2, hs _ _⟩, ⟨2, hs _ _⟩⟩
      (SameLeak.ite_false (by simp [Flat.Operand.eval, Frame.set_slots])
        (by simp [Flat.Operand.eval, Frame.set_slots])
        ⟨1, 1, rfl, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple]⟩)

/-- Shared paired loop context built on `ExpCtx` and two `Lower.Sim.LoopRun`s. This mixes data and
proof evidence. -/
private structure LoopCtx {pe ty lo hi limit body} (g : ExpCtx pe (.loop ty lo hi limit body)) where
  /-- lowered loop pieces -/
  c : LoopCode
  /-- evaluated upper bound -/
  upper : Nat
  /-- checked type of the loop body -/
  tyBody : Option Ty
  /-- constant-time label check output for the body -/
  oB : Out
  /-- first `LoopRun.Ok` bundle -/
  ok₁ : (LoopRun.mk pe.run₁ g.low g.chk c ty lo hi limit body g.fst₁ g.out₁ upper).Ok
  /-- second `LoopRun.Ok` bundle -/
  ok₂ : (LoopRun.mk pe.run₂ g.low g.chk c ty lo hi limit body g.fst₂ g.out₂ upper).Ok
  /-- induction hypothesis for the loop body -/
  ihBody : SameLeakHyp pe body
  /-- body typing evidence -/
  typedBody : Check.typeOf ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) body = .ok tyBody
  /-- body constant-time label check -/
  hoB :
    LabelCheck.ctCheck ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false body =
      .ok oB
  /-- body constant-time lowering check -/
  hlowB : ctLowerOk ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) false body = true

/-- First `LoopRun` extracted from `LoopCtx`. -/
private abbrev LoopCtx.lr₁ {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) : LoopRun .w64 :=
  ⟨pe.run₁, g.low, g.chk, lc.c, ty, lo, hi, limit, body, g.fst₁, g.out₁, lc.upper⟩

/-- Second `LoopRun` extracted from `LoopCtx`. -/
private abbrev LoopCtx.lr₂ {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) : LoopRun .w64 :=
  ⟨pe.run₂, g.low, g.chk, lc.c, ty, lo, hi, limit, body, g.fst₂, g.out₂, lc.upper⟩

/-- Proof-only loop-head invariant at remaining iteration count `k`. -/
private structure LoopHeadOk {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (k idx : Nat) (s₁ s₂ : Core.State) (f₁ f₂ : Flat.State 64) : Prop where
  /-- remaining iterations equal `k` -/
  rem : lc.upper - idx = k
  /-- first `LoopRun.Head` invariant -/
  head₁ : lc.lr₁.Head idx s₁ f₁
  /-- second `LoopRun.Head` invariant -/
  head₂ : lc.lr₂.Head idx s₂ f₂
  /-- Core states satisfy `LabelSound.Rel` -/
  rel : LabelSound.Rel ⟨pe.lctx₁.labels, g.cells⟩ s₁ s₂
  /-- reference cells agree at the loop head -/
  href : RefAgree g.cells s₁ s₂
  /-- remaining visits in the first run are well-typed -/
  typ₁ :
    ∀ x ∈ Borrow.NoAlias.visitIterate lc.lr₁.visitStep lc.lr₁.step k idx s₁,
      TypeSound.Typed pe.run₁.core x
  /-- remaining visits in the second run are well-typed -/
  typ₂ :
    ∀ x ∈ Borrow.NoAlias.visitIterate lc.lr₂.visitStep lc.lr₂.step k idx s₂,
      TypeSound.Typed pe.run₂.core x

/-- Proof-only head and entry premises for one continuing loop iteration. -/
private structure LoopContHead (lr : LoopRun .w64) (idx rem : Nat) (st : Core.State)
    (f fstS : Flat.State 64) : Prop where
  /-- loop-head invariant at `idx` -/
  head : lr.Head idx st f
  /-- remaining iterations equal `rem + 1` -/
  remEq : lr.upper - idx = rem + 1
  /-- loop-body entry invariant -/
  entered : lr.Entered idx st fstS
  /-- counter store reaches `fstS` -/
  storeReach : Reaches lr.run.flat lr.code.store { f with frame := f.frame.set lr.code.test 1 } fstS

/-- Proof-only body evaluation and `Finish` premises for one continuing loop iteration. -/
private structure LoopContBody (lr : LoopRun .w64) (tyBody : Option Ty) (idx : Nat)
    (st stB : Core.State) (fstS : Flat.State 64) (fB : Nat) (sig : Signal) : Prop where
  /-- Core evaluation of `lr.body` -/
  eval : lr.body.eval lr.run.core (st.push (.scalar lr.ty idx)) = some ⟨sig, stB⟩
  /-- outcome continues the loop (`cont` or `normal`) -/
  contSig : sig = .cont ∨ ∃ v, sig = .normal v
  /-- Flat `Finish` evidence for the body -/
  fin :
    Finish lr.run lr.bodyScope lr.code.inBody tyBody .none fstS ⟨sig, stB⟩
      (Flat.exec lr.run.flat fB lr.code.inner fstS)

/-- Proof-only outcome of one continuing loop body execution. -/
private structure LoopContInnerOut (lr : LoopRun .w64) (tyBody : Option Ty) (stB : Core.State)
    (fstS m : Flat.State Width.w64.bits) : Prop where
  /-- inner block reaches `m` -/
  reach : Reaches lr.run.flat (.block lr.code.inner) fstS m
  /-- body execution preserves `Keeps` -/
  keeps : Keeps lr.run (lr.code.bodyScope lr.low.scope lr.ty) lr.code.inBody tyBody .none fstS m
  /-- body execution maintains `Inv` at `stB` -/
  inv : Inv lr.run (lr.code.bodyScope lr.low.scope lr.ty) lr.code.inBody stB m

/-- Extracting the normal or `continue` inner-block result for one continuing loop iteration. -/
private theorem loop_step_cont_inner {lr : LoopRun .w64} {tyBody idx st stB fstS fB sig}
    (hbody : LoopContBody lr tyBody idx st stB fstS fB sig) :
    ∃ m, LoopContInnerOut lr tyBody stB fstS m := by
  have fin := hbody.fin
  cases h' : Flat.exec lr.run.flat fB lr.code.inner fstS with
  | normal m =>
    rcases hbody.contSig with hsig | ⟨_, hsig⟩
    · simp [h', hsig, Finish] at fin
    rw [h', hsig] at fin
    obtain ⟨hk, hrest⟩ := fin
    exact ⟨m, ⟨fB + 1, by simp [Flat.exec, h']⟩, hk, hrest.2.1⟩
  | branch d m =>
    rcases hbody.contSig with hsig | ⟨_, hsig⟩
    · rw [h', hsig] at fin
      rcases fin.2.1 with ⟨hbad, _⟩ | ⟨_, rfl⟩
      · cases hbad
      exact ⟨m, ⟨fB + 1, by simp [Flat.exec, h']⟩, fin.1, fin.2.2⟩
    · simp [h', hsig, Finish] at fin
  | _ => rcases hbody.contSig with hsig | ⟨_, hsig⟩ <;> simp [h', hsig, Finish] at fin

/-- One side of continuing a loop iteration from `idx` to `idx + 1`. -/
private theorem loop_step_cont_side {lr : LoopRun .w64} {ctx tyBody idx rem st stB f fstS fB sig}
    (hctx : lr.run.flat = ctx) (ok : lr.Ok) (hhead : LoopContHead lr idx rem st f fstS)
    (hbody : LoopContBody lr tyBody idx st stB fstS fB sig) :
    ∃ fstB,
      Reaches ctx (.block lr.code.inner) fstS fstB ∧
        ((∃ fe,
            Flat.exec ctx fe lr.code.iteration f =
              .branch 0
                { fstB with
                  frame :=
                    fstB.frame.set lr.code.counter (BitVec.ofNat Width.w64.bits (idx + 1)) }) ∧
          lr.Head (idx + 1) stB.pop
            { fstB with
              frame :=
                fstB.frame.set lr.code.counter (BitVec.ofNat Width.w64.bits (idx + 1)) }) := by
  obtain ⟨fstB, hinner⟩ := loop_step_cont_inner hbody
  have atL := hhead.entered.leave ok hhead.head ⟨hinner.keeps, hinner.inv⟩
  let fstN : Flat.State Width.w64.bits :=
    { fstB with frame := fstB.frame.set lr.code.counter (BitVec.ofNat Width.w64.bits (idx + 1)) }
  have hbelow : idx < lr.upper := by
    have := hhead.remEq
    omega
  obtain ⟨fe, hfe⟩ :=
    (hhead.head.prefix ok hbelow hhead.storeReach (rest :=
        [.bin lr.code.counter .add (.slot lr.code.counter) (.imm 1), .br 0])
        (Ends.seqs_cons hinner.reach
          (Ends.seqs_cons
            ⟨1, by
              simp only [Flat.exec, Flat.execSimple, Flat.Operand.eval, atL.counter,
                Flat.BinOp.eval, BitVec.ofNat_add, fstN]⟩
            (Ends.br fstN 0)))).2
  have hrem : lr.upper - (idx + 1) = rem := by
    have := hhead.remEq
    omega
  refine
    ⟨fstB, Reaches.of_ctx hctx hinner.reach, ⟨fe, by rwa [← hctx]⟩,
      ⟨⟨(OnlyFresh.set ok.grows.1.slots _).inv atL.inv,
          atL.keeps.then (OnlyFresh.set ok.grows.1.slots _).keeps, by simp [Frame.set_slots], by
          simpa [Frame.set_slots, LoopCode.bound, LoopCode.counter] using atL.bound⟩,
        by
        have := ok.upper
        omega, ?_, ?_⟩⟩
  · have hit := hhead.head.iterate
    rw [hhead.remEq] at hit
    simp only [Exp.iterate, LoopRun.step, hbody.eval, Option.map_some, Outcome.pop] at hit
    rw [hrem]
    rcases hbody.contSig with hsig | ⟨_, hsig⟩ <;> simp [hsig] at hit ⊢ <;> exact hit
  · intro v mv
    apply hhead.head.sound v
    rw [hhead.remEq]
    simp only [Borrow.NoAlias.visitIterate, LoopRun.step, hbody.eval, Option.map_some, Outcome.pop,
      List.mem_append]
    rw [hrem] at mv
    rcases hbody.contSig with hsig | ⟨_, hsig⟩ <;> simp [hsig, mv]

/-- Proof-only head and store premises for one stopping loop iteration. -/
private structure LoopStopHead (lr : LoopRun .w64) (idx : Nat) (st : Core.State)
    (f fstS : Flat.State 64) : Prop where
  /-- loop-head invariant at `idx` -/
  head : lr.Head idx st f
  /-- `idx` lies strictly below the upper bound -/
  below : idx < lr.upper
  /-- counter store reaches `fstS` -/
  storeReach : Reaches lr.run.flat lr.code.store { f with frame := f.frame.set lr.code.test 1 } fstS

/-- Single-side stopping outcome of one loop iteration via `brk` or `ret`. This is a mix of data
(fuel counts and Flat outcome) and proof-only evidence. -/
private structure LoopStopSideOut (code : LoopCode) (ctx : Flat.Ctx 64)
    (f fstS : Flat.State 64) where
  /-- fuel for `.block code.inner` -/
  fb : Nat
  /-- stopping Flat outcome -/
  o : Flat.Outcome 64
  /-- executing `.block code.inner` yields `o` -/
  execBlock : Flat.exec ctx fb (.block code.inner) fstS = o
  /-- `o` is a non-zero branch or a return -/
  stop : (∃ d s', o = .branch (d + 1) s') ∨ ∃ vs s', o = .ret vs s'
  /-- fuel for `code.iteration` -/
  fi : Nat
  /-- executing `code.iteration` from `f` yields `o` -/
  execIter : Flat.exec ctx fi code.iteration f = o

/-- One side of stopping a loop iteration via `brk` or `ret`. -/
private theorem loop_step_stop_side {lr : LoopRun .w64} {ctx tyBody idx st stB f fstS fB sig}
    (hctx : lr.run.flat = ctx) (ok : lr.Ok) (hhead : LoopStopHead lr idx st f fstS)
    (hbody :
      (sig = .brk ∨ ∃ v, sig = .ret v) ∧
        Finish lr.run lr.bodyScope lr.code.inBody tyBody .none fstS ⟨sig, stB⟩
          (Flat.exec lr.run.flat fB lr.code.inner fstS)) :
    Nonempty (LoopStopSideOut lr.code ctx f fstS) := by
  have wrap :
    ∀ {o : Flat.Outcome Width.w64.bits},
      Flat.exec lr.run.flat (fB + 1) (.block lr.code.inner) fstS = o →
        ((∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')) →
        ∃ fi, Flat.exec ctx fi lr.code.iteration f = o :=
    fun {o} eb ho => by
    have hno : o ≠ .outOfFuel := by rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    have hstop : ∀ mid, o ≠ .normal mid := by rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    obtain ⟨fi, hfi⟩ :=
      (hhead.head.prefix ok hhead.below hhead.storeReach (rest :=
          [.bin lr.code.counter .add (.slot lr.code.counter) (.imm 1), .br 0])
          (Ends.seqs_stop ⟨hno, fB + 1, eb⟩ hstop)).2
    exact ⟨fi, by rwa [← hctx]⟩
  have fin := hbody.2
  cases h' : Flat.exec lr.run.flat fB lr.code.inner fstS with
  | branch d m =>
    rcases hbody.1 with hsig | ⟨_, hsig⟩
    · rw [h', hsig] at fin
      rcases fin.2.1 with ⟨_, rfl⟩ | ⟨hbad, _⟩
      · have eb : Flat.exec lr.run.flat (fB + 1) (.block lr.code.inner) fstS = .branch 1 m := by
          simp only [Flat.exec, h']
        obtain ⟨fi, hfi⟩ := wrap eb (.inl ⟨0, m, rfl⟩)
        exact ⟨⟨fB + 1, .branch 1 m, by rwa [← hctx], .inl ⟨0, m, rfl⟩, fi, hfi⟩⟩
      · cases hbad
    · simp [h', hsig, Finish] at fin
  | ret vs m =>
    rcases hbody.1 with hsig | ⟨_, hsig⟩
    · simp [h', hsig, Finish] at fin
    have eb : Flat.exec lr.run.flat (fB + 1) (.block lr.code.inner) fstS = .ret vs m := by
      simp only [Flat.exec, h']
    obtain ⟨fi, hfi⟩ := wrap eb (.inr ⟨vs, m, rfl⟩)
    exact ⟨⟨fB + 1, .ret vs m, by rwa [← hctx], .inr ⟨vs, m, rfl⟩, fi, hfi⟩⟩
  | _ => rcases hbody.1 with hsig | ⟨_, hsig⟩ <;> simp [h', hsig, Finish] at fin

/-- Wrapping one loop iteration's tail with the comparison, branch, and counter store preserves
`SameLeak`. -/
private theorem loop_iter_prefix {pe ty lo hi limit body idx rem s₁ s₂ f₁ f₂ fstS₁ fstS₂ tail}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (lc : LoopCtx g)
    (hok : LoopHeadOk lc (rem + 1) idx s₁ s₂ f₁ f₂)
    (hstore :
      StepSameLeak pe.lctx₁ pe.lctx₂ lc.c.store { f₁ with frame := f₁.frame.set lc.c.test 1 }
          { f₂ with frame := f₂.frame.set lc.c.test 1 } fstS₁ fstS₂ ∧
        SameLeak pe.lctx₁ pe.lctx₂ tail fstS₁ fstS₂) :
    SameLeak pe.lctx₁ pe.lctx₂
      (.seq (.bin lc.c.test .ult (.slot lc.c.counter) (.slot lc.c.bound))
        (.seq (.ite (.slot lc.c.test) .skip (.br 1)) (.seq lc.c.store tail)))
      f₁ f₂ := by
  have below : idx < lc.upper := by
    have := hok.rem
    omega
  have hsmall : idx < 2 ^ 64 := hok.head₁.small
  have hup : lc.upper < 2 ^ 64 := lc.ok₁.upper
  have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 idx) (BitVec.ofNat 64 lc.upper) = 1#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hup, below]
  refine SameLeak.bin_nvl_seq rfl ?_
  have hc₁ : f₁.frame.slots lc.c.counter = BitVec.ofNat 64 idx := hok.head₁.counter
  have hb₁ : f₁.frame.slots lc.c.bound = BitVec.ofNat 64 lc.upper := hok.head₁.bound
  have hc₂ : f₂.frame.slots lc.c.counter = BitVec.ofNat 64 idx := hok.head₂.counter
  have hb₂ : f₂.frame.slots lc.c.bound = BitVec.ofNat 64 lc.upper := hok.head₂.bound
  simp only [Flat.Operand.eval, hc₁, hb₁, hc₂, hb₂, hult]
  have rIte :
    ∀ (ctx : Flat.Ctx 64) (f : Flat.State 64),
      Reaches ctx (.ite (.slot lc.c.test) .skip (.br 1))
        { f with frame := f.frame.set lc.c.test 1#64 }
        { f with frame := f.frame.set lc.c.test 1#64 } :=
    fun _ _ => ⟨2, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots]⟩
  exact
    SameLeak.seq_normal
      ⟨rIte _ _, rIte _ _,
        SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots])
          (by simp [Flat.Operand.eval, Frame.set_slots])
          ⟨1, 1, rfl, by simp [Flat.Stmt.leak, Flat.Stmt.leakSimple]⟩⟩
      (SameLeak.seq_normal hstore.1 hstore.2)

/-- Proof-only entry and Core evaluation premises for `loop_iter_run_body`. -/
private structure LoopBodyEnter {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (idx : Nat) (s₁ s₂ : Core.State) (fstS₁ fstS₂ : Flat.State 64)
    (oBody₁ oBody₂ : Core.Outcome) : Prop where
  /-- first run's loop-body entry invariant -/
  ent₁ : lc.lr₁.Entered idx s₁ fstS₁
  /-- second run's loop-body entry invariant -/
  ent₂ : lc.lr₂.Entered idx s₂ fstS₂
  /-- first Core body evaluation -/
  eval₁ : body.eval pe.run₁.core (s₁.push (.scalar ty idx)) = some oBody₁
  /-- second Core body evaluation -/
  eval₂ : body.eval pe.run₂.core (s₂.push (.scalar ty idx)) = some oBody₂

/-- Proof-only outcome of running the loop body on one iteration in `loop_iter_run_body`. -/
private structure LoopBodyOut {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (fstS₁ fstS₂ : Flat.State 64) (oBody₁ oBody₂ : Core.Outcome) : Prop where
  /-- reference cells agree after the body -/
  refAgree : RefAgree (⟨.leaf false, false⟩ :: g.cells) oBody₁.state oBody₂.state
  /-- body emits equal Flat leakage traces -/
  sameLeak : SameLeak pe.lctx₁ pe.lctx₂ lc.c.inner fstS₁ fstS₂
  /-- first Flat `Finish` witness for the body -/
  fin₁ :
    ∃ f₁B,
      Finish pe.run₁ (lc.c.bodyScope g.low.scope ty) lc.c.inBody lc.tyBody .none fstS₁ oBody₁
        (Flat.exec pe.run₁.flat f₁B lc.c.inner fstS₁)
  /-- second Flat `Finish` witness for the body -/
  fin₂ :
    ∃ f₂B,
      Finish pe.run₂ (lc.c.bodyScope g.low.scope ty) lc.c.inBody lc.tyBody .none fstS₂ oBody₂
        (Flat.exec pe.run₂.flat f₂B lc.c.inner fstS₂)
  /-- `LabelSound.Lock` witness linking both body outcomes -/
  lock :
    LabelSound.Lock ⟨pe.lctx₁.labels, g.retTree⟩ (⟨.leaf false, false⟩ :: g.cells) lc.oB oBody₁
      oBody₂

/-- Running the loop body on one iteration yields `LoopBodyOut`. -/
private theorem loop_iter_run_body
    {pe ty lo hi limit body rem idx s₁ s₂ f₁ f₂ fstS₁ fstS₂ oBody₁ oBody₂}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (hg : g.Ok) (lc : LoopCtx g)
    (hok : LoopHeadOk lc (rem + 1) idx s₁ s₂ f₁ f₂)
    (hent : LoopBodyEnter lc idx s₁ s₂ fstS₁ fstS₂ oBody₁ oBody₂) :
    LoopBodyOut lc fstS₁ fstS₂ oBody₁ oBody₂ := by
  have hsd₁ := hok.head₁.sound
  have hsd₂ := hok.head₂.sound
  rw [show lc.lr₁.upper - idx = rem + 1 from hok.rem] at hsd₁
  rw [show lc.lr₂.upper - idx = rem + 1 from hok.rem] at hsd₂
  have htyp₁ := hok.typ₁
  have htyp₂ := hok.typ₂
  simp only [Borrow.NoAlias.visitIterate, LoopRun.visitStep, LoopRun.step] at hsd₁ hsd₂ htyp₁ htyp₂
  have hrelB :=
    LabelSound.Rel.push_free (p := ⟨.leaf false, .scalar ty idx, .scalar ty idx⟩) hok.rel
      ⟨rfl, rfl, ValAgree.refl (.leaf false) _⟩
  have hagB :
    Agrees (lc.c.bodyScope g.low.scope ty) ((g.chk.ctx.push (.scalar ty) .counter).withLoop true) :=
    { lc.ok₁.agrees.push ⟨.scalar ty, lc.c.home, false⟩ (binder := .counter) rfl with
      inLoop := rfl }
  let bodyLow : Lowered :=
    ⟨lc.c.bodyScope g.low.scope ty, .none, lc.c.inBody, lc.c.afterBody, lc.c.inner⟩
  let bodyChk : Checked :=
    ⟨(g.chk.ctx.push (.scalar ty) .counter).withLoop true, lc.tyBody, g.chk.loans,
      g.chk.liveAfter ++ Borrow.usedLevels g.chk.ctx (.loop ty lo hi limit body)⟩
  have hafter : g.low.after = { lc.c.afterBody with dataTop := lc.c.afterHi.dataTop } :=
    lc.ok₁.code.after
  have mkRun :
    ∀ {rn : Run .w64} {fst : Flat.State 64} {out : Core.Outcome} {s : Core.State}
      {fstS : Flat.State 64} {oB : Core.Outcome},
      (LoopRun.mk rn g.low g.chk lc.c ty lo hi limit body fst out lc.upper).Ok →
        (LoopRun.mk rn g.low g.chk lc.c ty lo hi limit body fst out lc.upper).Entered idx s fstS →
        body.eval rn.core (s.push (.scalar ty idx)) = some oB →
        (∀ v ∈ Borrow.NoAlias.visits rn.core body (s.push (.scalar ty idx)),
          VisitOk .w64 rn.core v) →
        (∀ x ∈ Borrow.NoAlias.visits rn.core body (s.push (.scalar ty idx)),
          TypeSound.Typed rn.core x) →
        OneRun ⟨rn, bodyLow, bodyChk, body, s.push (.scalar ty idx), fstS, oB⟩ :=
    fun hokl hent' hev hsd htyp =>
    ⟨⟨hokl.code.body, by simpa [bodyLow, hafter] using hokl.fits, by
        simpa [bodyLow, hafter] using hokl.workFits, lc.typedBody, hokl.borrowed, hagB,
        hokl.callees, hent'.inv, hsd, fun _ _ => destOk_none⟩,
      hev, htyp⟩
  have rB₁ :=
    mkRun lc.ok₁ hent.ent₁ hent.eval₁ (fun _ mv => hsd₁ _ (List.mem_append_left _ mv))
      (fun _ mx => htyp₁ _ (List.mem_append_left _ mx))
  have rB₂ :=
    mkRun lc.ok₂ hent.ent₂ hent.eval₂ (fun _ mv => hsd₂ _ (List.mem_append_left _ mv))
      (fun _ mx => htyp₂ _ (List.mem_append_left _ mx))
  have rctxB := hg.rctx.sub fun _ _ m => by simpa [Lower.callSites] using m
  let gB : ExpCtx pe body :=
    ⟨g.retTree, ⟨.leaf false, false⟩ :: g.cells, lc.oB, bodyLow, bodyChk, s₁.push (.scalar ty idx),
      s₂.push (.scalar ty idx), fstS₁, fstS₂, oBody₁, oBody₂⟩
  obtain ⟨hrefB, slB⟩ :=
    lc.ihBody gB
      ⟨hg.ct.update (cs' := gB.ctState) rfl ⟨hent.ent₁.inv, hent.ent₂.inv⟩
          ⟨hrelB, refAgree_push_nonref hok.href⟩,
        rctxB, rB₁, rB₂, lc.hoB, lc.hlowB, DestAgree.nonMem (by simp [bodyLow]) (by simp [bodyLow]),
        fun _ _ h => by cases h⟩
  exact
    ⟨hrefB, slB, rB₁.finish, rB₂.finish,
      rctxB.lock lc.hoB hrelB ⟨rB₁.typed, rB₂.typed, fun _ _ m => m, hent.eval₁, hent.eval₂⟩⟩

/-- Counter-store step on one loop iteration preserves `SameLeak`. -/
private theorem loop_iter_store_step {pe ty lo hi limit body rem idx s₁ s₂ f₁ f₂ fstS₁ fstS₂}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (hg : g.Ok) (lc : LoopCtx g)
    (hok : LoopHeadOk lc (rem + 1) idx s₁ s₂ f₁ f₂)
    (hstore :
      Reaches pe.run₁.flat lc.c.store { f₁ with frame := f₁.frame.set lc.c.test 1 } fstS₁ ∧
        Reaches pe.run₂.flat lc.c.store { f₂ with frame := f₂.frame.set lc.c.test 1 } fstS₂) :
    StepSameLeak pe.lctx₁ pe.lctx₂ lc.c.store { f₁ with frame := f₁.frame.set lc.c.test 1 }
      { f₂ with frame := f₂.frame.set lc.c.test 1 } fstS₁ fstS₂ := by
  have hstore_sf : ∃ postS, SafeFlat (.ofSlot lc.c.counter) lc.c.store postS := by
    have home := lc.ok₁.code.home
    unfold CounterHome at home
    split at home
    · obtain ⟨_, _, h1⟩ := home
      obtain ⟨_, _, h⟩ := h1
      have hmid := h.2.2
      have htail := hmid.2.2
      rw [htail.2]
      exact ⟨_, SafeFlatBr.seq .frameAddr (.store (by simp))⟩
    · rw [home.2.1]
      exact ⟨_, .skip⟩
  obtain ⟨_, hstore_sf⟩ := hstore_sf
  have hdaEq : pe.run₁.dataAddr = pe.run₂.dataAddr :=
    hg.ct.inv₁.dataAddr.symm.trans (hg.ct.dataAddrEq.trans hg.ct.inv₂.dataAddr)
  exact
    ⟨hg.ct.reach₁ hstore.1, hg.ct.reach₂ hstore.2,
      (hstore_sf.reaches
          (FrameAgree.ofSlot (fst₁ := { f₁ with frame := f₁.frame.set lc.c.test 1 }) (fst₂ :=
            { f₂ with frame := f₂.frame.set lc.c.test 1 })
            (hok.head₁.inv.dataAddr.trans (hdaEq.trans hok.head₂.inv.dataAddr.symm))
            (by simp only [Flat.Frame.set, hok.head₁.counter, hok.head₂.counter]))
          ⟨hg.ct.reach₁ hstore.1, hg.ct.reach₂ hstore.2⟩).1⟩

/-- Proof-only premises for closing a stopping (`brk`/`ret`) loop iteration in `loop_iter_stop`. -/
private structure LoopIterStopIn {pe ty lo hi limit body}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (lc : LoopCtx g) (f₁ f₂ fstS₁ fstS₂ : Flat.State 64)
    (sig₁ sig₂ : Signal) (stB₁ stB₂ : Core.State) (f₁B f₂B : Nat) : Prop where
  /-- counter-store `StepSameLeak` -/
  storeStep :
    StepSameLeak pe.lctx₁ pe.lctx₂ lc.c.store { f₁ with frame := f₁.frame.set lc.c.test 1 }
      { f₂ with frame := f₂.frame.set lc.c.test 1 } fstS₁ fstS₂
  /-- first run's counter store reaches `fstS₁` -/
  store₁ : Reaches pe.run₁.flat lc.c.store { f₁ with frame := f₁.frame.set lc.c.test 1 } fstS₁
  /-- second run's counter store reaches `fstS₂` -/
  store₂ : Reaches pe.run₂.flat lc.c.store { f₂ with frame := f₂.frame.set lc.c.test 1 } fstS₂
  /-- loop body emits equal leakage traces -/
  bodyLeak : SameLeak pe.lctx₁ pe.lctx₂ lc.c.inner fstS₁ fstS₂
  /-- reference cells agree after the body -/
  refAgree : RefAgree (⟨.leaf false, false⟩ :: g.cells) stB₁ stB₂
  /-- first body signal stops the loop -/
  stop₁ : sig₁ = .brk ∨ ∃ v, sig₁ = .ret v
  /-- second body signal stops the loop -/
  stop₂ : sig₂ = .brk ∨ ∃ v, sig₂ = .ret v
  /-- loop output states equal popped body states -/
  outStates : g.out₁.state = stB₁.pop ∧ g.out₂.state = stB₂.pop
  /-- first Flat `Finish` evidence for the body -/
  fin₁ :
    Finish pe.run₁ (lc.c.bodyScope g.low.scope ty) lc.c.inBody lc.tyBody .none fstS₁ ⟨sig₁, stB₁⟩
      (Flat.exec pe.run₁.flat f₁B lc.c.inner fstS₁)
  /-- second Flat `Finish` evidence for the body -/
  fin₂ :
    Finish pe.run₂ (lc.c.bodyScope g.low.scope ty) lc.c.inBody lc.tyBody .none fstS₂ ⟨sig₂, stB₂⟩
      (Flat.exec pe.run₂.flat f₂B lc.c.inner fstS₂)

/-- Stopping branch (`brk`/`ret`) of `loop_iter_sameLeak`. -/
private theorem loop_iter_stop
    {pe ty lo hi limit body rem idx s₁ s₂ f₁ f₂ fstS₁ fstS₂ sig₁ sig₂ stB₁ stB₂ f₁B f₂B}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (hg : g.Ok) (lc : LoopCtx g)
    (hok : LoopHeadOk lc (rem + 1) idx s₁ s₂ f₁ f₂)
    (hstop : LoopIterStopIn lc f₁ f₂ fstS₁ fstS₂ sig₁ sig₂ stB₁ stB₂ f₁B f₂B) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) f₁ f₂ := by
  have below : idx < lc.upper := by
    have := hok.rem
    omega
  obtain ⟨sp₁⟩ :=
    loop_step_stop_side (ctx := pe.lctx₁.ctx) hg.ct.ctx₁ lc.ok₁ ⟨hok.head₁, below, hstop.store₁⟩
      ⟨hstop.stop₁, hstop.fin₁⟩
  obtain ⟨sp₂⟩ :=
    loop_step_stop_side (ctx := pe.lctx₂.ctx) hg.ct.ctx₂ lc.ok₂ ⟨hok.head₂, below, hstop.store₂⟩
      ⟨hstop.stop₂, hstop.fin₂⟩
  exact
    ⟨by simpa [hstop.outStates.1, hstop.outStates.2] using hstop.refAgree.pop,
      SameLeak.loop_stop
        ⟨⟨sp₁.fi, by
            rw [sp₁.execIter]
            exact Or.inr sp₁.stop⟩,
          ⟨sp₂.fi, by
            rw [sp₂.execIter]
            exact Or.inr sp₂.stop⟩⟩
        (loop_iter_prefix lc hok
          ⟨hstop.storeStep,
            SameLeak.seq_stop
              ⟨⟨sp₁.fb, by
                  rw [sp₁.execBlock]
                  exact sp₁.stop.elim (fun ⟨d, s', h⟩ => .inl ⟨d + 1, s', h⟩) .inr⟩,
                ⟨sp₂.fb, by
                  rw [sp₂.execBlock]
                  exact sp₂.stop.elim (fun ⟨d, s', h⟩ => .inl ⟨d + 1, s', h⟩) .inr⟩⟩
              hstop.bodyLeak.block⟩)⟩

/-- Proof-only premises for closing a continuing (`normal`/`cont`) loop iteration in
`loop_iter_cont`. -/
private structure LoopIterContIn {pe ty lo hi limit body}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (lc : LoopCtx g) (rem idx : Nat)
    (s₁ s₂ : Core.State) (f₁ f₂ fstS₁ fstS₂ : Flat.State 64) (sig₁ sig₂ : Signal)
    (stB₁ stB₂ : Core.State) (f₁B f₂B : Nat) : Prop where
  /-- counter-store `StepSameLeak` -/
  storeStep :
    StepSameLeak pe.lctx₁ pe.lctx₂ lc.c.store { f₁ with frame := f₁.frame.set lc.c.test 1 }
      { f₂ with frame := f₂.frame.set lc.c.test 1 } fstS₁ fstS₂
  /-- first run's loop-body entry invariant -/
  ent₁ : lc.lr₁.Entered idx s₁ fstS₁
  /-- second run's loop-body entry invariant -/
  ent₂ : lc.lr₂.Entered idx s₂ fstS₂
  /-- first run's counter store reaches `fstS₁` -/
  store₁ : Reaches pe.run₁.flat lc.c.store { f₁ with frame := f₁.frame.set lc.c.test 1 } fstS₁
  /-- second run's counter store reaches `fstS₂` -/
  store₂ : Reaches pe.run₂.flat lc.c.store { f₂ with frame := f₂.frame.set lc.c.test 1 } fstS₂
  /-- loop body emits equal leakage traces -/
  bodyLeak : SameLeak pe.lctx₁ pe.lctx₂ lc.c.inner fstS₁ fstS₂
  /-- first Core body evaluation -/
  eval₁ : body.eval pe.run₁.core (s₁.push (.scalar ty idx)) = some ⟨sig₁, stB₁⟩
  /-- second Core body evaluation -/
  eval₂ : body.eval pe.run₂.core (s₂.push (.scalar ty idx)) = some ⟨sig₂, stB₂⟩
  /-- first body signal continues the loop -/
  cont₁ : sig₁ = .cont ∨ ∃ v, sig₁ = .normal v
  /-- second body signal continues the loop -/
  cont₂ : sig₂ = .cont ∨ ∃ v, sig₂ = .normal v
  /-- first Flat `Finish` evidence for the body -/
  fin₁ :
    Finish pe.run₁ (lc.c.bodyScope g.low.scope ty) lc.c.inBody lc.tyBody .none fstS₁ ⟨sig₁, stB₁⟩
      (Flat.exec pe.run₁.flat f₁B lc.c.inner fstS₁)
  /-- second Flat `Finish` evidence for the body -/
  fin₂ :
    Finish pe.run₂ (lc.c.bodyScope g.low.scope ty) lc.c.inBody lc.tyBody .none fstS₂ ⟨sig₂, stB₂⟩
      (Flat.exec pe.run₂.flat f₂B lc.c.inner fstS₂)
  /-- relational label invariant after the body -/
  rel : LabelSound.Rel ⟨pe.lctx₁.labels, ⟨.leaf false, false⟩ :: g.cells⟩ stB₁ stB₂
  /-- reference cells agree after the body -/
  refAgree : RefAgree (⟨.leaf false, false⟩ :: g.cells) stB₁ stB₂
  /-- induction hypothesis for the remaining `rem` iterations -/
  ihNext :
    ∀ {idx' s₁' s₂' f₁' f₂'},
      LoopHeadOk lc rem idx' s₁' s₂' f₁' f₂' →
        RefAgree g.cells g.out₁.state g.out₂.state ∧
          SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) f₁' f₂'

/-- Continuing branch (`normal`/`cont`) of `loop_iter_sameLeak`. -/
private theorem loop_iter_cont
    {pe ty lo hi limit body rem idx s₁ s₂ f₁ f₂ fstS₁ fstS₂ sig₁ sig₂ stB₁ stB₂ f₁B f₂B}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (hg : g.Ok) (lc : LoopCtx g)
    (hok : LoopHeadOk lc (rem + 1) idx s₁ s₂ f₁ f₂)
    (hcont : LoopIterContIn lc rem idx s₁ s₂ f₁ f₂ fstS₁ fstS₂ sig₁ sig₂ stB₁ stB₂ f₁B f₂B) :
    RefAgree g.cells g.out₁.state g.out₂.state ∧
      SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) f₁ f₂ := by
  rcases
    loop_step_cont_side hg.ct.ctx₁ lc.ok₁ ⟨hok.head₁, hok.rem, hcont.ent₁, hcont.store₁⟩
      ⟨hcont.eval₁, hcont.cont₁, hcont.fin₁⟩ with
    ⟨fstB₁, reachB₁, iterBr₁, nextH₁⟩
  rcases
    loop_step_cont_side hg.ct.ctx₂ lc.ok₂ ⟨hok.head₂, hok.rem, hcont.ent₂, hcont.store₂⟩
      ⟨hcont.eval₂, hcont.cont₂, hcont.fin₂⟩ with
    ⟨fstB₂, reachB₂, iterBr₂, nextH₂⟩
  have htyp₁ := hok.typ₁
  have htyp₂ := hok.typ₂
  simp only [Borrow.NoAlias.visitIterate, LoopRun.visitStep, LoopRun.step] at htyp₁ htyp₂
  obtain ⟨hrefRest, slRest⟩ :=
    hcont.ihNext
      ⟨by
        have := hok.rem
        omega, nextH₁, nextH₂, hcont.rel.pop, hcont.refAgree.pop, fun _ mx =>
        htyp₁ _
          (by rcases hcont.cont₁ with h1 | ⟨_, h1⟩ <;> simp [hcont.eval₁, h1, Outcome.pop, mx]),
        fun _ mx =>
        htyp₂ _
          (by rcases hcont.cont₂ with h2 | ⟨_, h2⟩ <;> simp [hcont.eval₂, h2, Outcome.pop, mx])⟩
  exact
    ⟨hrefRest,
      SameLeak.loop_step ⟨iterBr₁, iterBr₂⟩
        (loop_iter_prefix lc hok
          ⟨hcont.storeStep,
            SameLeak.seq_normal ⟨reachB₁, reachB₂, hcont.bodyLeak.block⟩
              (SameLeak.bin_nvl_seq rfl ⟨1, 1, rfl, rfl⟩)⟩)
        slRest⟩

/-- Induction over remaining loop iterations `n = upper - idx` establishes `RefAgree` and
`SameLeak` on `.loop lc.c.iteration`. -/
private theorem loop_iter_sameLeak {pe ty lo hi limit body}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (hg : g.Ok) (lc : LoopCtx g) (n : Nat) :
    ∀ {idx s₁ s₂ f₁ f₂},
      LoopHeadOk lc n idx s₁ s₂ f₁ f₂ →
        RefAgree g.cells g.out₁.state g.out₂.state ∧
          SameLeak pe.lctx₁ pe.lctx₂ (.loop lc.c.iteration) f₁ f₂ := by
  induction n with
  | zero =>
    intro idx s₁ s₂ f₁ f₂ hok
    have hit₁ := hok.head₁.iterate
    have hit₂ := hok.head₂.iterate
    simp only [LoopCtx.lr₁, LoopCtx.lr₂, hok.rem, Exp.iterate, Option.some.injEq] at hit₁ hit₂
    exact
      ⟨by simpa [← hit₁, ← hit₂] using hok.href,
        loop_iter_exit ⟨hok.head₁.small, lc.ok₁.upper, Nat.sub_eq_zero_iff_le.1 hok.rem⟩
          ⟨hok.head₁.counter, hok.head₁.bound, hok.head₂.counter, hok.head₂.bound⟩⟩
  | succ rem ih =>
    intro idx s₁ s₂ f₁ f₂ hok
    have below : idx < lc.upper := by
      have := hok.rem
      omega
    have hit₁ := hok.head₁.iterate
    have hit₂ := hok.head₂.iterate
    simp only [LoopCtx.lr₁, LoopCtx.lr₂, hok.rem, Exp.iterate, LoopRun.step] at hit₁ hit₂
    cases hev₁ : body.eval pe.run₁.core (s₁.push (.scalar ty idx)) <;> simp [hev₁] at hit₁
    cases hev₂ : body.eval pe.run₂.core (s₂.push (.scalar ty idx)) <;> simp [hev₂] at hit₂
    rename_i oBody₁ oBody₂
    obtain ⟨fstS₁, store₁, ent₁⟩ := hok.head₁.enter lc.ok₁ below
    obtain ⟨fstS₂, store₂, ent₂⟩ := hok.head₂.enter lc.ok₂ below
    have stStep := loop_iter_store_step hg lc hok ⟨store₁, store₂⟩
    have hbody := loop_iter_run_body hg lc hok ⟨ent₁, ent₂, hev₁, hev₂⟩
    obtain ⟨f₁B, fin₁B⟩ := hbody.fin₁
    obtain ⟨f₂B, fin₂B⟩ := hbody.fin₂
    have hag := hbody.lock.agree (ctCheck_exit_false' lc.hoB)
    rcases oBody₁ with ⟨sig₁, stB₁⟩
    rcases oBody₂ with ⟨sig₂, stB₂⟩
    cases hsig₁ : sig₁ with
    | normal _
    | cont =>
      have hsig₂ : sig₂ = .cont ∨ ∃ v, sig₂ = .normal v := by
        rw [hsig₁] at hag
        cases sig₂ <;> simp [LabelSound.Agree] at hag ⊢
      exact
        loop_iter_cont hg lc hok
          ⟨stStep, ent₁, ent₂, store₁, store₂, hbody.sameLeak, hev₁, hev₂, by simp [hsig₁], hsig₂,
            fin₁B, fin₂B, hbody.lock.rel, hbody.refAgree, fun h => ih h⟩
    | brk
    | ret
      _ =>
      have hsig₂' : sig₂ = .brk ∨ ∃ v, sig₂ = .ret v := by
        rw [hsig₁] at hag
        cases sig₂ <;> simp [LabelSound.Agree] at hag ⊢
      have hout : g.out₁.state = stB₁.pop ∧ g.out₂.state = stB₂.pop := by
        rw [hsig₁] at hit₁
        rcases hsig₂' with rfl | ⟨_, rfl⟩ <;>
          ( simp only [Outcome.pop, Option.some.injEq] at hit₁ hit₂
            exact ⟨congrArg Core.Outcome.state hit₁.symm, congrArg Core.Outcome.state hit₂.symm⟩)
      exact
        loop_iter_stop hg lc hok
          ⟨stStep, store₁, store₂, hbody.sameLeak, hbody.refAgree, by simp [hsig₁], hsig₂', hout,
            fin₁B, fin₂B⟩

/-- Proof-only pre-loop invariant and freshness premises for `loop_mkInit`. -/
private structure LoopInitInv (lr : LoopRun .w64) (st : Core.State) (fst₁' fst₂' : Flat.State 64) :
    Prop where
  /-- pre-loop invariant -/
  inv : Inv lr.run lr.low.scope lr.low.before st lr.fst
  /-- lowering `lo` modifies only fresh slots above `lr.low.before` -/
  freshLo : OnlyFresh lr.low.before { lr.fst with cost := lr.fst.cost + 1 } fst₁'
  /-- lowering `hi` modifies only fresh slots above `lr.code.afterLo` -/
  freshHi : OnlyFresh lr.code.afterLo fst₁' fst₂'

/-- Proof-only operand value and bound premises for `loop_mkInit`. -/
private structure LoopInitVal (lr : LoopRun .w64) (loVal : Nat) (fst₁' fst₂' : Flat.State 64) :
    Prop where
  /-- lowered `lo` operand evaluates to `loVal` -/
  loEq : lr.code.loOp.eval fst₁'.frame = BitVec.ofNat 64 loVal
  /-- lowered `hi` operand evaluates to `lr.upper` -/
  hiEq : lr.code.hiOp.eval fst₂'.frame = BitVec.ofNat 64 lr.upper
  /-- `loVal` fits in 64 bits -/
  loSmall : loVal < 2 ^ 64

/-- Loading `lo` and `hi` into `counter` and `bound` establishes the initial `LoopRun.Head`. -/
private theorem loop_mkInit {lr : LoopRun .w64} {loVal st fst₁' fst₂'}
    (codeOk : lr.code.Ok lr.low.scope lr.ty lr.lo lr.hi lr.body lr.low)
    (hinv : LoopInitInv lr st fst₁' fst₂') (hval : LoopInitVal lr loVal fst₁' fst₂')
    (hcore :
      Exp.iterate lr.step (lr.upper - loVal) loVal st.tick = some lr.out ∧
        ∀ v ∈ Borrow.NoAlias.visitIterate lr.visitStep lr.step (lr.upper - loVal) loVal st.tick,
          VisitOk .w64 lr.run.core v) :
    let s₁ : Flat.State 64 :=
      { fst₂' with frame := fst₂'.frame.set lr.code.bound (lr.code.hiOp.eval fst₂'.frame) }
    let s₂ : Flat.State 64 :=
      { s₁ with frame := s₁.frame.set lr.code.counter (lr.code.loOp.eval s₁.frame) }
    lr.Head loVal st.tick s₂ := by
  have gLo := grows_atomOperand' codeOk.lo
  have gHi := grows_atomOperand' codeOk.hi
  have hbc : lr.code.bound ≠ lr.code.counter := by simp [LoopCode.bound, LoopCode.counter]
  have hleBnd : lr.low.before.nextSlot ≤ lr.code.bound := by
    show _ ≤ lr.code.afterHi.nextSlot + 1
    have := gLo.slots
    have := gHi.slots
    omega
  let s₁ : Flat.State 64 :=
    { fst₂' with frame := fst₂'.frame.set lr.code.bound (lr.code.hiOp.eval fst₂'.frame) }
  have ofAll :
    OnlyFresh lr.low.before { lr.fst with cost := lr.fst.cost + 1 }
      { s₁ with frame := s₁.frame.set lr.code.counter (lr.code.loOp.eval s₁.frame) } :=
    ((hinv.freshLo.trans (hinv.freshHi.mono gLo.slots)).trans
          (OnlyFresh.set (fst := fst₂') hleBnd _)).trans
      (OnlyFresh.set (fst := s₁) (gLo.trans gHi).slots _)
  refine
    ⟨⟨ofAll.inv hinv.inv.tick, Keeps.tick.then ofAll.keeps, ?_, ?_⟩, hval.loSmall, hcore.1, hcore.2⟩
  · simp only [Flat.Frame.set, ↓reduceIte]
    exact
      ((hinv.freshHi.trans
                (OnlyFresh.set (n := lr.code.bound)
                  (by
                    show _ ≤ lr.code.afterHi.nextSlot + 1
                    have := gHi.slots
                    omega)
                  (lr.code.hiOp.eval fst₂'.frame))).operand
            (op := lr.code.loOp) fun k hk =>
            atomOperand_below (c :=
              ⟨lr.run, lr.low.scope, lr.low.before, st.tick,
                { lr.fst with cost := lr.fst.cost + 1 }⟩)
              hinv.inv.tick ⟨lr.lo, lr.code.loCode, k, lr.code.afterLo⟩
              (by simpa [hk] using codeOk.lo)).trans
        hval.loEq
  · simp only [Flat.Frame.set, hbc, ↓reduceIte]
    exact hval.hiEq

/-- Proof-only evaluated bounds and Core iteration premises for `loop_run_from_bounds`. -/
private structure LoopBoundsIn {pe ty lo hi limit body} {g : ExpCtx pe (.loop ty lo hi limit body)}
    (lc : LoopCtx g) (llo lhi : LabelTree) (l : Nat) : Prop where
  /-- `lo` evaluates to `l` in the first state -/
  lo₁ : lo.evalScalar .w64 g.st₁.cells ty = some l
  /-- `lo` evaluates to `l` in the second state -/
  lo₂ : lo.evalScalar .w64 g.st₂.cells ty = some l
  /-- `hi` evaluates to `lc.upper` in the first state -/
  hi₁ : hi.evalScalar .w64 g.st₁.cells ty = some lc.upper
  /-- `hi` evaluates to `lc.upper` in the second state -/
  hi₂ : hi.evalScalar .w64 g.st₂.cells ty = some lc.upper
  /-- `lo` label is public -/
  pubLo : atomLabel g.cells lo = .ok llo ∧ llo.isSecret = false
  /-- `hi` label is public -/
  pubHi : atomLabel g.cells hi = .ok lhi ∧ lhi.isSecret = false
  /-- `lo` fits in 64 bits -/
  loSmall : l < 2 ^ 64
  /-- iteration count fits within `limit` -/
  within : lc.upper - l ≤ limit
  /-- first Core `Exp.iterate` produces `g.out₁` -/
  iter₁ :
    Exp.iterate (fun i s => Option.map Outcome.pop (body.eval pe.run₁.core (s.push (.scalar ty i))))
        (lc.upper - l) l g.st₁.tick =
      some g.out₁
  /-- second Core `Exp.iterate` produces `g.out₂` -/
  iter₂ :
    Exp.iterate (fun i s => Option.map Outcome.pop (body.eval pe.run₂.core (s.push (.scalar ty i))))
        (lc.upper - l) l g.st₂.tick =
      some g.out₂

/-- Lowering the `lo`/`hi` bounds, initializing `bound`/`counter`, and running `loop_iter_sameLeak`. -/
private theorem loop_run_from_bounds {pe ty lo hi limit body llo lhi l}
    {g : ExpCtx pe (.loop ty lo hi limit body)} (hg : g.Ok) (lc : LoopCtx g)
    (hb : LoopBoundsIn lc llo lhi l) : g.Goal := by
  obtain ⟨fstL₁, fstL₂, aLo⟩ :=
    atomOperand_pub_eq (req := ⟨lo, lc.c.loCode, lc.c.loOp, lc.c.afterLo, llo, ty, l⟩) hg.ct.tick
      ⟨lc.ok₁.code.lo, hb.pubLo.1, hb.pubLo.2, Atom.evalScalar_eval hb.lo₁⟩
  have ctLo := hg.ct.tick.ofFresh (grows_atomOperand' lc.ok₁.code.lo) aLo.fresh₁ aLo.fresh₂
  obtain ⟨fstH₁, fstH₂, aHi⟩ :=
    atomOperand_pub_eq (req := ⟨hi, lc.c.hiCode, lc.c.hiOp, lc.c.afterHi, lhi, ty, lc.upper⟩) ctLo
      ⟨lc.ok₁.code.hi, hb.pubHi.1, hb.pubHi.2, Atom.evalScalar_eval hb.hi₁⟩
  have hvMem :
    ∀ {run : Run .w64} {st : Core.State},
      run.core.width = .w64 →
        lo.evalScalar .w64 st.cells ty = some l →
        hi.evalScalar .w64 st.cells ty = some lc.upper →
        ∀
          x ∈
            Borrow.NoAlias.visitIterate
              (fun i s => Borrow.NoAlias.visits run.core body (s.push (.scalar ty i)))
              (fun i s => (body.eval run.core (s.push (.scalar ty i))).map Outcome.pop)
              (lc.upper - l) l st.tick,
          x ∈ Borrow.NoAlias.visits run.core (.loop ty lo hi limit body) st :=
    fun hw hlo hhi _ mx => by
    rw [Borrow.NoAlias.visits.eq_def]
    simp only [hw, hlo, hhi, hb.within, ↓reduceIte]
    exact List.mem_cons_of_mem _ mx
  have hsc := Scalar.word_of_ne .w64 lc.ok₁.notI32
  have head₁ :=
    loop_mkInit (lr := lc.lr₁) lc.ok₁.code ⟨hg.ct.inv₁, aLo.fresh₁, aHi.fresh₁⟩
      ⟨by
        have hw := aLo.word₁
        rwa [hsc] at hw, by
        have hw := aHi.word₁
        rwa [hsc] at hw, hb.loSmall⟩
      ⟨hb.iter₁, fun _ mx => hg.r₁.before.sound _ (hvMem hg.width₁ hb.lo₁ hb.hi₁ _ mx)⟩
  have head₂ :=
    loop_mkInit (lr := lc.lr₂) lc.ok₂.code ⟨hg.ct.inv₂, aLo.fresh₂, aHi.fresh₂⟩
      ⟨by
        have hw := aLo.word₂
        rwa [hsc] at hw, by
        have hw := aHi.word₂
        rwa [hsc] at hw, hb.loSmall⟩
      ⟨hb.iter₂, fun _ mx => hg.r₂.before.sound _ (hvMem hg.width₂ hb.lo₂ hb.hi₂ _ mx)⟩
  obtain ⟨href, slLoop⟩ :=
    loop_iter_sameLeak hg lc (lc.upper - l)
      ⟨rfl, head₁, head₂, hg.ct.rel.tick, hg.ct.tick.refAgree, fun _ mx =>
        hg.r₁.typed _ (hvMem hg.width₁ hb.lo₁ hb.hi₁ _ mx), fun _ mx =>
        hg.r₂.typed _ (hvMem hg.width₂ hb.lo₂ hb.hi₂ _ mx)⟩
  exact
    ⟨href, by
      rw [lc.ok₁.code.code]
      exact
        SameLeak.tick_seq
          (SameLeak.seq_normal aLo.step
            (SameLeak.seq_normal aHi.step (SameLeak.mov_seq (SameLeak.mov_seq slLoop.block))))⟩

/-- Extracting body borrow-checking evidence from a borrow-checked `.loop`. -/
private theorem loop_borrow_body {ctx loans liveAfter ty lo hi limit body}
    (hb : ∃ r, Borrow.borrowExp ctx loans liveAfter (.loop ty lo hi limit body) = .ok r) :
    ∃ xB,
      Borrow.borrowExp ((ctx.push (.scalar ty) .counter).withLoop true) loans
          (liveAfter ++ Borrow.usedLevels ctx (.loop ty lo hi limit body)) body =
        .ok xB := by
  obtain ⟨_, hb⟩ := hb
  obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨_, _, h2⟩ := exBind_ok h1
  obtain ⟨xB, hB, _⟩ := exBind_ok h2
  exact
    ⟨xB, by
      rw [Borrow.borrowExp_inLoop (ctx := ctx.push (.scalar ty) .counter)
          ⟨true, (ctx.push (.scalar ty) .counter).callable⟩]
      exact hB⟩

/-- Bounded loops `.loop ty lo hi limit body` preserve `RefAgree` and `SameLeak`. -/
private theorem loop_sameLeak {pe : PairEnv} {ty : Core.Scalar} {lo hi : Atom} {limit : Nat}
    {body : Exp} (ihBody : SameLeakHyp pe body) : SameLeakHyp pe (.loop ty lo hi limit body) :=
  fun g hg => by
  have hnw : ¬(g.low.scope.width.bytes < ty.bytes g.low.scope.width) := by
    rw [hg.ct.inv₁.scopeWidth]
    cases ty <;> decide
  obtain ⟨c, codeOk⟩ := loop_lowered_ok hnw hg.r₁.before.lowered
  have htl := typed_loop ⟨ty, lo, hi, limit, body⟩ hg.r₁.before.typed
  obtain ⟨tyBody, typedBody⟩ := htl.2.2
  have hborrow := loop_borrow_body hg.r₁.before.borrowed
  obtain ⟨llo, hllo, h1⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  obtain ⟨lhi, hlhi, h2⟩ := exBind_ok h1
  split at h2
  · simp [LabelCheck.refuse] at h2
  rename_i hns
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  obtain ⟨oB, hoB', _⟩ := exBind_ok h2
  have hoB := unbind_ok hoB'
  have ev₁ := hg.r₁.eval
  have ev₂ := hg.r₂.eval
  simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
  cases hlo₁ : lo.evalScalar .w64 g.st₁.cells ty <;> simp [hlo₁] at ev₁
  cases hhi₁ : hi.evalScalar .w64 g.st₁.cells ty <;> simp [hhi₁] at ev₁
  rename_i l h
  have hlo₂ : lo.evalScalar .w64 g.st₂.cells ty = some l := by
    rw [← Rel.atom_scalar (q := ⟨.w64, lo, llo⟩) hg.ct.rel ⟨hllo, hns.1⟩, hlo₁]
  have hhi₂ : hi.evalScalar .w64 g.st₂.cells ty = some h := by
    rw [← Rel.atom_scalar (q := ⟨.w64, hi, lhi⟩) hg.ct.rel ⟨hlhi, hns.2⟩, hhi₁]
  simp only [hlo₂, hhi₂] at ev₂
  have within : h - l ≤ limit := by
    have := ev₁.1
    omega
  have notI32 : ty ≠ .i32 := by rcases htl.2.1 with rfl | rfl <;> decide
  have cSize : ty.size .w64 = 2 ^ 64 := by rcases htl.2.1 with rfl | rfl <;> decide
  have hUpper : h < 2 ^ 64 := by
    simpa [cSize] using hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hhi₁)
  have hlSmall : l < 2 ^ 64 := by
    simpa [cSize] using hg.ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hlo₁)
  have mkRunOk :
    ∀ {rn st fst out},
      Before rn g.low g.chk (.loop ty lo hi limit body) st fst →
        LoopRun.Ok ⟨rn, g.low, g.chk, c, ty, lo, hi, limit, body, fst, out, h⟩ :=
    fun hb =>
    ⟨codeOk, Lower.Sim.expSim .w64 body, hb.fits, hb.workFits, ⟨tyBody, typedBody⟩, hborrow,
      hb.agrees, hb.callees.mono (by sites_within), hb.dest .unit htl.1, hb.inv.scopeWidth, notI32,
      cSize, hUpper⟩
  let lc : LoopCtx g :=
    ⟨c, h, tyBody, oB, mkRunOk hg.r₁.before, mkRunOk hg.r₂.before, ihBody, typedBody, hoB, by
      have hl := hg.hlow
      simp only [ctLowerOk, hoB, Bool.and_eq_true] at hl
      exact hl.1⟩
  exact
    loop_run_from_bounds hg lc
      ⟨hlo₁, hlo₂, hhi₁, hhi₂, ⟨hllo, hns.1⟩, ⟨hlhi, hns.2⟩, hlSmall, within, ev₁.2, by
        simpa only [within, ↓reduceIte] using ev₂⟩

/-! ## Calls and top-level dispatch -/

/-- Equal public traces before and after appending one event imply equal public events. -/
private theorem extern_world_eq {labels w₁ w₂ w₁' w₂' ev₁ ev₂}
    (hpre : publicTrace labels w₁ = publicTrace labels w₂)
    (hpost : publicTrace labels w₁' = publicTrace labels w₂') (ha₁ : w₁' = w₁ ++ [ev₁])
    (ha₂ : w₂' = w₂ ++ [ev₂]) : publicEvent labels ev₁ = publicEvent labels ev₂ := by
  subst ha₁ ha₂
  simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hpre hpost
  rw [hpre] at hpost
  exact (List.cons.inj (List.append_cancel_left hpost)).1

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
  | nil =>
    cases args with
    | nil =>
      simp [argLabels] at h
      subst h
      rfl
    | cons _ _ => simp [argLabels, LabelCheck.refuse] at h
  | cons _ _ ih =>
    cases args with
    | nil => simp [argLabels, LabelCheck.refuse] at h
    | cons _ _ =>
      obtain ⟨_, _, h1⟩ := exBind_ok (by simpa only [argLabels] using h)
      obtain ⟨_, hrest, rfl⟩ := by
        simpa only [except_bind_ok, pure, Except.pure, Except.ok.injEq] using h1
      simp [ih hrest]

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
              rw [Flat.Frame.setAll, hs k hk.2]
              simp [Flat.Frame.set, hk.1]⟩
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
    have hmem : d = .mem a o ∧ a' = a₂' := by
      cases d <;> simp [memDest, M.refuse_ok] at hm
      obtain ⟨hpair, ha⟩ := M.pure_ok.1 hm.1
      cases hpair
      exact ⟨rfl, ha⟩
    rcases hmem with ⟨rfl, rfl⟩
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
    have h3 := freshSlot_bind_ok (by simpa only [List.mapM_cons, List.mapM_nil] using h2.1)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (mPure_bind_ok h3)
    exact ⟨by simp [List.range_succ], by simp [Nat.add_assoc]⟩

/-- Lowering and evaluation data and proof bundle for a `.call callee sig args` expression.
This mixes data and proof evidence. -/
private structure CallExecCtx {pe callee sig args} (g : ExpCtx pe (.call callee sig args)) where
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
  /-- first post-writeback Core state -/
  st₁' : Core.State
  /-- second post-writeback Core state -/
  st₂' : Core.State
  /-- first evaluated Core argument values -/
  vals₁ : List Val
  /-- second evaluated Core argument values -/
  vals₂ : List Val
  /-- first passed Core argument values -/
  passed₁ : List Val
  /-- second passed Core argument values -/
  passed₂ : List Val
  /-- first Core call result -/
  rc₁ : CallResult
  /-- second Core call result -/
  rc₂ : CallResult
  /-- first Core outcome equals the call result and write-back state -/
  out₁Eq :
    g.out₁ =
      Outcome.value rc₁.result
        { st₁' with
          world := rc₁.world, steps := g.st₁.steps + 1 }
  /-- second Core outcome equals the call result and write-back state -/
  out₂Eq :
    g.out₂ =
      Outcome.value rc₂.result
        { st₂' with
          world := rc₂.world, steps := g.st₂.steps + 1 }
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
  /-- first Core argument evaluation -/
  evalArgs₁ : args.mapM (Atom.eval .w64 g.st₁.cells) = some vals₁
  /-- second Core argument evaluation -/
  evalArgs₂ : args.mapM (Atom.eval .w64 g.st₂.cells) = some vals₂
  /-- first Core `passArgs` -/
  passArgs₁ : g.st₁.passArgs sig.params vals₁ = some passed₁
  /-- second Core `passArgs` -/
  passArgs₂ : g.st₂.passArgs sig.params vals₂ = some passed₂
  /-- first Core callee execution -/
  call₁ : pe.run₁.core.call callee sig passed₁ g.st₁.world = some rc₁
  /-- second Core callee execution -/
  call₂ : pe.run₂.core.call callee sig passed₂ g.st₂.world = some rc₂
  /-- first Core `writeBack` -/
  wb₁ : g.st₁.writeBack sig.params vals₁ rc₁.finals = some st₁'
  /-- second Core `writeBack` -/
  wb₂ : g.st₂.writeBack sig.params vals₂ rc₂.finals = some st₂'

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
      obtain ⟨h2, _⟩ := M.pure_ok.1 (by simpa only [hds] using stmtOk)
      exact ⟨d, q.dstsGe d (by simp [hds]), h2.symm⟩
    | cons _ _ => exact (M.refuse_ok.1 (by simpa only [hds] using stmtOk)).elim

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
    | fn sym
    | externC sym =>
      obtain ⟨hstmt, _⟩ := M.pure_ok.1 q.stmtLow
      rw [← hstmt] at hn
      simp only [Flat.exec, Flat.execSimple] at hn
      cases he : ctx.env sym f.world ((q.hidden.words ++ q.words).map (·.eval f.frame)) f.mem with
      | none =>
        rw [he] at hn
        cases hn
      | some _ =>
        have fc := finishCall_normal_eq (by rwa [he] at hn)
        exact
          ⟨fc.dataAddr, fun k hk =>
            fc.slots k fun hm => by
              have := q.dstsGe k hm
              omega⟩
    | syscall number =>
      obtain ⟨d, hd, hsc⟩ := callStmt_syscall_dst q
      rw [hsc] at hn
      simp only [Flat.exec, Flat.execSimple] at hn
      cases he :
        ctx.syscalls.perform ctx.oracle f.world f.mem
          ((Flat.Operand.imm number :: q.words).map (·.eval f.frame)) with
      | none =>
        rw [he] at hn
        cases hn
      | some _ =>
        have fc := finishCall_normal_eq (by rwa [he] at hn)
        exact
          ⟨fc.dataAddr, fun k hk =>
            fc.slots k fun hm => by
              simp only [List.mem_singleton] at hm
              subst hm
              omega⟩

/-- Proof-only single-run Core call premises for `call_keepsRefs`. -/
private structure CallKeepsIn (pe : PairEnv) (callee : Callee) (sig : Sig) (args : List Atom)
    (o : Oracle) (st st' : Core.State) (vals passed : List Val) (rc : CallResult) : Prop where
  /-- Core argument evaluation -/
  evalArgs : args.mapM (Atom.eval .w64 st.cells) = some vals
  /-- Core `passArgs` -/
  passArgs : st.passArgs sig.params vals = some passed
  /-- Core callee execution -/
  call :
    ({ width := .w64, env := pe.env o, oracle := o } : Core.Ctx).call callee sig passed st.world =
      some rc
  /-- Core `writeBack` -/
  wb : st.writeBack sig.params vals rc.finals = some st'

/-- A Core call followed by write-back preserves every reference cell on one run. -/
private theorem call_keepsRefs {pe callee sig args o st st' vals passed rc}
    {g : ExpCtx pe (.call callee sig args)} (hg : g.Ok) (holds : LabelSound.Holds g.cells st)
    (hcall : CallKeepsIn pe callee sig args o st st' vals passed rc) :
    KeepsRefs g.cells st st' := by
  obtain ⟨value, hcl, _⟩ :=
    checkMode_call (ce := ⟨⟨pe.lctx₁.labels, g.retTree⟩, g.cells, none, false⟩) (hd :=
      ⟨callee, sig, args⟩) (ctCheck_implies_check' hg.hchk)
  obtain ⟨info, ok⟩ :=
    callLabel_ok (s := ⟨pe.lctx₁.labels, g.cells, false, callee, sig, args, value⟩) hcl
  have each :=
    holds.args (d := ⟨g.cells, st, .w64, sig.params, args, vals, info.argTrees⟩) hcall.evalArgs
      ok.argsOk
  have toLies :
    ∀ i (ty : Ty) (v : Val),
      sig.params[i]? = some ty →
        vals[i]? = some v →
        ty.isByRef = true → ∃ path tree, v.target = some path ∧ LiesIn g.cells path tree :=
    fun i ty v hty hv' e => by
    obtain ⟨res, argOk⟩ := each i ty v hty hv'
    obtain ⟨p, pts, lies⟩ := argOk.byRef e
    exact ⟨p, res.label, pts, lies⟩
  have passedFree :=
    holds.passArgs (d := ⟨sig.params, vals, passed⟩)
      (fun i ty v hty hv' =>
        ⟨fun e =>
          let ⟨p, t, pts, lies⟩ := toLies i ty v hty hv' e;
          ⟨⟨p, t⟩, pts, lies⟩,
          fun e => by
          obtain ⟨_, argOk⟩ := each i ty v hty hv'
          exact argOk.byVal e⟩)
      hcall.passArgs
  have hfinFree : ∀ f ∈ rc.finals, Borrow.NoAlias.refFree f = true := by
    cases callee with
    | fn sym => exact (hg.rctx.envOk.refFree sym _ _ _ rc passedFree hcall.call).2
    | externC _
    | syscall _ =>
      exact
        (Borrow.NoAlias.callExtern_refFree ⟨⟨.w64, pe.env o, o⟩, _, sig, passed, st.world⟩
            (by simpa only [Core.Ctx.call] using hcall.call)).2
  exact
    writeBack_keeps_refs holds
      (fun i ty v hty ex hv' => toLies i ty v hty hv' (isByRef_of_isExclusive ex)) hfinFree hcall.wb

/-- Proof-only single-run argument-preparation premises for `call_mkView`. -/
private structure CallViewIn {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (q : CallExecCtx g) (run : Run .w64) (st : Core.State) (fst fstA fstH : Flat.State 64)
    (vals passed : List Val) : Prop where
  /-- pre-call `Before` bundle -/
  before : Before run g.low g.chk (.call callee sig args) st fst
  /-- Core argument evaluation -/
  evalArgs : args.mapM (Atom.eval .w64 st.cells) = some vals
  /-- Core `passArgs` -/
  passArgs : st.passArgs sig.params vals = some passed
  /-- `q.argCode` reaches `fstA` -/
  reachArg : Reaches run.flat q.argCode { fst with cost := fst.cost + 1 } fstA
  /-- `q.hidden.code` reaches `fstH` -/
  reachHid : Reaches run.flat q.hidden.code fstA fstH

/-- After executing `argCode` and `hidden.code`, the Flat argument words represent `passed`. -/
private theorem call_mkView {run : Run .w64} {fst fstA fstH : Flat.State 64}
    {pe callee sig args st vals passed g} (hg : ExpCtx.Ok (pe := pe) (e := .call callee sig args) g)
    (q : CallExecCtx g) (hrun : CallViewIn q run st fst fstA fstH vals passed) :
    (argsView .w64 fstH.mem q.conv.params sig.params passed
          (Lower.paramWords q.conv
            ((q.hidden.words ++ q.words).map fun op => (op.eval fstH.frame).toNat))).represents =
      true := by
  obtain ⟨paramsOk, _⟩ := ofSig_parts q.convOk
  have gArgs :=
    grows_argsWords g.low.scope q.cCall q.conv.params args g.low.before (q.argCode, q.words) q.a₃
      q.argsLow
  have gHid :=
    grows_hiddenOf g.low.scope sig q.conv.result g.low.dest q.a₃ q.hidden q.a₄ q.hiddenLow
  have ⟨fstA', rA', freshA, belowA, holdsA⟩ :=
    argsWords_holds
      ⟨(hrun.before.start q.tyEq).inv, ⟨g.chk.ctx, hrun.before.agrees, q.argsChecked⟩,
        ⟨0, paramsOk⟩, hrun.evalArgs⟩
      q.argsLow
  have hfstA : fstA = fstA' := reaches_det rfl hrun.reachArg rA'
  have invA :=
    (freshA.inv (hrun.before.start q.tyEq).inv).realloc
      ((hrun.before.start q.tyEq).inv.allocated.grow gArgs)
  have hr2 := hrun.reachHid
  rw [hfstA] at hr2
  obtain ⟨freshH, hpw⟩ := hidden_onlyFresh hg.ct.inv₁.scopeWidth q.hiddenLow hr2
  have sound := (hrun.before.sound _ (visits_self _ _ _)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, hrun.evalArgs] at sound
  have hwords :
    q.words.map (fun op => (op.eval fstH.frame).toNat) =
      q.words.map (fun op => (op.eval fstA'.frame).toNat) :=
    List.map_congr_left fun op hop => congrArg BitVec.toNat (freshH.operand (belowA op hop))
  rw [← hwords] at holdsA
  obtain ⟨w', hp', hcv⟩ :=
    callView_holds (c := ⟨run, g.low.scope, q.a₄, st.tick, fstH⟩)
      ((freshH.inv invA).realloc (invA.allocated.grow gHid)) (call :=
      ⟨q.cCall, ⟨sig.params, .unit⟩, ⟨q.conv.params, .none⟩, vals,
        q.words.map fun op => (op.eval fstH.frame).toNat, []⟩)
      ⟨by
        simp [Convention.ofSig, paramsOk, ResultClass.ofTy, Ty.holdsRef, bind, Except.bind, pure,
          Except.pure],
        holdsA, by simp [HiddenWords], sound.2⟩
  obtain rfl : passed = w' := by
    have hp_eq : st.tick.passArgs sig.params vals = st.passArgs sig.params vals := by
      simpa [Core.State.tick, Core.State.addSteps] using
        Core.State.addSteps_passArgs (st := st) (d := 1) sig.params vals
    rw [hp_eq, hrun.passArgs] at hp'
    exact Option.some.inj hp'
  have hcv' := congrArg CallView.represents hcv
  simp only [callView, List.nil_append, Lower.paramWords, Bool.and_eq_true] at hcv'
  have hrep := hcv'.1
  have hpw' := hpw (q.words.map fun op => (op.eval fstH.frame).toNat)
  simpa only [List.map_append, hpw'] using hrep.1.2

/-- Proof-only world and argument-view premises for direct function calls. -/
private structure CallFnPre {pe sym sig args} {g : ExpCtx pe (.call (.fn sym) sig args)}
    (q : CallExecCtx g) (f₁ f₂ : Flat.State 64) : Prop where
  /-- first Flat world equals `g.st₁.world` -/
  world₁ : f₁.world = g.st₁.world
  /-- second Flat world equals `g.st₂.world` -/
  world₂ : f₂.world = g.st₂.world
  /-- first argument words represent `q.passed₁` -/
  view₁ :
    (argsView .w64 f₁.mem q.conv.params sig.params q.passed₁
          (Lower.paramWords q.conv
            ((q.hidden.words ++ q.words).map fun op => (op.eval f₁.frame).toNat))).represents =
      true
  /-- second argument words represent `q.passed₂` -/
  view₂ :
    (argsView .w64 f₂.mem q.conv.params sig.params q.passed₂
          (Lower.paramWords q.conv
            ((q.hidden.words ++ q.words).map fun op => (op.eval f₂.frame).toNat))).represents =
      true

/-- Callee Flat leakage equality for a direct Millipede function call. -/
private theorem callStmt_fn_calleeLeak {f₁ f₂ : Flat.State 64} {pe sym sig args}
    {g : ExpCtx pe (.call (.fn sym) sig args)} (hg : g.Ok) (q : CallExecCtx g)
    (hpre : CallFnPre q f₁ f₂) :
    pe.lctx₁.fnLeak sym f₁.world ((q.hidden.words ++ q.words).map (·.eval f₁.frame)) f₁.mem =
        pe.lctx₂.fnLeak sym f₂.world ((q.hidden.words ++ q.words).map (·.eval f₂.frame)) f₂.mem ∧
      pe.lctx₁.fnLeak sym f₁.world ((q.hidden.words ++ q.words).map (·.eval f₁.frame)) f₁.mem ≠
        none := by
  have t₁ := typed_of_coreEq hg.rctx.env₁ hg.r₁.typed _ (visits_self _ _ _)
  have t₂ := typed_of_coreEq hg.rctx.env₂ hg.r₂.typed _ (visits_self _ _ _)
  obtain ⟨_, hcl, _⟩ := exBind_ok (by simpa only [LabelCheck.ctCheck] using hg.hchk)
  simp only [callLabel] at hcl
  cases hown : pe.lctx₁.labels (.fn sym) with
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
      hg.rctx.fcallees.fns sym sig (by simp [Lower.callSites]) f₁.world f₂.world q.passed₁ q.passed₂
        ((q.hidden.words ++ q.words).map (·.eval f₁.frame))
        ((q.hidden.words ++ q.words).map (·.eval f₂.frame)) f₁.mem f₂.mem q.conv
        (own.paramTreesList.map (·.at inst)) own.slices q.convOk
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
        (hg.ct.rel.passed_agree (s :=
          ⟨.w64, .fn sym, sig, args, q.vals₁, q.vals₂, q.passed₁, q.passed₂, ls,
            own.paramTreesList.map (·.at inst)⟩)
          ⟨t₂, rfl, hls, hflows', q.evalArgs₁, q.evalArgs₂, q.passArgs₁, q.passArgs₂⟩)
        (ShapeAgree.congr (fun k => (LabelSound.slicesFit_iff hsfit k).symm)
          (hg.ct.rel.passed_shape (s :=
            ⟨.w64, .fn sym, sig, args, q.vals₁, q.vals₂, q.passed₁, q.passed₂, ls⟩)
            ⟨t₁, t₂, hls, q.evalArgs₁, q.evalArgs₂, q.passArgs₁, q.passArgs₂⟩))
        (by
          rw [hpre.world₁, hpre.world₂]
          exact hg.ct.rel.world)
        (by simpa [List.map_map, Function.comp_def] using hpre.view₁)
        (by simpa [List.map_map, Function.comp_def] using hpre.view₂)

/-- Direct Millipede function calls emit equal Flat leakage traces. -/
private theorem callStmt_sameLeak_fn {pe sym sig args f₁ f₂ f₁' f₂'}
    {g : ExpCtx pe (.call (.fn sym) sig args)} (hg : g.Ok) (q : CallExecCtx g)
    (hpre : CallFnPre q f₁ f₂)
    (hr : PairReaches pe.lctx₁.ctx pe.lctx₂.ctx q.callStmt f₁ f₂ f₁' f₂') :
    SameLeak pe.lctx₁ pe.lctx₂ q.callStmt f₁ f₂ := by
  have hfn := callStmt_fn_calleeLeak hg q hpre
  obtain ⟨hstmt, _⟩ := M.pure_ok.1 q.stmtLow
  obtain ⟨n₁, hf₁⟩ := hr.run₁
  obtain ⟨n₂, hf₂⟩ := hr.run₂
  rw [← hstmt] at hf₁ hf₂ ⊢
  cases n₁ with
  | zero => simp [Flat.exec] at hf₁
  | succ n₁ =>
    cases n₂ with
    | zero => simp [Flat.exec] at hf₂
    | succ n₂ =>
      simp only [Flat.exec, Flat.execSimple] at hf₁ hf₂
      cases he₁ :
        pe.lctx₁.ctx.env sym f₁.world ((q.hidden.words ++ q.words).map (·.eval f₁.frame))
          f₁.mem with
      | none =>
        rw [he₁] at hf₁
        cases hf₁
      | some out₁ =>
        cases he₂ :
          pe.lctx₂.ctx.env sym f₂.world ((q.hidden.words ++ q.words).map (·.eval f₂.frame))
            f₂.mem with
        | none =>
          rw [he₂] at hf₂
          cases hf₂
        | some out₂ =>
          have fc₁ := finishCall_normal_eq (by rwa [he₁] at hf₁)
          have fc₂ := finishCall_normal_eq (by rwa [he₂] at hf₂)
          cases hl₁ :
            pe.lctx₁.fnLeak sym f₁.world ((q.hidden.words ++ q.words).map (·.eval f₁.frame))
              f₁.mem with
          | none => exact absurd hl₁ hfn.2
          | some sub =>
            have hl₂ := hfn.1.symm.trans hl₁
            exact
              ⟨n₁ + 1, n₂ + 1, by
                simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, he₂, fc₁.len, fc₂.len, hl₁,
                  hl₂, ↓reduceIte, Bool.false_eq_true, Option.map_some],
                by
                simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, fc₁.len, hl₁, ↓reduceIte,
                  Bool.false_eq_true, Option.map_some, Option.isSome_some]⟩

/-- Proof-only premises for `callStmt_ext_step`. -/
private structure CallExtStepIn {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (q : CallExecCtx g) (dsts : List Nat) (f₁ f₂ f₁' f₂' : Flat.State 64)
    (r₁ r₂ : Option (CallOutcome 64)) : Prop where
  /-- ambient `ExpCtx.Ok` -/
  ok : g.Ok
  /-- callee is an extern C call or syscall -/
  isExt : (∃ sym, callee = .externC sym) ∨ ∃ num, callee = .syscall num
  /-- first `finishCall` succeeds -/
  fin₁ : Flat.finishCall f₁ dsts r₁ = .normal f₁'
  /-- second `finishCall` succeeds -/
  fin₂ : Flat.finishCall f₂ dsts r₂ = .normal f₂'
  /-- first post-call world matches `q.rc₁.world` -/
  world₁ : f₁'.world = q.rc₁.world
  /-- second post-call world matches `q.rc₂.world` -/
  world₂ : f₂'.world = q.rc₂.world

/-- Paired extern/syscall `finishCall` outcomes and public world events. This is a mix of data
(the call outcomes and appended world events) and proof-only evidence. -/
private structure CallExtStepOut (pe : PairEnv) (dsts : List Nat)
    (r₁ r₂ : Option (CallOutcome 64)) where
  /-- first call outcome -/
  out₁ : CallOutcome 64
  /-- second call outcome -/
  out₂ : CallOutcome 64
  /-- first optional outcome equals `some out₁` -/
  eq₁ : r₁ = some out₁
  /-- second optional outcome equals `some out₂` -/
  eq₂ : r₂ = some out₂
  /-- first outcome result count matches `dsts` -/
  len₁ : out₁.results.length = dsts.length
  /-- second outcome result count matches `dsts` -/
  len₂ : out₂.results.length = dsts.length
  /-- world event appended on the first run -/
  ev₁' : Event
  /-- world event appended on the second run -/
  ev₂' : Event
  /-- first reversed world starts with `ev₁'` -/
  head₁ : out₁.world.reverse.head? = some ev₁'
  /-- second reversed world starts with `ev₂'` -/
  head₂ : out₂.world.reverse.head? = some ev₂'
  /-- public projections of the appended world events coincide -/
  pubEq : publicEvent pe.lctx₂.labels ev₂' = publicEvent pe.lctx₁.labels ev₁'

/-- Unpacking paired `finishCall` results and public world events for extern C calls and syscalls. -/
private theorem callStmt_ext_step {pe callee sig args dsts} {f₁ f₂ f₁' f₂' : Flat.State 64}
    {r₁ r₂ : Option (CallOutcome 64)} {g : ExpCtx pe (.call callee sig args)} (q : CallExecCtx g)
    (h : CallExtStepIn q dsts f₁ f₂ f₁' f₂' r₁ r₂) : Nonempty (CallExtStepOut pe dsts r₁ r₂) := by
  cases r₁ with
  | none =>
    have hf := h.fin₁
    simp [Flat.finishCall] at hf
  | some out₁ =>
    cases r₂ with
    | none =>
      have hf := h.fin₂
      simp [Flat.finishCall] at hf
    | some out₂ =>
      have hg := h.ok
      have fc₁ := finishCall_normal_eq h.fin₁
      have fc₂ := finishCall_normal_eq h.fin₂
      have app₁ : ∃ ev', q.rc₁.world = g.st₁.world ++ [ev'] := by
        rcases h.isExt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact callExtern_world_append (by simpa [Core.Ctx.call] using q.call₁)
      have app₂ : ∃ ev', q.rc₂.world = g.st₂.world ++ [ev'] := by
        rcases h.isExt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact callExtern_world_append (by simpa [Core.Ctx.call] using q.call₂)
      obtain ⟨ev₁', hev₁⟩ := app₁
      obtain ⟨ev₂', hev₂⟩ := app₂
      have lkk :=
        hg.rctx.lock hg.hchk hg.ct.rel
          ⟨hg.r₁.typed, hg.r₂.typed, fun _ _ m => m, hg.r₁.eval, hg.r₂.eval⟩
      have hw_eq :=
        extern_world_eq hg.ct.rel.world
          (by simpa [q.out₁Eq, q.out₂Eq, Outcome.value] using lkk.rel.world) hev₁ hev₂
      exact
        ⟨⟨out₁, out₂, rfl, rfl, fc₁.len, fc₂.len, ev₁', ev₂', by
            simp [fc₁.world.symm.trans h.world₁, hev₁], by
            simp [fc₂.world.symm.trans h.world₂, hev₂], by rw [← hg.ct.hsl, hw_eq]⟩⟩

/-- Extern C calls and syscalls emit equal Flat leakage traces via `callStmt_ext_step`. -/
private theorem callStmt_sameLeak_ext {pe callee sig args f₁ f₂ f₁' f₂'}
    {g : ExpCtx pe (.call callee sig args)} (hg : g.Ok) (q : CallExecCtx g)
    (hext : (∃ sym, callee = .externC sym) ∨ ∃ num, callee = .syscall num)
    (hpost :
      f₁'.world = q.rc₁.world ∧
        f₂'.world = q.rc₂.world ∧ PairReaches pe.lctx₁.ctx pe.lctx₂.ctx q.callStmt f₁ f₂ f₁' f₂') :
    SameLeak pe.lctx₁ pe.lctx₂ q.callStmt f₁ f₂ := by
  obtain ⟨n₁, hf₁⟩ := hpost.2.2.run₁
  obtain ⟨n₂, hf₂⟩ := hpost.2.2.run₂
  cases n₁ with
  | zero => simp [Flat.exec] at hf₁
  | succ n₁ =>
    cases n₂ with
    | zero => simp [Flat.exec] at hf₂
    | succ n₂ =>
      rcases hext with ⟨sym, rfl⟩ | ⟨num, rfl⟩
      · obtain ⟨hstmt, _⟩ := M.pure_ok.1 q.stmtLow
        rw [← hstmt] at hf₁ hf₂ ⊢
        simp only [Flat.exec, Flat.execSimple] at hf₁ hf₂
        obtain ⟨s⟩ := callStmt_ext_step q ⟨hg, .inl ⟨sym, rfl⟩, hf₁, hf₂, hpost.1, hpost.2.1⟩
        exact
          ⟨n₁ + 1, n₂ + 1, by
            simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, s.eq₁, s.eq₂, ↓reduceIte, s.head₁,
              s.head₂, s.pubEq]
            simp [s.len₁, s.len₂], by
            simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, s.eq₁, ↓reduceIte, s.head₁]
            simp [s.len₁]⟩
      · obtain ⟨d, _, hsc⟩ := callStmt_syscall_dst q
        rw [hsc] at hf₁ hf₂ ⊢
        simp only [Flat.exec, Flat.execSimple] at hf₁ hf₂
        obtain ⟨s⟩ := callStmt_ext_step q ⟨hg, .inr ⟨num, rfl⟩, hf₁, hf₂, hpost.1, hpost.2.1⟩
        exact
          ⟨n₁ + 1, n₂ + 1, by
            simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, s.eq₁, s.eq₂,
              show s.out₁.results.length = 1 from s.len₁,
              show s.out₂.results.length = 1 from s.len₂, ↓reduceIte, s.head₁, s.head₂, s.pubEq],
            by
            simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, s.eq₁,
              show s.out₁.results.length = 1 from s.len₁, ↓reduceIte, s.head₁, Option.isSome_some]⟩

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
  | hidden
    _ =>
    have hhd : q.hidden.dest = .none := by
      obtain ⟨_, _, ht⟩ := mBind_ok (by simpa only [hiddenOf, hcr] using hidOk)
      obtain ⟨_, _, hm⟩ := mBind_ok ht.2
      obtain ⟨_, _, hc⟩ := mBind_ok (freshSlot_bind_ok hm.2)
      obtain ⟨hh, _⟩ := M.pure_ok.1 hc.2
      rw [← hh]
    exact
      sho.safeCopyOut.weaken (fun k hk => ⟨hk, by simp [hhd, destWrites]⟩) (fun _ _ h' => h')
        fun _ h' => h'
  | none
  | words _ _ =>
    obtain ⟨hh, _⟩ := M.pure_ok.1 (by simpa [hiddenOf, hcr] using hidOk)
    rw [← hh]
    exact .skip

/-- Proof-only prefix safety and frame-agreement premises for `call_exec_body`. -/
private structure CallBodySafe {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (q : CallExecCtx g) (pubH : SlotSet) (fstH₁ fstH₂ : Flat.State 64) : Prop where
  /-- argument preparation is `SafeFlat` -/
  safeArgs : SafeFlat (.ofDest g.low.dest) q.argCode (.ofDest g.low.dest)
  /-- hidden-buffer setup satisfies `SafeHiddenOut` -/
  hiddenOut : SafeHiddenOut (.ofDest g.low.dest) pubH q.a₄ g.low.dest q.hidden
  /-- frames agree on `pubH` before the call -/
  agree : FrameAgree pubH fstH₁ fstH₂

/-- Proof-only reaching and world-equality premises for `call_exec_body`. -/
private structure CallBodyReach {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (q : CallExecCtx g) (fstA₁ fstA₂ fstH₁ fstH₂ fstEnd₁ fstEnd₂ : Flat.State 64) : Prop where
  /-- paired reaching for `q.argCode` -/
  reachArg :
    PairReaches pe.lctx₁.ctx pe.lctx₂.ctx q.argCode { g.fst₁ with cost := g.fst₁.cost + 1 }
      { g.fst₂ with cost := g.fst₂.cost + 1 } fstA₁ fstA₂
  /-- paired reaching for `q.hidden.code` -/
  reachHid : PairReaches pe.lctx₁.ctx pe.lctx₂.ctx q.hidden.code fstA₁ fstA₂ fstH₁ fstH₂
  /-- paired reaching for the call and post-call tail -/
  reachTail :
    PairReaches pe.lctx₁.ctx pe.lctx₂.ctx
      (seqs [q.callStmt, maskOf .w64 sig.result q.dsts, q.resultCode, q.hidden.copyOut]) fstH₁ fstH₂
      fstEnd₁ fstEnd₂
  /-- first final world equals `q.rc₁.world` -/
  world₁ : fstEnd₁.world = q.rc₁.world
  /-- second final world equals `q.rc₂.world` -/
  world₂ : fstEnd₂.world = q.rc₂.world

/-- Executing the call instruction and post-call `SafeFlat` tail emits equal leakage traces. -/
private theorem call_exec_body {pe callee sig args pubH fstA₁ fstA₂ fstH₁ fstH₂ fstEnd₁ fstEnd₂}
    {g : ExpCtx pe (.call callee sig args)} (hg : g.Ok) (q : CallExecCtx g)
    (hsafe : CallBodySafe q pubH fstH₁ fstH₂)
    (hreach : CallBodyReach q fstA₁ fstA₂ fstH₁ fstH₂ fstEnd₁ fstEnd₂) :
    SameLeak pe.lctx₁ pe.lctx₂
      (seqs [q.callStmt, maskOf .w64 sig.result q.dsts, q.resultCode, q.hidden.copyOut]) fstH₁
      fstH₂ := by
  have sfTail := call_exec_safeTail q hsafe.hiddenOut
  obtain ⟨fstC₁, rC₁, rTail₁⟩ := Reaches.seq_inv hreach.reachTail.run₁
  obtain ⟨fstC₂, rC₂, rTail₂⟩ := Reaches.seq_inv hreach.reachTail.run₂
  have hw₁ : fstC₁.world = q.rc₁.world :=
    (SafeFlat.reaches_world sfTail rTail₁).symm.trans hreach.world₁
  have hw₂ : fstC₂.world = q.rc₂.world :=
    (SafeFlat.reaches_world sfTail rTail₂).symm.trans hreach.world₂
  have slCall : SameLeak pe.lctx₁ pe.lctx₂ q.callStmt fstH₁ fstH₂ := by
    cases callee with
    | fn _ =>
      exact
        callStmt_sameLeak_fn hg q
          ⟨(SafeFlat.reaches_world hsafe.hiddenOut.safeCode hreach.reachHid.run₁).trans
              ((SafeFlat.reaches_world hsafe.safeArgs hreach.reachArg.run₁).trans
                hg.ct.inv₁.tick.world),
            (SafeFlat.reaches_world hsafe.hiddenOut.safeCode hreach.reachHid.run₂).trans
              ((SafeFlat.reaches_world hsafe.safeArgs hreach.reachArg.run₂).trans
                hg.ct.inv₂.tick.world),
            call_mkView hg q
              ⟨hg.r₁.before, q.evalArgs₁, q.passArgs₁, hg.ct.unreach₁ hreach.reachArg.run₁,
                hg.ct.unreach₁ hreach.reachHid.run₁⟩,
            call_mkView hg q
              ⟨hg.r₂.before, q.evalArgs₂, q.passArgs₂, hg.ct.unreach₂ hreach.reachArg.run₂,
                hg.ct.unreach₂ hreach.reachHid.run₂⟩⟩
          ⟨rC₁, rC₂⟩
    | externC _ => exact callStmt_sameLeak_ext hg q (.inl ⟨_, rfl⟩) ⟨hw₁, hw₂, ⟨rC₁, rC₂⟩⟩
    | syscall _ => exact callStmt_sameLeak_ext hg q (.inr ⟨_, rfl⟩) ⟨hw₁, hw₂, ⟨rC₁, rC₂⟩⟩
  obtain ⟨hda₁, hsl₁⟩ := callStmt_step_frame q rC₁
  obtain ⟨hda₂, hsl₂⟩ := callStmt_step_frame q rC₂
  have hagC : FrameAgree pubH fstC₁ fstC₂ :=
    ⟨hda₁.trans (hsafe.agree.1.trans hda₂.symm), fun k hk =>
      (hsl₁ k (hsafe.hiddenOut.bounded k hk)).trans
        ((hsafe.agree.2 k hk).trans (hsl₂ k (hsafe.hiddenOut.bounded k hk)).symm)⟩
  exact SameLeak.seq_normal ⟨rC₁, rC₂, slCall⟩ (CtTail.of_safeFlat sfTail hagC ⟨rTail₁, rTail₂⟩)

/-- Executing the 6-stage lowered call sequence once Core arguments, call, and write-back succeed
yields `g.Goal`. -/
private theorem call_exec_sameLeak {pe callee sig args} {g : ExpCtx pe (.call callee sig args)}
    (hg : g.Ok) (q : CallExecCtx g) : g.Goal := by
  have hsw := hg.ct.inv₁.scopeWidth
  obtain ⟨fuel₁, fin₁⟩ := hg.r₁.finish
  obtain ⟨fuel₂, fin₂⟩ := hg.r₂.finish
  dsimp only [ExpCtx.spec₁, ExpCtx.spec₂] at fin₁ fin₂
  rw [q.out₁Eq] at fin₁
  rw [q.out₂Eq] at fin₂
  obtain ⟨fstEnd₁, fn₁⟩ := finish_normal_inv fin₁
  obtain ⟨fstEnd₂, fn₂⟩ := finish_normal_inv fin₂
  have gArgs :=
    grows_argsWords g.low.scope q.cCall q.conv.params args g.low.before (q.argCode, q.words) q.a₃
      q.argsLow
  have sfArgs := safe_argsWords (pub := .ofDest g.low.dest) hsw hg.hd.bounded q.argsLow
  obtain ⟨pubH, sho⟩ :=
    safe_hiddenOf (pub := .ofDest g.low.dest)
      ⟨hsw, SlotSet.bounded_mono hg.hd.bounded gArgs.slots, fun _ _ hdp => by simp [hdp],
        fun x hdp => Nat.lt_of_lt_of_le (hg.hd.2 x hdp) gArgs.slots⟩
      q.hiddenLow
  refine
    ⟨by
      rw [q.out₁Eq, q.out₂Eq]
      simpa [RefAgree, Outcome.value] using
        hg.ct.refAgree.of_keepsRefs
          (call_keepsRefs hg hg.ct.rel.holds₁
            ⟨q.evalArgs₁, q.passArgs₁, by
              rw [← hg.rctx.env₁]
              exact q.call₁, q.wb₁⟩)
          (call_keepsRefs hg hg.ct.rel.holds₂
            ⟨q.evalArgs₂, q.passArgs₂, by
              rw [← hg.rctx.env₂]
              exact q.call₂, q.wb₂⟩),
      by
      rw [q.codeEq]
      exact
        CtTail.withTick
          (CtTail.seq_safe sfArgs (hg.hd.frameAgree hg.ct.dataAddrEq) fun _ _ rA hagA =>
            CtTail.seq_safe sho.safeCode hagA fun _ _ rH hagH hr =>
              call_exec_body hg q ⟨sfArgs, sho, hagH⟩ ⟨rA, rH, hr, fn₁.inv.world, fn₂.inv.world⟩)
          ⟨by
            rw [← q.codeEq]
            exact hg.ct.reach₁ ⟨fuel₁, fn₁.eq⟩, by
            rw [← q.codeEq]
            exact hg.ct.reach₂ ⟨fuel₂, fn₂.eq⟩⟩⟩

/-- Function, extern, and syscall invocations preserve `RefAgree` and `SameLeak`. -/
private theorem call_sameLeak {pe : PairEnv} {callee : Callee} {sig : Sig} {args : List Atom} :
    SameLeakHyp pe (.call callee sig args) := fun g hg => by
  obtain ⟨tyEq, checked⟩ := typed_call hg.r₁.before.typed
  obtain ⟨callCode, _, callOk⟩ :=
    mBind_ok (by simpa only [lowerExp_call] using hg.r₁.before.lowered)
  obtain ⟨codeEq, _⟩ := M.pure_ok.1 callOk.2
  have hcLow := callOk.1
  unfold Millipede.Lower.lowerCall at hcLow
  rw [hg.ct.inv₁.scopeWidth] at hcLow
  cases convOk : Convention.ofSig .w64 sig with
  | error _ => simp [convOk, M.bind_ok, M.refuse_ok] at hcLow
  | ok conv =>
    obtain ⟨_, _, hconv⟩ := mBind_ok (by simpa only [convOk] using hcLow)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hconv.1
    rcases mBind_ok hconv.2 with ⟨⟨argCode, words⟩, a₃, argsOk⟩
    obtain ⟨hidden, a₄, hidOk⟩ := mBind_ok argsOk.2
    obtain ⟨dsts, a₅, dstsM⟩ := mBind_ok hidOk.2
    obtain ⟨callStmt, a₆, stmtOk⟩ := mBind_ok dstsM.2
    obtain ⟨resultCode, a₇, resOk⟩ := mBind_ok stmtOk.2
    obtain ⟨callEq, _⟩ := M.pure_ok.1 resOk.2
    obtain ⟨dstsEq, a5Eq⟩ := freshSlots_range conv.resultWords dstsM.1
    have ev₁ := hg.r₁.eval
    have ev₂ := hg.r₂.eval
    simp only [Exp.eval, hg.width₁, hg.width₂] at ev₁ ev₂
    cases hv₁ : List.mapM (Atom.eval .w64 g.st₁.cells) args <;> simp [hv₁] at ev₁
    rename_i vals₁
    cases hv₂ : List.mapM (Atom.eval .w64 g.st₂.cells) args <;> simp [hv₂] at ev₂
    rename_i vals₂
    cases hp₁ : g.st₁.passArgs sig.params vals₁ <;> simp [hp₁] at ev₁
    rename_i passed₁
    cases hp₂ : g.st₂.passArgs sig.params vals₂ <;> simp [hp₂] at ev₂
    rename_i passed₂
    cases hc₁ : pe.run₁.core.call callee sig passed₁ g.st₁.world <;> simp [hc₁] at ev₁
    rename_i rc₁
    cases hc₂ : pe.run₂.core.call callee sig passed₂ g.st₂.world <;> simp [hc₂] at ev₂
    rename_i rc₂
    obtain ⟨st₁', hwb₁, hout₁⟩ := ev₁
    obtain ⟨st₂', hwb₂, hout₂⟩ := ev₂
    exact
      call_exec_sameLeak hg
        ⟨conv,
          match callee with
          | .externC _ => true
          | _ => false,
          argCode, callStmt, resultCode, words, hidden, dsts, a₃, a₄, a₅, a₆, st₁', st₂', vals₁,
          vals₂, passed₁, passed₂, rc₁, rc₂, hout₁.symm, hout₂.symm, tyEq, checked, convOk, by
          cases callee <;> exact argsOk.1, hidOk.1, fun d hm => by
          rw [dstsEq] at hm
          simp at hm
          omega, by
          rw [a5Eq]
          exact Nat.le_add_right _ _, stmtOk.1, ⟨a₇, resOk.1⟩, by rw [← codeEq, ← callEq], hv₁, hv₂,
          hp₁, hp₂, hc₁, hc₂, hwb₁, hwb₂⟩

mutual
/-- Structural induction establishes `SameLeakHyp pe e` for every Core expression `e`. -/
private theorem exp_sameLeak {pe : PairEnv} (e : Exp) : SameLeakHyp pe e := by
  cases e with
  | brk => exact safeFlat_leaf_sameLeak (.inl rfl)
  | cont => exact safeFlat_leaf_sameLeak (.inr (.inl rfl))
  | atom a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inl ⟨a, rfl⟩)))
  | ret a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inl ⟨a, rfl⟩))))
  | un op ty a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inr (.inl ⟨op, ty, a, rfl⟩)))))
  | len p => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inr (.inr (.inl ⟨p, rfl⟩))))))
  | mk ty args =>
    exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ty, args, rfl⟩)))))))
  | ctor ty tag pay =>
    exact
      safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ty, tag, pay, rfl⟩)))))))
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
