module

public import Examples.Httpd.ParseCost
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound, and cite the contracts of the
-- functions of Examples/Httpd/Bytes.lean without their bodies.
import all Examples.Httpd.Headers

@[expose] public section

/-!
# The cost of `parseHeaders`

`parseHeaders` reads the header block with `hdrStep` in a loop. Each call of `hdrStep` either ends
the loop or reads a line of at least three bytes, its two bytes of CR LF and one more, and costs a
constant `lineA` and `lineB` for each byte of the line. A potential of `phK` steps for each byte
left in the block, with `phK` at least `lineB` and a third of the constant, therefore pays for
every iteration, and the loop's steps are at most the potential of its first state, which is
`phK` times the length of the block plus a constant.
-/

namespace Httpd

open Millipede

/-- The steps of `parseHeaders` outside its calls of `hdrStep`, with one iteration of its loop. -/
def phBase (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) : Nat :=
  ((parseHeaders.exp N hN).withCount 1).costSum costModel .nil (ovAt "Httpd.hdrStep" 0) .copy

/-- What `hdrStep` costs under `X64.costModel` besides 6151 steps for each byte of its line and CR
LF. -/
def lineA (N : Nat) (hN : N < 2 ^ 32) : Nat :=
  (hdrStep.exp N hN).costSum X64.costModel .nil hdrOv .split + 6562

/-- What `hdrStep` costs under `X64.costModel` for each byte of its line and CR LF: three passes of
a search and one of a comparison. -/
def lineB : Nat := 3 * 1572 + 1435

/-- The charge of `parseHeaders` under `X64.costModel` for each byte of the header block. -/
def phK (N : Nat) (hN : N < 2 ^ 32) : Nat :=
  lineB + (phBase N hN X64.costModel + lineA N hN + 2) / 3

/-- `ph_base h N hN costModel` adds `h : phBase N hN costModel = …`, the steps of `parseHeaders`
outside `hdrStep`, unfolded. -/
macro "ph_base" h:ident N:term:max hN:term:max costModel:term:max : tactic => `(tactic| (
    have $h : Httpd.phBase $N $hN $costModel = Httpd.phBase $N $hN $costModel := rfl
    conv at $h => rhs; simp only [Httpd.phBase, Httpd.parseHeaders.exp, Millipede.Exp.withCount,
      Millipede.Exp.costSum, Millipede.Exp.cost,
      Millipede.ovAt, Millipede.CostSummary.charge_at, Millipede.siteBase_instName, Option.getD_some, Option.getD_none, Millipede.Hb.of,
      Bool.not_true, Bool.not_false, List.isEmpty_nil, List.isEmpty_cons, ite_true, ite_false,
      Millipede.Hb.up_copy, Millipede.RArgs.cost, Millipede.Prim.cost, Millipede.RArgs.depth,
      Millipede.RArgs.refs, Millipede.RArgs.ownWords, Millipede.Place.depth, Nat.one_mul]
    simp only [Millipede.siteBase, String.reduceToList, Char.reduceBNe, Bool.and_self,
      List.takeWhile_cons_of_pos, List.takeWhile_nil, String.ofList_cons, String.reduceSingleton,
      String.ofList_nil, String.append_empty, String.reduceAppend, String.reduceEq, ite_true,
      ite_false, Option.getD_some, Option.getD_none] at $h:ident))

set_option maxRecDepth 20000 in
/-- `parseHeaders` costs at most `phK` steps for each byte of the header block and a constant. -/
theorem parseHeaders.costLe (N : Nat) (hN : N < 2 ^ 32) (oracle : Oracle)
    (w : World) (s : Slots UInt8 N) (sl p0 hb : UInt64)
    (h1 : p0.toNat ≤ hb.toNat) (h2 : hb.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) :
    ((parseHeaders.exp N hN).exec oracle .nil X64.costModel .nil .copy (.cons hb (.cons p0 (.cons sl (.cons s .nil)))) w).steps ≤
      2 * phBase N hN X64.costModel + lineA N hN + 2 * lineB +
        phK N hN * (hb.toNat - p0.toNat) := by
  unfold parseHeaders.exp
  apply Nat.le_trans
  · apply Exp.let_steps_le
    apply Exp.let_steps_le
    apply Exp.let_steps_le
    refine Exp.loop_steps_pot oracle X64.costModel _ _ _ _ _ _ _ _ _
      (fun (st : UInt64 × Hd × Bool × Unit) => if st.2.2.1 = false ∧ st.2.1.status = 0 ∧ st.1.toNat ≤ hb.toNat then
        phK N hN * (hb.toNat - st.1.toNat) + (phBase N hN X64.costModel + lineA N hN + 2 * lineB)
        else 0) ?_
    intro i st w hc
    obtain ⟨p, hd, done, u⟩ := st
    simp only [Exp.exec_val, Exp.exec_world] at hc ⊢
    simp only [Exp.denote, Atom.denote, Env.get, Args.denote, Prim.denote, Carry.set, Place.get,
      Env.set_here, Env.set_there, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
      ne_eq, UInt64.not_lt, UInt64.le_iff_toNat_le] at hc
    cases done
    case true => simp at hc
    simp only [decide_eq_false_iff_not, Decidable.not_not] at hc
    obtain ⟨hst, hph⟩ := hc
    have hst' : hd.status = 0 := hst
    cost_unfold [Exp.denote, Carry.set, Carry.get, Exp.cost]
    have hden := hdrStep.exp_denote N hN oracle w s sl p hb hd false
    generalize Exp.denote oracle .nil (hdrStep.exp N hN)
      (.cons false (.cons hd (.cons hb (.cons p (.cons sl (.cons s .nil)))))) w = R at hden ⊢
    have e1 : R.1.1 = (hdrStep N hN s sl p hb hd false).run.1 := by rw [hden]
    have e2 : R.1.2.1 = (hdrStep N hN s sl p hb hd false).run.2.1 := by rw [hden]
    have e3 : R.1.2.2.1 = (hdrStep N hN s sl p hb hd false).run.2.2.1 := by rw [hden]
    simp only [Flat.tupBuild_cons, Flat.tupBuild_nil, e1, e2, e3, hst', hph, and_self, ite_true]
    have hpost := hdrStep.post N hN s sl p hb hd false ⟨⟨hph, h2, hst', rfl⟩, h3, h4⟩
    have hres := hdrStep.res N hN s sl p hb hd false hph h2 h3 h4
    have hscan := scan.post N hN s sl p hb (.byte 13) true ⟨⟨hph, h2⟩, h3, h4⟩
    have hcost := hdrStep.costX64 N hN oracle w s sl p hb hd false hph h2 h3 h4 .split
    generalize (scan N hN s sl p hb (.byte 13) true).run.fst = i at *
    generalize (Exp.exec oracle .nil X64.costModel .nil Hb.split (hdrStep.exp N hN)
      (.cons false (.cons hd (.cons hb (.cons p (.cons sl (.cons s .nil)))))) w).steps = X at *
    have hX : X ≤ lineA N hN + lineB * (i.toNat - p.toNat + 2) := by
      have hA : lineA N hN = (hdrStep.exp N hN).costSum X64.costModel .nil hdrOv .split + 6562 := rfl
      have hB : lineB = 6151 := rfl
      rw [hA, hB]
      have key : ∀ K X m : Nat, X ≤ K + 1572 * (3 * m + 12) + 1435 * m → X ≤ K + 6562 + 6151 * (m + 2) := by
        intro K X m h; omega
      exact key _ X (i.toNat - p.toNat) hcost
    clear hcost e1 e2 e3 hden
    generalize (hdrStep N hN s sl p hb hd false).run = Q at *
    obtain ⟨r, dn', hd', u'⟩ := Q
    simp only at hpost hres ⊢
    ph_base hB N hN X64.costModel
    have hK : phK N hN = lineB + (phBase N hN X64.costModel + lineA N hN + 2) / 3 := rfl
    have hc3 : phBase N hN X64.costModel + lineA N hN ≤ 3 * ((phBase N hN X64.costModel + lineA N hN + 2) / 3) := by omega
    generalize (phBase N hN X64.costModel + lineA N hN + 2) / 3 = c at hK hc3
    have hrb := hpost.2.1
    rcases hres with hrp | ⟨hpi, hri⟩
    · subst hrp
      have hnot : ¬ (dn' = false ∧ hd'.status = 0 ∧ r.toNat ≤ hb.toNat) :=
        fun ⟨h1, h2, _⟩ => absurd ((hpost.2.2 0).2.2 h2 h1).1 (Nat.lt_irrefl _)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
      have := Nat.mul_le_mul_left (lineB) (show i.toNat - r.toNat ≤ hb.toNat - r.toNat by omega)
      have : phK N hN * (hb.toNat - r.toNat) = lineB * (hb.toNat - r.toNat) + c * (hb.toNat - r.toNat) := by
        rw [hK, Nat.add_mul]
      have : lineB * (i.toNat - r.toNat + 2) = lineB * (i.toNat - r.toNat) + lineB * 2 :=
        Nat.mul_add _ _ _
      omega
    · have : phK N hN * (hb.toNat - p.toNat) =
          phK N hN * (hb.toNat - r.toNat) + phK N hN * (i.toNat - p.toNat + 2) := by
        rw [← Nat.mul_add]; congr 1; omega
      have : phK N hN * (i.toNat - p.toNat + 2) =
          lineB * (i.toNat - p.toNat + 2) + c * (i.toNat - p.toNat + 2) := by rw [hK, Nat.add_mul]
      have := Nat.mul_le_mul_left c (show 3 ≤ i.toNat - p.toNat + 2 by omega)
      split <;> omega
  · simp only [Exp.denote, Atom.denote, Env.get, Carry.get, Hd.none.exp_denote, Exp.cost,
      Args.denote]
    ph_base hB N hN X64.costModel
    have hn : Hd.none.run.status = 0 := rfl
    have hc : Hd.none.exp.costSum X64.costModel .nil (ovAt "Httpd.hdrStep" 0) .copy = Hd.none.exp.cost X64.costModel .nil .copy :=
      Exp.costSum_at_of_mentions _ _ _ _ _ _ rfl
    simp only [hn, hc, h1, and_self, ite_true, Millipede.Hb.up_copy, Millipede.Prim.cost,
      Millipede.Place.depth] at hB ⊢
    omega

end Httpd
