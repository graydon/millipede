module

public import Examples.Httpd.Headers
public import Millipede.Meta.Cost
public import Millipede.Target.X64.Select
meta import Millipede.Meta.Cost
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound, and of `scan` and `eqAt` to
-- compute their costs under `X64.κ`.
import all Examples.Httpd.Headers
import all Examples.Httpd.Bytes

@[expose] public section

/-!
# The cost of reading a header line

The functions that read a header line search its bytes with `scan` and compare names and words
with `eqAt`. Under `X64.κ` a search costs 196 steps and 1567 for each byte it passes, and a
comparison of `M` bytes costs 155 steps and 1435 for each byte. Each bound below charges a
function its static cost under `hdrOv`, the summary that charges every search and every comparison
only its fixed part, plus 1567 for each byte its searches pass and 1435 for each byte its
comparisons read. A comparison runs only when the bytes it compares are there, so the bytes it reads
are bytes of the line.

Each proof unfolds the term one construct at a time with `cost_unfold`, states the bounds of the
calls it makes and the facts about their results, and closes every path with `cost_close`.
-/

namespace Httpd

open Millipede

/-- A word below another does not wrap when 1 is added to it. -/
theorem toNat_add_one_of_lt {c hi : UInt64} (h : c.toNat < hi.toNat) : (c + 1).toNat = c.toNat + 1 := by
  have := hi.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

/-- A word plus another below a third does not wrap. -/
theorem toNat_add_of_le {a b c : UInt64} (h : a.toNat + b.toNat ≤ c.toNat) :
    (a + b).toNat = a.toNat + b.toNat := by
  have := c.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- Under `X64.κ` a search whose loop runs `m` times costs 196 steps and 1567 for each run. -/
theorem scanAt_x64 (m : Nat) : scanAt X64.κ m = 196 + 1567 * m := by
  have h0 : scanAt X64.κ 0 = 196 := by decide
  have h1 : scanAt X64.κ 1 = 1763 := by decide
  rw [scanAt_lin, h0, h1, Nat.mul_comm]

/-- A comparison's static cost does not depend on the capacity of the slice it reads. -/
theorem eqAt_cost_cap (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) :
    (eqAt.exp N hN M hM).cost X64.κ .nil .copy = (eqAt.exp 0 (by decide) M hM).cost X64.κ .nil .copy := (rfl)

/-- The summary that charges each search and each comparison its fixed part under `X64.κ`. -/
abbrev hdrOv : CostSummary := ovAts [("Httpd.scan", 196), ("Httpd.eqAt", 155)]

/-- Under `X64.κ` a search from `lo` that stops at `r` costs 196 steps and 1567 for each of
`r - lo + 2` runs of its loop, and `r` lies in `[lo, hi]`. -/
theorem scan_x64 (N : Nat) (hN : N < 2 ^ 32) (ω : Oracle) (hb : Hb) (want : Bool) (k : Cls)
    (hi lo sl : UInt64) (s : Slots UInt8 N) (w : World)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hhb : hb = .copy) :
    ((scan.exp N hN).exec ω .nil X64.κ .nil hb
        (.cons want (.cons k (.cons hi (.cons lo (.cons sl (.cons s .nil)))))) w).steps ≤
      196 + 1567 * ((scan N hN s sl lo hi k want).run.fst.toNat - lo.toNat + 2) ∧
    lo.toNat ≤ (scan N hN s sl lo hi k want).run.fst.toNat ∧
    (scan N hN s sl lo hi k want).run.fst.toNat ≤ hi.toNat := by
  subst hhb
  have p := scan.post N hN s sl lo hi k want ⟨⟨h1, h2⟩, h3, h4⟩
  have c := scan.cost N hN X64.κ ω w s sl lo hi k want ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [scan.exp_denote, scanAt_eq, scanAt_x64] at c
  exact ⟨c, p.1, p.2.1⟩

/-- `hdrColon` returns `hi` or the first colon from `lo`. -/
theorem hdrColon.res (N : Nat) (hN : N < 2 ^ 32) (s : Slots UInt8 N) (sl lo hi : UInt64) :
    (hdrColon N hN s sl lo hi).run.fst = hi ∨
      (hdrColon N hN s sl lo hi).run.fst = (scan N hN s sl lo hi (.byte 58) true).run.fst := by
  simp only [hdrColon]
  generalize (scan N hN s sl lo hi (.byte 58) true) = x
  simp only [Id.run_bind]
  split
  · simp
  simp only [bind, pure, Id.run]; split <;> simp <;> split <;> simp

set_option maxHeartbeats 1000000 in
/-- `hdrColon` passes the bytes from `lo` to the colon `c` twice and those after it once. -/
theorem hdrColon.costX64 (N : Nat) (hN : N < 2 ^ 32) (ω : Oracle) (w : World) (s : Slots UInt8 N)
    (sl lo hi : UInt64) (h1 : lo.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) :
    ((hdrColon.exp N hN).exec ω .nil X64.κ .nil .copy (.cons hi (.cons lo (.cons sl (.cons s .nil)))) w).steps ≤
      (hdrColon.exp N hN).costSum X64.κ .nil hdrOv .copy +
        1567 * ((scan N hN s sl lo hi (.byte 58) true).run.fst.toNat - lo.toNat + (hi.toNat - lo.toNat) + 5) := by
  have e1 : Cls.byte.ctor.build (Env.cons 58 Env.nil) = Cls.byte 58 := rfl
  have e2 : Cls.tchar.ctor.build (Env.cons () Env.nil) = Cls.tchar := rfl
  have e3 : Cls.fchar.ctor.build (Env.cons () Env.nil) = Cls.fchar := rfl
  cost_unfold [hdrColon.exp, scan.exp_denote, e1, e2, e3, hdrOv]
  have s1 := scan_x64 N hN ω .copy true (.byte 58) hi lo sl s w h1 h2 h3 h4 rfl
  generalize (scan N hN s sl lo hi (.byte 58) true).run.fst = c at *
  have s2 := scan_x64 N hN ω .copy false .tchar c lo sl s w s1.2.1 (by omega) h3 h4 rfl
  have s3 := fun (hc : c.toNat < hi.toNat) => by
    have := scan_x64 N hN ω .copy false .fchar hi (c + 1) sl s w
      (by rw [toNat_add_one_of_lt hc]; omega) h2 h3 h4 rfl
    rw [toNat_add_one_of_lt hc] at this; exact this
  cost_close

/-- Under `X64.κ` a comparison of `M` bytes costs 155 steps and 1435 for each byte. -/
theorem eqAt_steps_x64 (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) (ω : Oracle)
    (env : Env _) (w : World) (hc : (eqAt.exp 0 (by decide) M hM).cost X64.κ .nil .copy = 155 + 1435 * M) :
    ((eqAt.exp N hN M hM).exec ω .nil X64.κ .nil .copy env w).steps ≤ 155 + 1435 * M :=
  (eqAt_cost_cap N hN M hM ▸ hc) ▸ Exp.exec_steps_le ω X64.κ _ env w

set_option maxHeartbeats 1000000 in
/-- `hdrName` compares the name `[lo, c)` with at most one header name, of the name's length. -/
theorem hdrName.costX64 (N : Nat) (hN : N < 2 ^ 32) (ω : Oracle) (w : World) (s : Slots UInt8 N)
    (sl lo c : UInt64) (h1 : lo.toNat ≤ c.toNat) (hb : Hb) :
    ((hdrName.exp N hN).exec ω .nil X64.κ .nil hb (.cons c (.cons lo (.cons sl (.cons s .nil)))) w).steps ≤
      (hdrName.exp N hN).costSum X64.κ .nil hdrOv hb + 1435 * (c.toNat - lo.toNat) := by
  have hsub : (c - lo).toNat = c.toNat - lo.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
  cost_unfold [hdrName.exp, hdrOv, tHost.exp, tCLen.exp, tConn.exp]
  have q4 := fun env => eqAt_steps_x64 N hN 4 (by decide) ω env w (by decide)
  have q14 := fun env => eqAt_steps_x64 N hN 14 (by decide) ω env w (by decide)
  have q10 := fun env => eqAt_steps_x64 N hN 10 (by decide) ω env w (by decide)
  generalize c - lo = n at *
  (repeat' split) <;>
    (simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj, UInt64.reduceToNat] at * <;>
      grind [Exp.exec_steps_le])

set_option maxHeartbeats 1000000 in
/-- `wordAt` compares the word only when the value is at least as long, and then searches the
rest of the value. -/
theorem wordAt.costX64 (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) (ω : Oracle)
    (w : World) (s : Slots UInt8 N) (sl v hi : UInt64) (p : Slots UInt8 M) (pl : UInt64)
    (h1 : v.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hpl : pl.toNat = M)
    (hc : (eqAt.exp 0 (by decide) M hM).cost X64.κ .nil .copy = 155 + 1435 * M) :
    ((wordAt.exp N hN M hM).exec ω .nil X64.κ .nil .copy (.cons pl (.cons p (.cons hi (.cons v (.cons sl (.cons s .nil)))))) w).steps ≤
      (wordAt.exp N hN M hM).costSum X64.κ .nil hdrOv .copy +
        1435 * (hi.toNat - v.toNat) + 1567 * (hi.toNat - v.toNat + 2) := by
  have e1 : Cls.ows.ctor.build (Env.cons () Env.nil) = Cls.ows := rfl
  cost_unfold [wordAt.exp, scan.exp_denote, eqAt.exp_denote, e1, hdrOv]
  have hsub : (hi - v).toNat = hi.toNat - v.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
  have q := fun env => eqAt_steps_x64 N hN M hM ω env w hc
  have s1 := fun (hle : pl.toNat ≤ hi.toNat - v.toNat) => scan_x64 N hN ω .copy false .ows hi (v + pl) sl s w
    (by rw [toNat_add_of_le (c := hi) (by omega)]; omega) h2 h3 h4 rfl
  have hadd := fun (hle : pl.toNat ≤ hi.toNat - v.toNat) => toNat_add_of_le (a := v) (b := pl) (c := hi) (by omega)
  simp only [hsub] at *
  (repeat' split) <;>
    (simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at * <;> grind [Exp.exec_steps_le])

/-- The constant words make no search and no comparison. -/
@[simp] theorem tClose_costSum (hb : Hb) :
    tClose.exp.costSum X64.κ .nil hdrOv hb = tClose.exp.cost X64.κ .nil hb :=
  Exp.costSum_ats_of_mentions _ _ _ _ _ (by simp [Exp.mentions, tClose.exp])

@[simp] theorem tKeep_costSum (hb : Hb) :
    tKeep.exp.costSum X64.κ .nil hdrOv hb = tKeep.exp.cost X64.κ .nil hb :=
  Exp.costSum_ats_of_mentions _ _ _ _ _ (by simp [Exp.mentions, tKeep.exp])

@[simp] theorem lowerB_costSum (hb : Hb) :
    lowerB.exp.costSum X64.κ .nil hdrOv hb = lowerB.exp.cost X64.κ .nil hb :=
  Exp.costSum_ats_of_mentions _ _ _ _ _ (by simp [Exp.mentions, lowerB.exp])

set_option maxHeartbeats 1000000 in
/-- `hdrConn` compares the value with at most one word, the one its first byte starts. -/
theorem hdrConn.costX64 (N : Nat) (hN : N < 2 ^ 32) (ω : Oracle) (w : World) (s : Slots UInt8 N)
    (sl vp hi : UInt64) (hd : Hd) (h1 : vp.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hb : Hb) :
    ((hdrConn.exp N hN).exec ω .nil X64.κ .nil hb (.cons hd (.cons hi (.cons vp (.cons sl (.cons s .nil))))) w).steps ≤
      (hdrConn.exp N hN).costSum X64.κ .nil hdrOv hb +
        1435 * (hi.toNat - vp.toNat) + 1567 * (hi.toNat - vp.toNat + 2) := by
  cost_unfold [hdrConn.exp, tClose_costSum, tKeep_costSum, lowerB_costSum, tClose.exp_denote,
    tKeep.exp_denote, wordAt.exp_denote, hdrOv]
  have hw5 := fun w => wordAt.costX64 N hN 5 (by decide) ω w s sl vp hi
    (vview tClose.run (0 : UInt64).toNat (5 : UInt64).toNat) 5 h1 h2 h3 h4 rfl (by decide)
  have hw10 := fun w => wordAt.costX64 N hN 10 (by decide) ω w s sl vp hi
    (vview tKeep.run (0 : UInt64).toNat (10 : UInt64).toNat) 10 h1 h2 h3 h4 rfl (by decide)
  cost_close_grind

end Httpd
