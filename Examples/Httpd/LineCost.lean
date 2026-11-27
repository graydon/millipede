module

public import Examples.Httpd.Cost
meta import Examples.Httpd.Cost
-- The cost theorems read the bodies of the functions they bound.
import all Examples.Httpd.Bytes
import all Examples.Httpd.Headers

@[expose] public section

/-!
# The cost of reading a header line

Each function that reads a header line searches the bytes of the line with `scan`, so its cost
contract charges each search as one of the whole line. The bound has the form
`(f.exp).costOv κ (scanOv κ m) hb`, the static cost of `f` with every search charged as one whose
loop runs `m` times, where `m` is the length of the line plus 2. A caller charges a call of `f` the
same expression, so the walk of a caller cites the contract of a callee unchanged.

Each proof unfolds the term one construct at a time with `cost_unfold`, states what the contracts
of the callees and the facts about their results give, and closes every path with
`cost_close`.
-/

namespace Httpd

open Millipede

/-- A word below another does not wrap when 1 is added to it. -/
theorem toNat_add_one_of_lt {c hi : UInt64} (h : c.toNat < hi.toNat) : (c + 1).toNat = c.toNat + 1 := by
  have := hi.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

theorem hdrColon.costLe (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle) (w : World) (s : Slots UInt8 N) (sl lo hi : UInt64)
   (h : hdrColon.req N hN (.cons hi (.cons lo (.cons sl (.cons s .nil))))) :
   ((hdrColon.exp N hN).exec ω κ .copy (.cons hi (.cons lo (.cons sl (.cons s .nil)))) w).steps ≤
     (hdrColon.exp N hN).costOv κ (scanOv κ (hi.toNat - lo.toNat + 2)) .copy := by
  simp only [hdrColon.req, Env.get] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e1 : Cls.byte.ctor.build (Env.cons 58 Env.nil) = Cls.byte 58 := rfl
  have e2 : Cls.tchar.ctor.build (Env.cons () Env.nil) = Cls.tchar := rfl
  have e3 : Cls.fchar.ctor.build (Env.cons () Env.nil) = Cls.fchar := rfl
  cost_unfold [hdrColon.exp, scan.exp_denote, e1, e2, e3]
  have p1 := scan.post N hN s sl lo hi (.byte 58) true ⟨⟨h1, h2⟩, h3, h4⟩
  have s1 := scan_steps_le N hN κ ω .copy true (.byte 58) hi lo sl s w
    (m := hi.toNat - lo.toNat + 2) h1 (by omega) rfl
  generalize (scan N hN s sl lo hi (.byte 58) true).run.fst = c at *
  have s2 := scan_steps_le N hN κ ω .copy false .tchar c lo sl s w
    (m := hi.toNat - lo.toNat + 2) p1.1 (by omega) rfl
  have s3 := fun (hc : c.toNat < hi.toNat) => scan_steps_le N hN κ ω .copy false .fchar hi (c + 1) sl s w
    (m := hi.toNat - lo.toNat + 2) (by rw [toNat_add_one_of_lt hc]; omega)
    (by rw [toNat_add_one_of_lt hc]; omega) rfl
  cost_close

/-- A word plus another below a third does not wrap. -/
theorem toNat_add_of_le {a b c : UInt64} (h : a.toNat + b.toNat ≤ c.toNat) :
    (a + b).toNat = a.toNat + b.toNat := by
  have := c.toNat_lt
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- `eqAt` makes no search. -/
theorem eqAt_mentions (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) :
    (eqAt.exp N hN M hM).mentions "Httpd.scan" = false := by
  simp [eqAt.exp, Exp.mentions, siteBase, foldBy.exp, lowerB.exp]

/-- `eqAt` costs its static cost whatever a search is charged. -/
@[simp] theorem eqAt_costOv (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) (κ : CostModel)
    (c : Nat) (hb : Hb) :
    (eqAt.exp N hN M hM).costOv κ (ovAt "Httpd.scan" c) hb = (eqAt.exp N hN M hM).cost κ hb :=
  Exp.costOv_ovAt_of_mentions _ _ _ _ _ (eqAt_mentions N hN M hM)

/-- `wordAt` searches the bytes from `v` to `hi` once. -/
theorem wordAt.costLe (N : Nat) (hN : N < 2 ^ 32) (M : Nat) (hM : M < 2 ^ 32) (κ : CostModel) (ω : Oracle)
    (w : World) (s : Slots UInt8 N) (sl v hi : UInt64) (p : Slots UInt8 M) (pl : UInt64)
    (h1 : v.toNat ≤ hi.toNat) :
    ((wordAt.exp N hN M hM).exec ω κ .copy (.cons pl (.cons p (.cons hi (.cons v (.cons sl (.cons s .nil)))))) w).steps ≤
      (wordAt.exp N hN M hM).costOv κ (scanOv κ (hi.toNat - v.toNat + 2)) .copy := by
  have e1 : Cls.ows.ctor.build (Env.cons () Env.nil) = Cls.ows := rfl
  cost_unfold [wordAt.exp, scan.exp_denote, eqAt.exp_denote, eqAt_costOv, e1]
  have hsub : (hi - v).toNat = hi.toNat - v.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
  have s1 := fun (hc : pl.toNat ≤ hi.toNat - v.toNat) => scan_steps_le N hN κ ω .copy false .ows hi (v + pl) sl s w
    (m := hi.toNat - v.toNat + 2) (by rw [toNat_add_of_le (c := hi) (by omega)]; omega)
    (by rw [toNat_add_of_le (c := hi) (by omega)]; omega) rfl
  simp only [hsub] at *
  cost_close_grind

/-- The constant words make no search. -/
@[simp] theorem tClose_costOv (κ : CostModel) (c : Nat) (hb : Hb) :
    tClose.exp.costOv κ (ovAt "Httpd.scan" c) hb = tClose.exp.cost κ hb :=
  Exp.costOv_ovAt_of_mentions _ _ _ _ _ rfl

@[simp] theorem tKeep_costOv (κ : CostModel) (c : Nat) (hb : Hb) :
    tKeep.exp.costOv κ (ovAt "Httpd.scan" c) hb = tKeep.exp.cost κ hb :=
  Exp.costOv_ovAt_of_mentions _ _ _ _ _ rfl

/-- `hdrConn` searches the value from `vp` to `hi` at most twice. -/
theorem hdrConn.costLe (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle)
    (w : World) (s : Slots UInt8 N) (sl vp hi : UInt64) (hd : Hd) (h1 : vp.toNat ≤ hi.toNat) (hb : Hb) :
    ((hdrConn.exp N hN).exec ω κ hb (.cons hd (.cons hi (.cons vp (.cons sl (.cons s .nil))))) w).steps ≤
      (hdrConn.exp N hN).costOv κ (scanOv κ (hi.toNat - vp.toNat + 2)) hb := by
  cost_unfold [hdrConn.exp, tClose_costOv, tKeep_costOv, tClose.exp_denote, tKeep.exp_denote, wordAt.exp_denote]
  have hw5 := wordAt.costLe N hN 5 (by decide) κ ω w s sl vp hi
  have hw10 := wordAt.costLe N hN 10 (by decide) κ ω w s sl vp hi
  cost_close_grind

/-- `hdrColon`'s cost contract: three searches of the line. -/
mp cost hdrColon ≤ (hdrColon.exp N hN).costOv κ (scanOv κ (hi.toNat - lo.toNat + 2)) .copy := by
  intro N hN κ ω w s sl lo hi h
  exact hdrColon.costLe N hN κ ω w s sl lo hi h

/-- `wordAt`'s cost contract: one search from `v` to `hi`. -/
mp cost wordAt ≤ (wordAt.exp N hN M hM).costOv κ (scanOv κ (hi.toNat - v.toNat + 2)) .copy := by
  intro N hN M hM κ ω w s sl v hi p pl h
  exact wordAt.costLe N hN M hM κ ω w s sl v hi p pl (by simp [wordAt.req] at h; omega)

/-- `hdrConn`'s cost contract: two searches from `vp` to `hi`. -/
mp cost hdrConn ≤ (hdrConn.exp N hN).costOv κ (scanOv κ (hi.toNat - vp.toNat + 2)) .copy := by
  intro N hN κ ω w s sl vp hi hd h
  exact hdrConn.costLe N hN κ ω w s sl vp hi hd (by simp [hdrConn.req] at h; omega) .copy

end Httpd
