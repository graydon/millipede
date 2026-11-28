module

public import Examples.Httpd.LineCost
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound, and cite the contracts of the
-- functions of Examples/Httpd/Bytes.lean without their bodies.
import all Examples.Httpd.Headers

@[expose] public section

/-!
# The cost of reading one header line

`hdrLineAt` reads a line with `hdrColon`, one more search and `hdrCl` or `hdrConn`, so its
contract charges at most six searches of the line. `decAt` and `hdrName` make no search and cost
their static costs.
-/

namespace Httpd

open Millipede

/-- `decAt` costs its static cost whatever a search is charged. -/
@[simp] theorem decAt_costSum (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (c : Nat) (hb : Hb) :
    (decAt.exp N hN).costSum κ .nil (ovAt "Httpd.scan" c) hb = (decAt.exp N hN).cost κ .nil hb :=
  Exp.costSum_at_of_mentions _ _ _ _ _ _ (by simp [decAt.exp, Exp.mentions])

/-- `hdrName` costs its static cost whatever a search is charged. -/
@[simp] theorem hdrName_costSum (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (c : Nat) (hb : Hb) :
    (hdrName.exp N hN).costSum κ .nil (ovAt "Httpd.scan" c) hb = (hdrName.exp N hN).cost κ .nil hb :=
  Exp.costSum_at_of_mentions _ _ _ _ _ _ (by
    simp only [hdrName.exp, Exp.mentions, siteBase, instName, tHost.exp, tCLen.exp, tConn.exp, eqAt_mentions]
    simp)

set_option maxHeartbeats 1000000 in
/-- `hdrCl` searches the value from `vp` to `hi` at most twice. -/
theorem hdrCl.costLe (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle)
    (w : World) (s : Slots UInt8 N) (sl lo vp hi : UInt64) (hd : Hd)
    (h1 : vp.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hb : Hb) :
    ((hdrCl.exp N hN).exec ω .nil κ .nil hb
        (.cons hd (.cons hi (.cons vp (.cons lo (.cons sl (.cons s .nil)))))) w).steps ≤
      (hdrCl.exp N hN).costSum κ .nil (scanOv κ (hi.toNat - vp.toNat + 2)) hb := by
  have e1 : Cls.digit.ctor.build (Env.cons () Env.nil) = Cls.digit := rfl
  have e2 : Cls.ows.ctor.build (Env.cons () Env.nil) = Cls.ows := rfl
  cost_unfold [hdrCl.exp, scan.exp_denote, decAt.exp_denote, decAt_costSum, e1, e2]
  have p1 := scan.post N hN s sl vp hi .digit false ⟨⟨h1, h2⟩, h3, h4⟩
  have s1 := scan_steps_le N hN κ ω .copy false .digit hi vp sl s w
    (m := hi.toNat - vp.toNat + 2) h1 (by omega) rfl
  generalize (scan N hN s sl vp hi .digit false).run.fst = d at *
  have s2 := scan_steps_le N hN κ ω .copy false .ows hi d sl s w
    (m := hi.toNat - vp.toNat + 2) p1.2.1 (by omega) rfl
  have := Exp.exec_steps_le (S := .nil) (C := .nil) ω κ (hb := .copy) (decAt.exp N hN) (.cons d (.cons vp (.cons sl (.cons s .nil)))) w
  cost_close

set_option maxHeartbeats 1000000 in
/-- `hdrLineAt` searches its line at most six times. -/
theorem hdrLineAt.costLe (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle)
    (w : World) (s : Slots UInt8 N) (sl lo hi : UInt64) (hd : Hd)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hb : Hb) :
    ((hdrLineAt.exp N hN).exec ω .nil κ .nil hb
        (.cons hd (.cons hi (.cons lo (.cons sl (.cons s .nil))))) w).steps ≤
      (hdrLineAt.exp N hN).costSum κ .nil (scanOv κ (hi.toNat - lo.toNat + 2)) hb := by
  have e2 : Cls.ows.ctor.build (Env.cons () Env.nil) = Cls.ows := rfl
  cost_unfold [hdrLineAt.exp, scan.exp_denote, hdrColon.exp_denote, hdrName.exp_denote,
    hdrCl.exp_denote, hdrConn.exp_denote, hdrName_costSum, e2]
  have hc := hdrColon.costLe N hN κ ω w s sl lo hi ⟨⟨h1, h2⟩, h3, h4⟩
  have p1 := hdrColon.post N hN s sl lo hi ⟨⟨h1, h2⟩, h3, h4⟩
  generalize (hdrColon N hN s sl lo hi).run.fst = c at *
  have hlc : lo.toNat ≤ c.toNat := by rcases p1 with ⟨rfl, -⟩ | ⟨h, -⟩ <;> omega
  have s1 := fun (hlt : c.toNat < hi.toNat) => scan_steps_le N hN κ ω .copy false .ows hi (c + 1) sl s w
    (m := hi.toNat - lo.toNat + 2) (by rw [toNat_add_one_of_lt hlt]; omega)
    (by rw [toNat_add_one_of_lt hlt]; omega) rfl
  have p2 : c.toNat < hi.toNat → lo.toNat ≤ (scan N hN s sl (c + 1) hi .ows false).run.fst.toNat ∧
      (scan N hN s sl (c + 1) hi .ows false).run.fst.toNat ≤ hi.toNat := fun hlt => by
    have := scan.post N hN s sl (c + 1) hi .ows false
      ⟨⟨by rw [toNat_add_one_of_lt hlt]; omega, h2⟩, h3, h4⟩
    rw [toNat_add_one_of_lt hlt] at this; omega
  generalize (scan N hN s sl (c + 1) hi .ows false).run.fst = vp at *
  have hcl := fun (hv : vp.toNat ≤ hi.toNat) (hl : lo.toNat ≤ vp.toNat) =>
    Nat.le_trans (hdrCl.costLe N hN κ ω w s sl lo vp hi hd hv h2 h3 h4 .split)
      (Exp.costSum_at_mono κ siteBase "Httpd.scan" (scanAt_mono κ (b := hi.toNat - lo.toNat + 2) (by omega)) .split _)
  have hcn := fun (hv : vp.toNat ≤ hi.toNat) (hl : lo.toNat ≤ vp.toNat) =>
    Nat.le_trans (hdrConn.costLe N hN κ ω w s sl vp hi hd hv .split)
      (Exp.costSum_at_mono κ siteBase "Httpd.scan" (scanAt_mono κ (b := hi.toNat - lo.toNat + 2) (by omega)) .split _)
  simp only [scanOv, ovAt] at *
  have := Exp.exec_steps_le (S := .nil) (C := .nil) ω κ (hb := .copy) (hdrName.exp N hN) (.cons c (.cons lo (.cons sl (.cons s .nil)))) w
  cost_close

/-- `hdrCl`'s cost contract: two searches from `vp` to `hi`. -/
mp cost hdrCl ≤ (hdrCl.exp N hN).costSum κ .nil (scanOv κ (hi.toNat - vp.toNat + 2)) .copy := by
  intro N hN κ ω w s sl lo vp hi hd h
  simp only [hdrCl.req, Env.get] at h
  exact hdrCl.costLe N hN κ ω w s sl lo vp hi hd h.1.2.1 h.1.2.2.1 h.2.1 h.2.2 .copy

/-- `hdrLineAt`'s cost contract: six searches of the line. -/
mp cost hdrLineAt ≤ (hdrLineAt.exp N hN).costSum κ .nil (scanOv κ (hi.toNat - lo.toNat + 2)) .copy := by
  intro N hN κ ω w s sl lo hi hd h
  simp only [hdrLineAt.req, Env.get] at h
  exact hdrLineAt.costLe N hN κ ω w s sl lo hi hd h.1.1 h.1.2.1 h.2.1 h.2.2 .copy

end Httpd
