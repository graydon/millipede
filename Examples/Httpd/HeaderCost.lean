module

public import Examples.Httpd.LineCost
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound, and cite the contracts of the
-- functions of Examples/Httpd/Bytes.lean without their bodies.
import all Examples.Httpd.Headers

@[expose] public section

/-!
# The cost of reading one header line

`hdrLineAt` reads a line with `hdrColon`, one more search, `hdrName`, and `hdrCl` or `hdrConn`.
Its searches pass each byte of the line at most twice, with ten more runs of their loops, and its
comparisons read each byte at most once, because `hdrName` reads only the name and `hdrConn` only
the value.
-/

namespace Httpd

open Millipede

/-- `decAt` makes no search and no comparison. -/
@[simp] theorem decAt_costSum (N : Nat) (hN : N < 2 ^ 32) (hb : Hb) :
    (decAt.exp N hN).costSum X64.costModel .nil hdrOv hb = (decAt.exp N hN).cost X64.costModel .nil hb :=
  Exp.costSum_ats_of_mentions _ _ _ _ _ (by simp [decAt.exp, Exp.mentions])

set_option maxHeartbeats 1000000 in
/-- `hdrCl` passes the value from `vp` to `hi` once, with four more runs of its searches' loops. -/
theorem hdrCl.costX64 (N : Nat) (hN : N < 2 ^ 32) (oracle : Oracle)
    (w : World) (s : Slots UInt8 N) (sl lo vp hi : UInt64) (hd : Hd)
    (h1 : vp.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hb : Hb) :
    ((hdrCl.exp N hN).exec oracle .nil X64.costModel .nil hb
        (.cons hd (.cons hi (.cons vp (.cons lo (.cons sl (.cons s .nil)))))) w).steps ≤
      (hdrCl.exp N hN).costSum X64.costModel .nil hdrOv hb + 1572 * (hi.toNat - vp.toNat + 4) := by
  have e1 : Cls.digit.ctor.build (Env.cons () Env.nil) = Cls.digit := rfl
  have e2 : Cls.ows.ctor.build (Env.cons () Env.nil) = Cls.ows := rfl
  cost_unfold [hdrCl.exp, scan.exp_denote, decAt.exp_denote, decAt_costSum, e1, e2, hdrOv]
  have s1 := scan_x64 N hN oracle .copy false .digit hi vp sl s w h1 h2 h3 h4 rfl
  generalize (scan N hN s sl vp hi .digit false).run.fst = d at *
  have s2 := scan_x64 N hN oracle .copy false .ows hi d sl s w s1.2.2 h2 h3 h4 rfl
  have := Exp.exec_steps_le (calleeSems := .nil) (calleeCosts := .nil) oracle X64.costModel (hb := .copy) (decAt.exp N hN)
    (.cons d (.cons vp (.cons sl (.cons s .nil)))) w
  cost_close

set_option maxHeartbeats 2000000 in
/-- `hdrLineAt` passes each byte of the line `[lo, hi)` at most twice in its searches and once in
its comparisons. -/
theorem hdrLineAt.costX64 (N : Nat) (hN : N < 2 ^ 32) (oracle : Oracle)
    (w : World) (s : Slots UInt8 N) (sl lo hi : UInt64) (hd : Hd)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : hi.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hb : Hb) :
    ((hdrLineAt.exp N hN).exec oracle .nil X64.costModel .nil hb
        (.cons hd (.cons hi (.cons lo (.cons sl (.cons s .nil))))) w).steps ≤
      (hdrLineAt.exp N hN).costSum X64.costModel .nil hdrOv hb +
        1572 * (2 * (hi.toNat - lo.toNat) + 10) + 1435 * (hi.toNat - lo.toNat) := by
  have e2 : Cls.ows.ctor.build (Env.cons () Env.nil) = Cls.ows := rfl
  cost_unfold [hdrLineAt.exp, scan.exp_denote, hdrColon.exp_denote, hdrName.exp_denote,
    hdrCl.exp_denote, hdrConn.exp_denote, e2, hdrOv]
  have hc := hdrColon.costX64 N hN oracle w s sl lo hi h1 h2 h3 h4
  have hres := hdrColon.res N hN s sl lo hi
  have pc := scan.post N hN s sl lo hi (.byte 58) true ⟨⟨h1, h2⟩, h3, h4⟩
  generalize (scan N hN s sl lo hi (.byte 58) true).run.fst = c at *
  generalize (hdrColon N hN s sl lo hi).run.fst = r at *
  have hlr : lo.toNat ≤ r.toNat ∧ r.toNat ≤ hi.toNat := by rcases hres with rfl | rfl <;> omega
  replace hres : r.toNat = hi.toNat ∨ r.toNat = c.toNat := by rcases hres with rfl | rfl <;> simp
  have s1 := fun (hlt : r.toNat < hi.toNat) => by
    have := scan_x64 N hN oracle .copy false .ows hi (r + 1) sl s w
      (by rw [toNat_add_one_of_lt hlt]; omega) h2 h3 h4 rfl
    rw [toNat_add_one_of_lt hlt] at this; exact this
  generalize (scan N hN s sl (r + 1) hi .ows false).run.fst = vp at *
  have hn := hdrName.costX64 N hN oracle w s sl lo r hlr.1 .copy
  have hcl := fun (hv : vp.toNat ≤ hi.toNat) => hdrCl.costX64 N hN oracle w s sl lo vp hi hd hv h2 h3 h4 .split
  have hcn := fun (hv : vp.toNat ≤ hi.toNat) => hdrConn.costX64 N hN oracle w s sl vp hi hd hv h2 h3 h4 .split
  simp only [hdrOv, ovAts] at *
  cost_close

end Httpd
