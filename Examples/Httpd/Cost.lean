module

public import Examples.Httpd.Server
public import Millipede.Meta.Cost
public import Millipede.Top.Compile
public import Examples.Httpd.CostLib
meta import Examples.Httpd.Server
meta import Millipede.Meta.Cost
meta import Millipede.Top.Compile
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound.
import all Examples.Httpd.Bytes

@[expose] public section

/-!
# The cost of `scan` and the server's step bound

The static cost of a term charges each loop its full count, and `scan`'s loop runs over the
whole slice it is given, so each call of `scan` is charged for the slice's length whatever the
bounds `lo` and `hi`. The server's reactor step calls `scan` several times for each header line
inside a loop over up to 1024 lines, so its static bound charges about 1024 times 1024 iterations
of `scan` where a run makes at most a few per byte of the request.

`scan.costWithin` bounds the steps of a run of `scan` by the static cost of the same term with its
loop's count `hi - lo + 2`, for every cost model, and `scan.costFirst` by the count `r - lo + 2`,
where `r` is the index the search returns, which is `scan`'s cost contract. `scanAt κ m` is the
static cost of a search whose loop runs `m` times. The contracts of the functions that read the
header block charge each search by `scanAt`, which bounds a reactor step of the server by
100,000,000 steps under `X64.κ` (Examples/Httpd/StepCost.lean).
-/

namespace Httpd

open Millipede

/-- `scan` searches at most the bytes from `lo` to `hi`: a run takes at most the steps that the
static cost charges the same term with its loop's count `hi - lo + 2`, for every cost model. -/
theorem scan.costWithin (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle)
    (want : Bool) (k : Cls) (hi lo : UInt64) (rest : Env [Ty.u64, (⟨UInt8⟩ : Ty).view N]) (w : World)
    (h : lo.toNat ≤ hi.toNat) :
    ((scan.exp N hN).exec ω κ .copy (.cons want (.cons k (.cons hi (.cons lo rest)))) w).steps ≤
      ((scan.exp N hN).withCount (hi.toNat - lo.toNat + 2)).cost κ .copy := by
  unfold scan.exp
  simp only [Exp.withCount]
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.loop_steps_le_count _ _ _ _ _ _ _ _ _ _ _ _
    (fun i (st : Ty.unit.carrier × (Ty.tup [.bool, .u64]).carrier) => st.2.1 = false → i ≤ hi.toNat - lo.toNat) ?_ ?_ ?_
  · simp [Exp.denote]
  · intro i st w hP hc
    obtain ⟨u, d, r, uu⟩ := st
    cases d
    · simp only [forall_const] at hP
      by_cases ht : hi ≤ UInt64.ofNat i + lo
      · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, ht, Place.set]
      · intro _
        rw [UInt64.le_iff_toNat_le, Nat.not_le, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (a := i) (by have := hi.toNat_lt; omega),
          Nat.mod_eq_of_lt (by have := hi.toNat_lt; omega)] at ht
        omega
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote] at hc
  · intro i st w hP hm
    obtain ⟨u, d, r, uu⟩ := st
    cases d
    · simp at hP; omega
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote]

/-- `scan` stops at its result: a run takes at most the steps that the static cost charges the same
term with its loop's count `r - lo + 2`, where `r` is the first index from `lo` whose byte is in
the class, or `hi`. -/
theorem scan.costFirst (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle)
    (want : Bool) (k : Cls) (hi lo sl : UInt64) (s : Slots UInt8 N) (w : World)
    (h : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ sl.toNat) :
    ((scan.exp N hN).exec ω κ .copy
        (.cons want (.cons k (.cons hi (.cons lo (.cons sl (.cons s .nil)))))) w).steps ≤
      ((scan.exp N hN).withCount (firstFrom ((Format.Slots.bytes s sl.toNat).take hi.toNat)
        lo.toNat (fun c => inCls k c == want) - lo.toNat + 2)).cost κ .copy := by
  unfold scan.exp
  simp only [Exp.withCount]
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.loop_steps_le_count _ _ _ _ _ _ _ _ _ _ _ _
    (fun i (st : Ty.unit.carrier × (Ty.tup [.bool, .u64]).carrier) => st.2.1 = false →
      lo.toNat + i ≤ firstFrom ((Format.Slots.bytes s sl.toNat).take hi.toNat) lo.toNat
        (fun c => inCls k c == want)) ?_ ?_ ?_
  · intro _; exact le_firstFrom _ _ _
  · intro i st w hP hc
    obtain ⟨u, d, x, uu⟩ := st
    cases d
    · simp only [forall_const] at hP
      by_cases ht : hi ≤ UInt64.ofNat i + lo
      · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, ht, Place.set]
      · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, ht, Place.set]
        have hff := firstFrom_le (B := (Format.Slots.bytes s sl.toNat).take hi.toNat)
          (lo := lo.toNat) (p := fun c => inCls k c == want) (by simp; omega)
        simp only [List.length_take, Format.Slots.bytes_length] at hff
        have hlt : lo.toNat + i < hi.toNat := by
          rw [UInt64.le_iff_toNat_le, Nat.not_le, UInt64.toNat_add, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (a := i) (by have := hi.toNat_lt; omega),
            Nat.mod_eq_of_lt (by have := hi.toNat_lt; omega)] at ht
          omega
        have hidx : (UInt64.ofNat i + lo).toNat = lo.toNat + i :=
          idx_toNat (d := i) (hi := hi) (by omega)
        simp only [Atom.denote, Env.get, clsHas.exp_denote, Place.get, clsHas.post, hidx]
        cases hm : (inCls k ((s.cell (lo.toNat + i)).getD default) == want)
        · intro _
          refine Nat.lt_of_le_of_ne hP fun he => ?_
          have hlen : firstFrom ((Format.Slots.bytes s sl.toNat).take hi.toNat) lo.toNat
              (fun c => inCls k c == want) < ((Format.Slots.bytes s sl.toNat).take hi.toNat).length := by
            rw [← he]; simp only [List.length_take, Format.Slots.bytes_length, Nat.add_eq]; omega
          have := firstFrom_at hlen
          rw [← he] at this; simp only [Nat.add_eq] at this
          rw [List.getElem?_take_of_lt hlt, bytes_get (by omega)] at this
          rw [show (default : UInt8) = 0 from rfl] at hm
          rw [hm] at this; exact absurd this (by simp)
        · simp
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote] at hc
  · intro i st w hP hm
    obtain ⟨u, d, x, uu⟩ := st
    cases d
    · simp at hP; omega
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote]

/-- `scan`'s cost contract: a run searches the bytes from `lo` up to its result. -/
mp cost scan ≤ ((scan.exp N hN).withCount (result.1.toNat - lo.toNat + 2)).cost κ .copy := by
  intro N hN κ ω w s sl lo hi k want h
  have hp := scan.post N hN s sl lo hi k want (by simpa [scan.req] using h)
  simp only [scan.exp_denote]
  rw [← hp.2.2]
  exact scan.costFirst N hN κ ω want k hi lo sl s w (by simp [scan.req] at h; omega)

/-- The static cost of a search whose loop runs `m` times, which does not depend on the
capacity of the slice. -/
def scanAt (κ : CostModel) (m : Nat) : Nat := ((scan.exp 0 (by decide)).withCount m).cost κ .copy

theorem scanAt_eq (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (m : Nat) :
    ((scan.exp N hN).withCount m).cost κ .copy = scanAt κ m := (rfl)

theorem scanAt_mono (κ : CostModel) {a b : Nat} (h : a ≤ b) : scanAt κ a ≤ scanAt κ b :=
  Exp.withCount_cost_mono κ h .copy _

/-- A search charged as one whose loop runs `m` times. -/
abbrev scanOv (κ : CostModel) (m : Nat) : String → Option Nat := ovAt "Httpd.scan" (scanAt κ m)

/-- The steps of a search from `lo` to `hi` are at most those of one whose loop runs
`hi - lo + 2` times. -/
theorem scan_steps_le (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle) (hb : Hb)
    (want : Bool) (k : Cls) (hi lo sl : UInt64) (s : Slots UInt8 N) (w : World) {m : Nat}
    (h : lo.toNat ≤ hi.toNat) (hm : hi.toNat - lo.toNat + 2 ≤ m) (hhb : hb = .copy) :
    ((scan.exp N hN).exec ω κ hb
        (.cons want (.cons k (.cons hi (.cons lo (.cons sl (.cons s .nil)))))) w).steps ≤
      scanAt κ m := by
  subst hhb
  exact Nat.le_trans (scan.costWithin N hN κ ω want k hi lo _ w h)
    (by rw [scanAt_eq]; exact scanAt_mono κ hm)

/-! ## Checks

`scan` searches a slice of 64 bytes, none of which is a CR, for a CR from `lo` to `hi`, so its
loop runs from `lo` up to `hi`. The run stays within the contract, a contract with the count of
a search of one byte is too small for it, and the static cost charges the whole slice. -/

/-- 64 bytes `A`. -/
def costBuf : Slots UInt8 64 := Vector.replicate 64 (some 65)

/-- The steps of `scan` for a CR from `lo` to `hi` in `costBuf`, under `X64.κ`. -/
def scanSteps (lo hi : UInt64) : Nat :=
  ((scan.exp 64 (by decide)).exec ⟨fun _ _ => ⟨0, []⟩⟩ X64.κ .copy
    (.cons true (.cons (Cls.byte 13) (.cons hi (.cons lo (.cons 64 (.cons costBuf .nil)))))) World.init).steps

#guard scanSteps 3 40 ≤ scanAt X64.κ (40 - 3 + 2)
#guard !(scanSteps 3 40 ≤ scanAt X64.κ 2)
#guard 10 * scanAt X64.κ (5 - 3 + 2) < (scan.exp 64 (by decide)).cost X64.κ .copy

end Httpd
