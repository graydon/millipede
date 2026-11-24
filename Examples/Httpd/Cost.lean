import Examples.Httpd.Server
import Millipede.Meta.Cost
import Millipede.Top.Compile

/-!
# The cost of `scan` and the server's step bound

The static cost of a term charges each loop its full count, and `scan`'s loop runs over the
whole slice it is given, so each call of `scan` is charged for the slice's length whatever the
bounds `lo` and `hi`. The server's reactor step calls `scan` several times for each header line
inside a loop over up to 1024 lines, so its static bound charges about 1024 times 1024 iterations
of `scan` where a run makes at most a few per byte of the request.

`scan.costWithin` bounds the steps of a run of `scan` by the static cost of the same term with its
loop's count `hi - lo + 2`, for every cost model. `httpd.stepBound.Statement` is the bound of
100,000,000 steps per reactor step of the server under `X64.κ` that the contracts of `scan` give
when the bytes that the scans of one step search are summed over the request.
`CompilePath.Statement` carries such a bound on the source's steps to the machine.
-/

namespace Httpd

open Millipede

/-- `scan` searches at most the bytes from `lo` to `hi`: a run takes at most the steps that the
static cost charges the same term with its loop's count `hi - lo + 2`, for every cost model. -/
theorem scan.costWithin (N : Nat) (hN : N < 2 ^ 64) (κ : CostModel) (ω : Oracle)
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

/-- `scan`'s cost contract: a run searches at most the bytes from `lo` to `hi`. -/
mp cost scan ≤ ((scan.exp N hN).withCount (hi.toNat - lo.toNat + 2)).cost κ .copy := by
  intro N hN κ ω w s sl lo hi k want h
  exact scan.costWithin N hN κ ω want k hi lo _ w (by simp [scan.req] at h; omega)

/-- The server's reactor steps each take at most 100,000,000 steps of the source semantics under
`X64.κ`, for every oracle. The static bound `httpd.stepCost` is 27,228,940,954. -/
def httpd.stepBound.Statement : Prop :=
  ∀ (ω : Oracle) (k : Nat), httpd.stepSteps ω X64.κ (k + 1) ≤ 100000000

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

/-- The static cost of `scan` with its loop's count `m`, under `X64.κ`. -/
def scanAt (m : Nat) : Nat := ((scan.exp 64 (by decide)).withCount m).cost X64.κ .copy

#guard scanSteps 3 40 ≤ scanAt (40 - 3 + 2)
#guard !(scanSteps 3 40 ≤ scanAt 2)
#guard 10 * scanAt (5 - 3 + 2) < (scan.exp 64 (by decide)).cost X64.κ .copy

end Httpd
