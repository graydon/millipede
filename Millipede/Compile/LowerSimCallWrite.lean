module

public import Millipede.Compile.LowerSimLet

/-!
# Writing the final values of a call back

A call's exclusive references and slices name places of the caller's cells, and the callee
leaves their final values' encodings at the places' homes. `Inv.writePath` shows once that
writing the bytes a new value's encoding differs by at the home of a place sets the place in
Core and keeps `Inv`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core
open Millipede.Borrow.NoAlias

/-- Writing, at the home of a place of a type without references that may be written, the bytes
by which a new value's encoding differs from the old value's sets the place in Core and keeps
`Inv`. The new encoding keeps the old one's bytes before and after the run written. -/
theorem Inv.writePath {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path}
    {addr : Nat} {ty : Ty} (home : homeIn run scope path = some ⟨addr, ty, true⟩)
    (noRef : Lower.Ty.holdsRef ty = false) {old v : Val} {pre mid mid' post : List UInt8}
    (get : st.get path = some old) (oldEnc : ty.encode width old = some (pre ++ mid ++ post))
    (newEnc : ty.encode width v = some (pre ++ mid' ++ post)) (same : mid'.length = mid.length) :
    ∃ st', st.set path v = some st' ∧
      Inv run scope alloc st' { fst with mem := fst.mem.writeBytes (addr + pre.length) mid' } := by
  unfold homeIn pathHome at home
  split at home
  · next ty₀ base writable hcell =>
    obtain ⟨found, hsel, hfound⟩ := Option.map_eq_some_iff.1 home
    obtain ⟨faddr, fty, rfl⟩ := PathHome.mk.inj hfound
    obtain ⟨cv, lt, cell, value, set⟩ := cell_of_cellAt inv hcell v
    obtain ⟨ob, oenc, oread⟩ := inv.cells.2 _ _ cv cell value
    obtain ⟨part, pb, pre₀, post₀, pget, penc, split, paddr, replace⟩ :=
      Ty.encodeIn_set path.sel ty₀ cv ob base found oenc hsel
    rw [fty] at penc replace
    simp only [Ty.encodeIn_eq width _ ty noRef] at penc replace
    have : part = old := by
      simp only [State.get, State.cellAt_index lt, value] at get; rw [pget] at get; cases get; rfl
    subst this
    rw [oldEnc] at penc; cases penc
    obtain ⟨new, nset, nenc⟩ := replace v _ newEnc
    have olen := Ty.encodeIn_length width _ ty₀ cv ob oenc
    have vFree : pointsBelow 0 v = true := Borrow.NoAlias.encode_refFree width ty v _ newEnc
    refine ⟨_, set _ nset, inv.update ⟨by omega, fun m _ _ => rfl, fun x ne => ?_, rfl, rfl,
      rfl, fun c' hc' => ?_, pointsBelow_set vFree (pointsDown_iff.1 inv.refsDown _ cv value) nset⟩⟩
    · -- a byte that changes lies in the place, inside the root cell
      have := writeBytes_changed ne
      have : (pre₀ ++ (pre ++ mid ++ post) ++ post₀).length = ty₀.size width := by
        rw [← split, olen]
      exact ⟨_, _, cell, rfl, rfl, by simp [Span.contains] at this ⊢; omega⟩
    · rw [cell] at hc'; cases hc'
      refine ⟨pre₀ ++ (pre ++ mid' ++ post) ++ post₀, nenc, ?_⟩
      have shift : addr + pre.length = base + (pre₀ ++ pre).length := by
        simp [← faddr, ← paddr]; omega
      have := readBytes_writeBytes_inside (mem := fst.mem) (pre := pre₀ ++ pre) (old := mid)
        (post := post ++ post₀) (by simpa [split] using oread) same
      simp only [shift]
      simpa using this
  · simp at home

end Millipede.Lower.Sim
