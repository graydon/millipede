module

public import Millipede.Compile.LowerSimWindow

/-!
# Paths into cells in the simulation of lower

A Core path names a part of a cell's value, and `selAddr` finds where that part's bytes lie
inside the cell's bytes, which `Ty.encodeIn_set` of `Compile/LowerSimWindow.lean` shows.
`Inv.pathValue` puts this together for a path whose home `homeIn` finds: the Core state has a
value at the path, of the home's type, whose bytes memory holds at the home's address, which ends
below `2 ^ bits`.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Memory that holds a run of bytes holds each part of it at the part's offset. -/
theorem readBytes_part {mem : Memory} {addr : Nat} {pre part post : List UInt8}
    (h : mem.readBytes addr (pre ++ part ++ post).length = pre ++ part ++ post) :
    mem.readBytes (addr + pre.length) part.length = part := by
  simp only [List.length_append] at h
  rw [readBytes_add, readBytes_add] at h
  have l₁ := readBytes_length mem addr pre.length
  have l₂ := readBytes_length mem (addr + pre.length) part.length
  obtain ⟨h₁, -⟩ := List.append_inj h (by simp [l₁, l₂])
  exact (List.append_inj h₁ (by simp [l₁])).2

/-! ## Paths in a state -/

/-- The cell at a level of the store is the cell at the matching index, innermost first. -/
theorem cellAt_index {cells : List Cell} {level : Nat} {cell : Cell}
    (h : cellAt cells level = some cell) :
    level < cells.length ∧ cells[cells.length - 1 - level]? = some cell := by
  unfold cellAt at h
  split at h
  · exact ⟨by assumption, h⟩
  · simp at h

/-- The value of the cell at a level of a state is the value at the matching index. -/
theorem State.cellAt_index {st : Core.State} {level : Nat} (lt : level < st.cells.length) :
    st.cellAt level = st.cells[st.cells.length - 1 - level]? := by
  simp [State.cellAt, lt]

/-- A path whose home `homeIn` finds has a value in a state that `Inv` relates, of the home's
type, whose bytes memory holds at the home's address, and the home's bytes end below
`2 ^ bits`. The value is the part of the root cell's value at the path's selectors, which
`Ty.encodeIn_set` finds in the cell's bytes. -/
theorem Inv.pathValue {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home) :
    home.addr + home.ty.size width ≤ 2 ^ width.bits ∧ ∃ v, st.get path = some v ∧
      Holds width (homeIn run scope) fst ⟨home.ty, .mem home.addr, home.writable⟩ v := by
  unfold homeIn pathHome at h
  split at h
  · next ty addr writable hcell =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨found, hsel, rfl⟩ := h
    obtain ⟨lt, hidx⟩ := cellAt_index hcell
    have len := inv.cells.1
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, st.cells[st.cells.length - 1 - path.root]? = some v₀ :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have holds := inv.cells.2 _ _ _ (by rw [len]; exact hidx) hv₀
    simp only [Holds] at holds
    obtain ⟨bytes, enc, read⟩ := holds
    obtain ⟨part, partBytes, pre, post, get, penc, split, paddr, -⟩ :=
      Ty.encodeIn_set path.sel ty v₀ bytes addr found enc hsel
    have span := (inv.spans _ (List.mem_of_getElem? hidx) ⟨addr, ty.size width, writable⟩
      (by simp [Cell.span])).1
    have blen := Ty.encodeIn_length width _ ty v₀ bytes enc
    have plen := Ty.encodeIn_length width _ found.2 part partBytes penc
    have whole : pre.length + partBytes.length + post.length = bytes.length := by
      simp [split, Nat.add_assoc]
    refine ⟨show found.1 + found.2.size width ≤ _ by simp only at span; omega,
      part, ?_, partBytes, penc, ?_⟩
    · simp only [State.get, State.cellAt_index (show path.root < st.cells.length by omega), hv₀,
        get]
    · rw [← paddr]
      exact readBytes_part (split ▸ read)
  · simp at h

end Millipede.Lower.Sim
