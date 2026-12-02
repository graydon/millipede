module

public import Millipede.Object.ModuleAsm
public import Millipede.Target.X64.SelectCall
public import Millipede.Target.SelInit

@[expose] public section

/-!
# Renamed objects and the names of own functions

The objects of the modules are objects of the selected program the modules make together, renamed
into the names of the linked program. This module states how renaming acts on a selected x64
program: the identity renaming leaves it unchanged, and its own functions carry the distinct names
`fnSym i`, so their names stay distinct under the identity renaming (`ownNames_nodup`).
Object/ModuleStart uses both to give the start of a linked image.
-/

namespace Millipede.Mod

open Sel (wa)

/-- The own functions of a selection are named `fnSym i` for function `i`, in order. -/
theorem ownNames_eq {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog X64.arch}
    (hs : X64.select k c P mb = .ok A) :
    (A.funs.take P.funs.length).map (·.name) = (List.range P.funs.length).map Sel.fnSym := by
  obtain ⟨-, -, hlen, hk, -⟩ := Sel.select_spec (X64.select_ok hs)
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_map, List.length_take] at h1
  obtain ⟨f, hf, hsf⟩ := hk i _ (List.getElem?_eq_getElem (by simp at h2; exact h2))
  simp only [List.getElem_map, List.getElem_take, List.getElem_range]
  rw [(List.getElem_eq_iff _).2 hf, hsf.name]

/-- Distinct numbers name distinct functions. -/
theorem fnSym_inj {i j : Nat} (h : Sel.fnSym i = Sel.fnSym j) : i = j := by
  simp only [Sel.fnSym, String.append_right_inj] at h
  exact Nat.repr_injective h

/-- The own functions of a selection have distinct names, `fnSym i` for function `i`. -/
theorem ownNames_nodup {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog X64.arch}
    (hs : X64.select k c P mb = .ok A) : ((A.funs.take P.funs.length).map (id ∘ (·.name))).Nodup := by
  rw [show id ∘ (·.name) = fun f : Asm.Fn X64.arch => f.name from rfl, ownNames_eq hs]
  unfold List.Nodup; rw [List.pairwise_map]
  exact List.nodup_range.imp fun hne e => hne (fnSym_inj e)

/-- Renaming by the identity leaves a program unchanged when it leaves every instruction
unchanged. -/
theorem renP_id {A : Asm.Arch} {ren : (String → String) → A.SInstr → A.SInstr}
    (h : ∀ si, ren id si = si) (P : Asm.Prog A) : renP ren id P = P := by
  have h' : ren id = id := funext h
  have hf : renFn ren id = id := funext fun _ => by simp [renFn, h']
  simp [renP, hf]

theorem x64_ren_id (si : X64.SI) : X64.SI.ren id si = si := by
  cases si <;> (try rename_i r; cases r) <;> rfl

end Millipede.Mod
