module

public import Millipede.Object.ModuleAsm
public import Millipede.Target.X64.SelectCall
public import Millipede.Target.SelInit

@[expose] public section

/-!
# Renamed objects and the names of own functions

The objects of the modules are objects of the selected program the modules make together, renamed
into the names of the linked program. This module states how renaming acts on a selected x64
program: the identity renaming leaves it unchanged (`x64_ren_id`).
-/

namespace Millipede.Mod

open Sel (wa)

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
