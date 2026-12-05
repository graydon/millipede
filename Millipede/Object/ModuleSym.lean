module

public import Millipede.Object.ModuleBudget

@[expose] public section

/-!
# Selection of a renamed function

A module selects its functions in its view, where function `g` is named `Sel.fnSym g` and the
constant buffer of the extern call at position `pc` of function `i` is named `Sel.dataSym i pc`.
Its object renames these names into the names of the linked program. The program the modules make
together selects the renamed copy of each function under its own numbers. When the two renamings
agree on the names the function refers to, the selected code of every instruction is the same after
renaming, on x64.
-/

namespace Millipede.Asm

/-- The reference with its symbol renamed by `f`. -/
def Ref.ren (f : String → String) : Ref → Ref
  | .label l => .label l
  | .sym s => .sym (f s)

end Millipede.Asm

namespace Millipede.X64

/-- The x64 symbolic instruction with its symbol renamed by `f`. -/
def SI.ren (f : String → String) : SI → SI
  | .op i => .op i
  | .jmp r => .jmp (r.ren f)
  | .jcc c r => .jcc c (r.ren f)
  | .call r => .call (r.ren f)
  | .lea d r => .lea d (r.ren f)

@[simp] theorem ops_ren (f : String → String) (l : List Instr) : (ops l).map (SI.ren f) = ops l := by
  simp [ops, SI.ren]

@[simp] theorem ren_comp_op (f : String → String) : SI.ren f ∘ SI.op = SI.op := rfl

@[simp] theorem memX_ren (f : String → String) (k c : Nat) (a : Flat.Operand)
    (off : UInt64) : (memX k c a off).map (SI.ren f) = memX k c a off := by
  unfold memX memAddrR; split <;> simp

end Millipede.X64

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {V P' : Lin.Prog} {lv lv' : LiveSets} {i i' : Nat} {renumbering : Nat → Nat} {fn : Lin.Fn}

set_option allowUnsafeReducibility true in
attribute [local reducible] X64.isa

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)

variable {A : Asm.Arch}

/-- The function `f` with every symbol renamed by `f`. -/
def renFn (ren : (String → String) → A.SInstr → A.SInstr) (symRen : String → String) (f : Asm.Fn A) :
    Asm.Fn A :=
  ⟨symRen f.name, f.entry.map (ren symRen), f.blocks.map (·.map (ren symRen))⟩

variable {D D' : Sel.Selector A} {V P' : Lin.Prog} {i i' : Nat} {renumbering : Nat → Nat} {fn fn' : Lin.Fn}
  {ren : (String → String) → A.SInstr → A.SInstr} {symRen symRen' : String → String}

end Millipede.Mod
