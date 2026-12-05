module

public import Millipede.Target.X64.SelectCall

@[expose] public section

/-!
# The entry and the end of a call from outside the program

A caller outside the program, such as C code, enters a function `g` of the selected program by the
standard call. `ExtEntry` describes the machine state at that entry: the program is loaded, `rip`
is at `g`'s symbol and `rsp` at the last word of a stack window of `N` words from `lo`, which holds
the return address. `ExtEnd` describes how the run of `g` ends, at the caller's return address with
the stack pointer where the caller left it, or halted.

The Lin run of `g` starts from `Conv.startOf` rooted at `g`, whose frame sits one word below the
return address, at word `extRootWord`. Its stack oracle is the one that the machine run from the
entry state reads off the program's own calls (`Sel.ownRun`).
-/

namespace Millipede.X64

open Sel

/-- A machine state at the entry of function `g`, called from outside the program, with the stack
window of `N` words from `lo` (evidence). The program is loaded and no page is both writable and
executable, `rip` is `g`'s address, `rsp` is at the last word of the window, which holds the return
address, the window is readable and writable below `2^47`, the program's own functions of positive
size lie at distinct addresses and every own function with code has positive size, and the world
has not halted. -/
structure ExtEntry (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N g : Nat) (m₀ : State) : Prop where
  /-- the selected program is loaded -/
  loaded : A.Loaded symTab m₀.mem
  /-- no page is both writable and executable -/
  wx : m₀.mem.WxorX
  /-- `rip` is at `g`'s symbol -/
  pc : symTab (fnSym g) = some m₀.regs.rip
  /-- `rsp` is at the window's last word, the return address -/
  sp : m₀.regs.gpr .rsp = wa lo (N - 1)
  /-- the window is readable and writable and ends below `2^47` -/
  region : Region m₀.mem lo N
  /-- own functions of positive size lie at distinct addresses -/
  distinct : Sel.OwnDistinct P A symTab
  /-- every own function with code has positive size -/
  sized : Sel.CodeSized P A
  /-- the world has not halted -/
  running : m₀.world.halted = false

/-- The Lin frame that machine state `t` holds in the locations of a frame at stack word `j`:
location `x < k + c` in its register and every other location in its stack word. -/
def frameAt (k c lo : Nat) (t : State) (j : Nat) : Flat.Frame := fun x =>
  if x < k + c then t.regs.gpr (loc k x) else word t.mem lo (j + x - (k + c))

/-- The stack word of the frame of function `g`, entered from outside the program with the return
address at the window's last word `N - 1`: the frame's `abiW` words end just below the word that
holds the caller's frame pointer, which lies just below the return address. -/
def extRootWord (k c : Nat) (P : Lin.Prog) (g N : Nat) : Nat := N - 2 - abiW k c (calleeFn P g)

/-- How a run of function `g` entered by an outside caller ends: in a halted world equal to Lin's,
or, with Lin back in `g`, at the caller's return address `ra` with the stack pointer at the top `N`
of the stack window, the world Lin returns with, `g`'s returned words in `rax`, `rdx` and on, the
caller's value `regs y` in each kept register `keptReg y`, the preserved registers and `rbp`, `ra`
still in the window's last word,
and Lin's heap in every byte outside the window. -/
def ExtEnd (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (lo N g : Nat)
    (ra : UInt64) (regs : Nat → UInt64) (s : Lin.State) (t : State) : Prop :=
  if s.world.halted then t.world = s.world else
    ∃ fn, s.fn = g ∧ P.funs[s.fn]? = some fn ∧ t.regs.rip = ra ∧ t.regs.gpr .rsp = wa lo N ∧
      t.world = s.world ∧
      (∀ i, i < fn.ret.length →
        t.regs.gpr ((abiOps k c mb).resR i) = (fn.ret.map (Flat.Operand.eval s.frame)).getD i 0) ∧
      (∀ y, y < maxK + 1 → t.regs.gpr (keptReg y) = regs y) ∧ word t.mem lo (N - 1) = ra ∧
      ∀ a, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) a → t.mem.bytes a = s.mem a

end Millipede.X64
