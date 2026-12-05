module

public import Millipede.Object.ModuleAlloc

@[expose] public section

/-!
# The live sets of the program the modules make together

`Live.compute` computes the live sets of a program one function after another, reading at a call
the live set at the callee's entry, which an earlier function has. A module computes the live sets
of its own functions the same way, reading the live set at an import's entry from the import's
signature. Renaming a function's calls changes nothing that the computation reads, when each
callee has under its new number the live set at its entry and the number of returned words it had,
so the live sets of the allocated program the modules make together are the modules' live sets,
which `Run.live` states.
-/

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {rl : Nat → Nat}

theorem liveOwn_size : ∀ (acc : LiveSets) (fs : List Lin.Fn),
    (liveOwn rl acc fs).size = acc.size + fs.length
  | _, [] => rfl
  | acc, fn :: fs => by simp only [liveOwn, liveOwn_size _ fs, Array.size_push, List.length_cons]; omega

theorem liveOwn_lt : ∀ (acc : LiveSets) (fs : List Lin.Fn) {i : Nat}, i < acc.size →
    (liveOwn rl acc fs)[i]? = acc[i]?
  | _, [], _, _ => rfl
  | acc, fn :: fs, i, h => by
    simp only [liveOwn]
    rw [liveOwn_lt _ fs (by simp; omega), Array.getElem?_push, ite_eq_right (by omega)]

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The functions of the allocated program the modules make together. -/
abbrev funsP (srcs : List Src) (pss : List Passes) : List Lin.Fn := (renumber srcs (pss.map (·.p))).1

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The live set at the entry of an import of a module is the one its signature records. -/
theorem PassFacts.live_import {sigs : Nat → Option Sig} {base : Nat} {own : List Lin.Fn}
    {ps : Passes} (F : PassFacts T o sigs base own ps) {g : Nat} {sg : Sig} (hb : g < base)
    (hsg : sigs g = some sg) : RegAlloc.liveAt ps.lv g 0 = sg.live := by
  rw [RegAlloc.liveAt, F.live, liveOf]
  simp only [Array.getD_eq_getD_getElem?]
  rw [liveOwn_lt _ _ (by simpa using hb)]
  simp [hb, hsg]

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

end Millipede.Mod
