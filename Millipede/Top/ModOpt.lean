module

public import Millipede.Top.ModSrcI
public import Millipede.Opt.Lib

@[expose] public section

/-!
# The Core passes over one module

`ModSrcI.optimize lo m` optimises the module `m` before it is closed: its library of own functions
by `FLib.optimize`, and its root program, when it holds one, by inlining calls of the optimised
library and running the same local passes. An import is known only by its interface, so its calls
stay calls, and the module's exports, reference views and import stubs are unchanged.

## Theorem map

`ModSrcI.optimize_sem` and `ModSrcI.optimize_safe` say that the optimised module's own functions
have the source's meaning and are safe where the source's are, at every meaning of the imports,
from `FLib.optimize_sem` and `FLib.optimize_safe`. `ModSrcI.optimize_root` says that the optimised
root has the source root's events after every number of steps, from `LibOpt.term_denote`.
-/

namespace Millipede

open Opt

/-- The root program with each of its two terms optimised by `lo` over the library `L`. -/
def LibRootI.optimize (lo : LibOpt) {importSigs ownSigs : List FSig} (L : FLib importSigs ownSigs)
    (r : LibRootI ownSigs) : LibRootI ownSigs :=
  ⟨r.State, lo.term L r.init, lo.term L r.step⟩

/-- The optimised root runs as the source root under the meaning of the library. -/
theorem LibRootI.optimize_run (lo : LibOpt) {importSigs ownSigs : List FSig} (L : FLib importSigs ownSigs)
    (r : LibRootI ownSigs) (oracle : Oracle) (calleeSems : FEnv importSigs) :
    ∀ n, (r.optimize lo L).run oracle (L.sem oracle calleeSems) n = r.run oracle (L.sem oracle calleeSems) n
  | 0 => by simp only [LibRootI.run, LibRootI.optimize, LibOpt.term_denote]
  | n + 1 => by
    simp only [LibRootI.run]
    rw [LibRootI.optimize_run lo L r oracle calleeSems n]
    simp only [LibRootI.optimize, LibOpt.term_denote]

namespace ModSrcI

/-- The module with its own functions and its root optimised by `lo`. -/
def optimize (lo : LibOpt) (m : ModSrcI) : ModSrcI :=
  { m with own := m.own.optimize lo, root := m.root.map (LibRootI.optimize lo (m.own.optimize lo)) }

/-- The optimised module's own functions have the source's meaning, at every meaning of the
imports. -/
theorem optimize_sem (lo : LibOpt) (m : ModSrcI) (oracle : Oracle) (calleeSems : FEnv m.importSigs) :
    (m.optimize lo).own.sem oracle calleeSems = m.own.sem oracle calleeSems :=
  FLib.optimize_sem lo oracle calleeSems m.own

/-- The optimised module's own functions meet their obligations wherever the source's do, at every
meaning of the imports. -/
theorem optimize_safe (lo : LibOpt) (m : ModSrcI) (oracle : Oracle) (calleeSems : FEnv m.importSigs)
    (h : m.own.Safe oracle calleeSems) : (m.optimize lo).own.Safe oracle calleeSems :=
  FLib.optimize_safe lo oracle calleeSems m.own h

/-- The optimised module's root, when the source has one, has the source root's events after
every number of steps, at every meaning of the imports. -/
theorem optimize_root (lo : LibOpt) (m : ModSrcI) (r : LibRootI m.ownSigs) (h : m.root = some r) :
    ∃ r', (m.optimize lo).root = some r' ∧ ∀ oracle (calleeSems : FEnv m.importSigs) n,
      r'.events oracle ((m.optimize lo).own.sem oracle calleeSems) n = r.events oracle (m.own.sem oracle calleeSems) n := by
  refine ⟨r.optimize lo (m.own.optimize lo), by simp [optimize, h], fun oracle calleeSems n => ?_⟩
  simp only [LibRootI.events, optimize]
  rw [LibRootI.optimize_run, FLib.optimize_sem]

end ModSrcI

end Millipede
