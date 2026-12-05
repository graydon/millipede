module

public import Millipede.Top.ModSrcI
public import Millipede.Opt.Lib

@[expose] public section

/-!
# The Core passes over one module

`ModSrcI.optimize lo m` optimises the module `m` before it is closed: its library of own functions
by `FLib.optimize`, and its root program, when it holds one, by inlining calls and running the same
local passes. A call is inlined exactly when its callee is an import that the module lists among
its inlined functions (`ModSrcI.inl`), with the body that the import's interface carries. Every
other call stays a call, and the module's exports and reference views are unchanged.

## Theorem map

`ModSrcI.optimize_sem` and `ModSrcI.optimize_safe` say that the optimised module's own functions
have the source's meaning and are safe where the source's are, at every meaning of the imports that
their inline bodies have, from `FLib.optimize_sem` and `FLib.optimize_safe`.
`ModSrcI.optimize_root` says that the optimised root has the source root's events after every
number of steps, from `LibOpt.term_denote` and `FLib.inlTable_means`.
-/

namespace Millipede

open Opt

/-- The root program with each of its two terms optimised by `lo` under the table `T`. -/
def LibRootI.optimize (lo : LibOpt) {ownSigs : List FSig} (T : InlTable ownSigs) (r : LibRootI ownSigs) :
    LibRootI ownSigs :=
  ⟨r.State, lo.term T r.init, lo.term T r.step⟩

/-- The optimised root runs as the source root under a meaning of the functions that the table's
bodies have. -/
theorem LibRootI.optimize_run (lo : LibOpt) {ownSigs : List FSig} (T : InlTable ownSigs) (r : LibRootI ownSigs)
    (oracle : Oracle) (calleeSems : FEnv ownSigs) (hT : InlTable.Means oracle T calleeSems) :
    ∀ n, (r.optimize lo T).run oracle calleeSems n = r.run oracle calleeSems n
  | 0 => by simp only [LibRootI.run, LibRootI.optimize, LibOpt.term_denote lo oracle calleeSems T hT]
  | n + 1 => by
    simp only [LibRootI.run]
    rw [LibRootI.optimize_run lo T r oracle calleeSems hT n]
    simp only [LibRootI.optimize, LibOpt.term_denote lo oracle calleeSems T hT]

namespace ModSrcI

/-- The inline bodies of the module's imports, each placed among the imports. -/
def importTable (m : ModSrcI) : InlTable m.importSigs := m.own.importTable (InlTable.ofList m.inl)

/-- The module with its own functions and its root optimised by `lo`. -/
def optimize (lo : LibOpt) (m : ModSrcI) : ModSrcI :=
  { m with own := m.own.optimize lo m.importTable,
           root := m.root.map (LibRootI.optimize lo ((m.own.optimize lo m.importTable).inlTable m.importTable)) }

/-- The optimised module's own functions have the source's meaning, at every meaning of the
imports that their inline bodies have. -/
theorem optimize_sem (lo : LibOpt) (m : ModSrcI) (oracle : Oracle) (calleeSems : FEnv m.importSigs)
    (hT : InlTable.Means oracle m.importTable calleeSems) :
    (m.optimize lo).own.sem oracle calleeSems = m.own.sem oracle calleeSems :=
  FLib.optimize_sem lo oracle calleeSems _ hT m.own

/-- The optimised module's own functions meet their obligations wherever the source's do, at every
meaning of the imports that their inline bodies have and under which they meet their obligations. -/
theorem optimize_safe (lo : LibOpt) (m : ModSrcI) (oracle : Oracle) (calleeSems : FEnv m.importSigs)
    (hT : InlTable.Means oracle m.importTable calleeSems) (hS : InlTable.Safe oracle m.importTable calleeSems)
    (h : m.own.Safe oracle calleeSems) : (m.optimize lo).own.Safe oracle calleeSems :=
  FLib.optimize_safe lo oracle calleeSems _ hT hS m.own h

/-- The optimised module's root, when the source has one, has the source root's events after
every number of steps, at every meaning of the imports that their inline bodies have. -/
theorem optimize_root (lo : LibOpt) (m : ModSrcI) (r : LibRootI m.ownSigs) (h : m.root = some r) :
    ∃ r', (m.optimize lo).root = some r' ∧ ∀ oracle (calleeSems : FEnv m.importSigs),
      InlTable.Means oracle m.importTable calleeSems → ∀ n,
      r'.events oracle ((m.optimize lo).own.sem oracle calleeSems) n = r.events oracle (m.own.sem oracle calleeSems) n := by
  refine ⟨r.optimize lo ((m.own.optimize lo m.importTable).inlTable m.importTable), by simp [optimize, h],
    fun oracle calleeSems hT n => ?_⟩
  simp only [LibRootI.events, optimize]
  rw [LibRootI.optimize_run _ _ _ oracle _ (FLib.inlTable_means oracle calleeSems _ hT _),
    FLib.optimize_sem lo oracle calleeSems _ hT m.own]

end ModSrcI

end Millipede
