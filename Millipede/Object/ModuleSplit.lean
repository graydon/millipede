module

public import Millipede.Top.Modules
public import Millipede.Object.ModuleBlocks
public import Millipede.Object.ModuleLink

@[expose] public section

/-!
# The split of a program into modules

The driver splits the lowered program into modules and checks, with `Mod.foldCheck`, that the
program the modules make together renumbers the linearized program. This file proves what that
check and the split give.

## Theorem map

- `Mod.foldCheck_spec` says that a passing check gives a renumbering of the linearized program into
  the program the modules make together, and that this program is well formed.
- `Mod.Run.noCCalls` says that no function of the modules' allocated code calls a C function.
-/

namespace Millipede

open Millipede.Mod

/-! ## The checks of the driver -/

/-- When the check of the modules' numbering passes, the linearized program renumbers into the
program the modules make together read backwards, under a numbering whose covered functions exist,
and that program is well formed. -/
theorem Mod.foldCheck_spec {l : Compile.Lowered} {Q : Lin.Prog} {origOf : String → String}
    (h : Mod.foldCheck l Q origOf = true) :
    ∃ renumbering cov, Lin.Renum Q (Lin.linearizeTab l.tab l.mainData) renumbering cov ∧
      (∀ j, cov j = true → j < Q.funs.length) ∧ Q.Wf := by
  simp only [Mod.foldCheck, Bool.and_eq_true] at h
  exact ⟨_, _, Lin.Renum.of_check h.1,
    fun j hj => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1,
    RegAlloc.wfCheck_sound h.2⟩

/-! ## The entry function of the modules -/

/-! ## The modules' allocated code -/

namespace Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- No function of the modules' allocated code calls a C function, since each module refuses
one. -/
theorem Run.noCCalls (R : Run T o srcs outs pss) : noCCalls (funsP srcs pss) = true := by
  simp only [funsP, renumber, Mod.noCCalls, List.all_eq_true, List.mem_flatMap, List.mem_map]
  rintro _ ⟨⟨⟨s, own⟩, ⟨_, at_⟩⟩, hmem, ⟨g, n⟩, hg, rfl⟩
  have hown : (s, own) ∈ srcs.zip (pss.map (·.p)) := (List.of_mem_zip hmem).1
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hown
  rw [List.getElem?_zip_eq_some] at hm
  obtain ⟨hs, hp⟩ := hm
  rw [List.getElem?_map] at hp
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨out, ho⟩ : ∃ out, outs[m]? = some out := by
    have : m < srcs.length := (List.getElem?_eq_some_iff.1 hs).1
    exact ⟨_, List.getElem?_eq_getElem (by rw [R.hOuts.length]; exact this)⟩
  have hc := (R.run m s out ps hs ho hps).noC
  simp only [Mod.noCCalls, List.all_eq_true] at hc
  have hgc := hc g (List.of_mem_zip hg).1
  simp only [Lin.Fn.renN] at hgc ⊢
  intro ins hins
  obtain ⟨ins₀, h₀, rfl⟩ := List.mem_map.1 hins
  have := hgc ins₀ h₀
  cases ins₀ <;> simp_all [Lin.Instr.ren, Lin.Instr.isCCall]

end Mod

end Millipede
