module

public import Millipede.Link.SrcPass
public import Millipede.Link.SrcAlloc

@[expose] public section

/-!
# One call of an export through the passes after linearization

A module runs its linearized functions through the passes that end in register allocation, and its
contract is stated on the allocated view `Part.viewM`, where an export starts in a frame that holds
its argument words in their pinned locations (`ArgsAt`). The source proof runs the export in the
view before the passes `Part.viewPre`, where the export starts in the frame `abiFrame` of the same
words. Allocation moves the argument words of each call of an import to the locations of the
callee's entry map, so the imports of the allocated view are those of the view before the passes
moved to these locations (`Alloc.ImpsMoved`).

`Part.allocCall` proves that the passes keep one open call of a function: when the open call before
the passes ends and its calls of imports meet their preconditions, so does the open call in the
allocated view, with the same outcome and no later. It composes the open refinements of the four
passes, `OSim.idOps`, `Branch.osim`, `EntryCopy.osim` and `Alloc.osim`, whose checks on the views
come from `Part.viewAt_f1`, `Part.branch_check`, `Part.viewAt_q` and `Part.alloc_check`. The entry
copies run first at the allocated entry, and `agree_abiFrame` relates the two entry frames when
every pair of the function's entry map is a pin of the argument words.

Theorem map:
- `Part.retLen_viewAt`: an import returns as many words in every view before allocation.
- `Part.front_osim`: the identity operations and the branch pass are one open refinement whose
  relation holds at every pair of equal entries.
- `Part.allocCall`: the headline, from `Part.front_osim`, `EntryCopy.osim_entry`, `OSim.steps`
  through the allocation, `OSim.oreturns_pre`, `OSim.callsMeet_pre` and, in a halted world,
  `oreturns_halted`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

variable {costModel : CostModel} {D : UInt64}

/-- An import returns as many words in the view of any functions before allocation. -/
theorem Part.retLen_viewAt (P : Part) (M : Nat) (fs fs' : List Lin.Fn) {g : Nat} (hg : g < P.base) :
    RegAlloc.retLen (P.viewAt M fs) g = RegAlloc.retLen (P.viewAt M fs') g := by
  simp [RegAlloc.retLen, Part.viewAt, Mod.view_get, hg]

/-- The identity operations and the branch pass of a compiled module with a function of its own are
an open refinement of the view before the passes by the view after the branch pass, under any
imports, whose relation holds between the entries of any function in the same frame, heap and
world. -/
theorem Part.front_osim {P : Part} (hC : P.Compiled) (hne : P.s.lin ≠ []) (M : Nat) (I : ImpMap) :
    ∃ L : OSim costModel D (P.viewPre M) (P.viewAt M P.passes.qb) I I,
      ∀ g f h w, L.R (linEntry g f h w) (linEntry g f h w) := by
  -- the identity operations
  obtain ⟨L₁, e₁⟩ : ∃ L : OSim costModel D (P.viewAt M P.s.lin) (P.viewAt M P.passes.f1) I I,
      ∀ g f h w, L.R (linEntry g f h w) (linEntry g f h w) := by
    have e := Part.viewAt_f1 hC M
    cases hid : P.o.idOps <;> simp only [hid] at e <;> rw [e]
    · exact ⟨OSim.id _ _, fun _ _ _ _ => rfl⟩
    · exact ⟨OSim.idOps _ _, fun _ _ _ _ => rfl⟩
  -- the branch pass
  obtain ⟨L₂, e₂⟩ : ∃ L : OSim costModel D (P.viewAt M P.passes.f1) (P.viewAt M P.passes.qb) I I,
      ∀ g f h w, L.R (linEntry g f h w) (linEntry g f h w) := by
    cases hb : Mod.branchesOn P.o
    · rw [hC.facts.noBranch hb]; exact ⟨OSim.id _ _, fun _ _ _ _ => rfl⟩
    · have hc := RegAlloc.Branch.checked_of (P.branch_check hC hb hne M)
      exact ⟨Branch.osim hc I, fun g f h w => Branch.osim_entry hc g f h w⟩
  exact ⟨L₁.trans L₂, fun g f h w => ⟨_, e₁ g f h w, e₂ g f h w⟩⟩

/-- The allocation's check holds from the view after the entry copies, and the imports of the
view before the passes, moved to the allocation's entry maps, are moved for that view too. -/
theorem Part.allocMoved {P : Part} {M : Nat} {I I' : List Imp} (hC : P.Compiled) (hp : P.passes.p ≠ [])
    (hlen : I.length = P.base) (hI : Alloc.ImpsMoved (P.viewPre M) P.passes.maps I I') :
    RegAlloc.Checked (RegAlloc.EntryCopy.insert P.copiesAt [] (P.viewAt M P.passes.qb)) (P.viewM M)
        P.passes.maps ∧
      Alloc.ImpsMoved (RegAlloc.EntryCopy.insert P.copiesAt [] (P.viewAt M P.passes.qb)) P.passes.maps I I' := by
  let Vb := P.viewAt M P.passes.qb
  let Vq := RegAlloc.EntryCopy.insert P.copiesAt [] Vb
  refine ⟨RegAlloc.checked_of (by have hc := P.alloc_check hC hp M; rwa [Part.viewAt_q hC M] at hc),
    hI.none, fun g im hg => ?_⟩
  obtain ⟨im', h', hm⟩ := hI.some g im hg
  have hgb : g < P.base := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.1 (by simpa using hg)).1
  refine ⟨im', h', ?_⟩
  have hr : RegAlloc.retLen Vq g = RegAlloc.retLen (P.viewPre M) g := by
    rw [Part.viewPre_eq, ← P.retLen_viewAt M P.passes.qb P.s.lin hgb]
    simp [Vq, RegAlloc.retLen, RegAlloc.EntryCopy.funs_insert, RegAlloc.EntryCopy.fnWith]
    cases Vb.funs[g]? <;> rfl
  rw [hr]; exact hm

/-- The passes keep one open call of a function of a compiled module. Let the imports `I'` of the
allocated view be the imports `I` of the view before the passes moved to the allocation's entry
maps, and let every pair of the entry map of own function `j` pin one of the argument words `vs`,
the last of them the region base. When the open call of `j` before the passes, from the frame
`abiFrame vs`, ends and every call of an import that it makes meets the import's precondition, then
from every frame that holds `vs` in their pinned locations the open call of `j` in the allocated
view ends with the same outcome, after ticks worth no more, and every call of an import that it
makes meets the import's precondition too.

The proof composes the open refinements of the passes. In a running world the allocated entry
first runs the entry copies, without ticking or calling an import, to a state related to the entry
before the passes; the allocation's refinement carries that run, from the entry frames that
`agree_abiFrame` relates, to the allocated view. A halted world stops both calls at their entry. -/
theorem Part.allocCall {P : Part} {M : Nat} {I I' : List Imp} {j : Nat} {fn : Lin.Fn} {D : UInt64}
    {oracle : Oracle} {vs : List UInt64} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (hC : P.Compiled) (hfn : P.passes.p[j]? = some fn) (hlen : I.length = P.base)
    (hI : Alloc.ImpsMoved (P.viewPre M) P.passes.maps I I') (hvs : vs ≠ [])
    (hpin : ∀ p ∈ RegAlloc.mapOf P.passes.maps (P.base + j) 0, EntryPin P.k (vs.length - 1) p)
    (hret : OReturns Millipede.X64.costModel D (P.viewPre M) I oracle (P.base + j) (abiFrame vs) h w o clk)
    (hmeet : CallsMeet Millipede.X64.costModel D (P.viewPre M) I oracle
      (linEntry (P.base + j) (abiFrame vs) h w)) :
    ∀ f : Frame, ArgsAt P.k vs f →
      ∃ clk', clk' ≤ clk ∧
        OReturns Millipede.X64.costModel D (P.viewM M) I' oracle (P.base + j) f h w o clk' ∧
        CallsMeet Millipede.X64.costModel D (P.viewM M) I' oracle (linEntry (P.base + j) f h w) := by
  intro f hargs
  cases hw : w.halted
  case true =>
    obtain ⟨h₁, h₂⟩ := oreturns_halted (P' := P.viewM M) (I' := I') (g' := P.base + j) (f' := f) hw hret
    exact ⟨clk, Nat.le_refl _, h₁, h₂⟩
  -- the module has functions of its own
  have hp : P.passes.p ≠ [] := by rintro hp; rw [hp] at hfn; cases hfn
  have hlin : P.s.lin ≠ [] := by
    obtain ⟨-, -, hl, -, -⟩ := hC.facts.lengths
    rintro h0; rw [h0] at hl; exact hp (List.eq_nil_of_length_eq_zero hl)
  -- the view after the entry copies, and the allocation's check from it
  let Vb := P.viewAt M P.passes.qb
  let Vq := RegAlloc.EntryCopy.insert P.copiesAt [] Vb
  obtain ⟨hck, hI'⟩ := Part.allocMoved hC hp hlen hI
  obtain ⟨Lf, ef⟩ := Part.front_osim (costModel := Millipede.X64.costModel) (D := D) hC hlin M I
  let L₄ : OSim Millipede.X64.costModel D Vq (P.viewM M) I I' := Alloc.osim hck hI'
  let L := Lf.trans ((EntryCopy.osim P.copiesAt [] Vb I).trans L₄)
  -- the entry copies run first, then the allocation carries that run
  obtain ⟨t₁, hr₁, hq₁, hc₁, hR₁⟩ := EntryCopy.osim_entry (costModel := Millipede.X64.costModel) (D := D)
    (cp := P.copiesAt) (zs := []) (P := Vb) (I := I) (oracle := oracle) (P.base + j) (abiFrame vs) h w hw
    (by simp)
  have hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0) (abiFrame vs) f :=
    agree_abiFrame (q := vs.length - 1) (by have := List.length_pos_iff.2 hvs; omega) hpin hargs
  obtain ⟨t₂, n₂, hr₂, hq₂, hR₂, hc₂⟩ :=
    L₄.steps _ (Alloc.osim_entry (P := Vq) hA : L₄.R _ _) hr₁ hq₁
  have h₀ : L.R (linEntry (P.base + j) (abiFrame vs) h w) t₂ :=
    ⟨_, ef _ _ _ _, t₁, hR₁, hR₂⟩
  have hc₂' : t₂.clock = 0 := by simp only [linEntry] at hc₂; omega
  obtain ⟨clk', hle, hO⟩ := L.oreturns_pre hr₂ hc₂' h₀ hret hmeet
  exact ⟨clk', hle, hO, L.callsMeet_pre hr₂ hq₂ h₀ hret hmeet⟩

/-- The passes keep a run of a compiled module that may never end. Let the imports `I'` of the
allocated view be the imports `I` of the view before the passes moved to the allocation's entry
maps. When the open run of function `g` of the view before the passes, from frame `f`, is never
stuck and every call of an import that it makes meets the import's precondition, then the same
holds of the open run of `g` in the allocated view from every frame `f'` that agrees with `f` under
`g`'s entry map.

The proof carries the run through the passes one at a time with `OSim.forever`, which each pass's
progress index allows. The allocated entry first runs the entry copies, a quiet prefix
(`forever_of_prefix`), and a halted world stops every run at its entry (`forever_halted`). -/
theorem Part.passesForever {P : Part} {M : Nat} {I I' : List Imp} {g : Nat} {D : UInt64}
    {oracle : Oracle} {f f' : Frame} {h : Heap} {w : World}
    (hC : P.Compiled) (hp : P.passes.p ≠ []) (hlen : I.length = P.base)
    (hI : Alloc.ImpsMoved (P.viewPre M) P.passes.maps I I')
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) f f')
    (hrun : ∀ k, ∃ s, (osem Millipede.X64.costModel D (P.viewPre M) I).run oracle (linEntry g f h w) k = some s)
    (hmeet : CallsMeet Millipede.X64.costModel D (P.viewPre M) I oracle (linEntry g f h w)) :
    CallsMeet Millipede.X64.costModel D (P.viewM M) I' oracle (linEntry g f' h w) ∧
      ∀ k, ∃ t, (osem Millipede.X64.costModel D (P.viewM M) I').run oracle (linEntry g f' h w) k = some t := by
  cases hw : w.halted
  case true => exact forever_halted (by simpa [linEntry] using hw)
  have hlin : P.s.lin ≠ [] := by
    obtain ⟨-, -, hl, -, -⟩ := hC.facts.lengths
    rintro h0; rw [h0] at hl; exact hp (List.eq_nil_of_length_eq_zero hl)
  -- the identity operations
  have h₁ : CallsMeet Millipede.X64.costModel D (P.viewAt M P.passes.f1) I oracle (linEntry g f h w) ∧
      ∀ k, ∃ t, (osem Millipede.X64.costModel D (P.viewAt M P.passes.f1) I).run oracle (linEntry g f h w) k =
        some t := by
    rw [Part.viewPre_eq] at hrun hmeet
    have e := Part.viewAt_f1 hC M
    cases hid : P.o.idOps <;> simp only [hid] at e <;> rw [e]
    · exact (OSim.id _ _).forever (OSim.Progress.id _ _) rfl hmeet hrun
    · exact (OSim.idOps _ _).forever (OSim.Progress.idOps _ _) rfl hmeet hrun
  -- the branch pass
  have h₂ : CallsMeet Millipede.X64.costModel D (P.viewAt M P.passes.qb) I oracle (linEntry g f h w) ∧
      ∀ k, ∃ t, (osem Millipede.X64.costModel D (P.viewAt M P.passes.qb) I).run oracle (linEntry g f h w) k =
        some t := by
    cases hb : Mod.branchesOn P.o
    · rw [hC.facts.noBranch hb]
      exact (OSim.id _ _).forever (OSim.Progress.id _ _) rfl h₁.1 h₁.2
    · have hc := RegAlloc.Branch.checked_of (P.branch_check hC hb hlin M)
      exact (Branch.osim hc I).forever (Branch.progress hc I) (Branch.osim_entry hc g f h w) h₁.1 h₁.2
  -- the entry copies: a quiet prefix, then a run related to the one without them
  let Vb := P.viewAt M P.passes.qb
  let Vq := RegAlloc.EntryCopy.insert P.copiesAt [] Vb
  obtain ⟨t₁, hr₁, hq₁, -, hR₁⟩ := EntryCopy.osim_entry (costModel := Millipede.X64.costModel) (D := D)
    (cp := P.copiesAt) (zs := []) (P := Vb) (I := I) (oracle := oracle) g f h w hw (by simp)
  have h₃ := (EntryCopy.osim P.copiesAt [] Vb I).forever (EntryCopy.progress P.copiesAt [] Vb I) hR₁ h₂.1 h₂.2
  have h₃' := forever_of_prefix hr₁ hq₁ h₃.1 h₃.2
  -- the allocation
  obtain ⟨hck, hI'⟩ := Part.allocMoved hC hp hlen hI
  exact (Alloc.osim hck hI').forever (Alloc.progress hck hI') (Alloc.osim_entry (P := Vq) hA) h₃'.1 h₃'.2

end Millipede.Comp.X64
