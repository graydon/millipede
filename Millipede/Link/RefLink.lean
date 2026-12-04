module

public import Millipede.Link.SrcOpenRefProg
public import Millipede.Top.ModFront

@[expose] public section

/-!
# Reference views of a module's sources

A module records a reference view (`RefDef`) for each of its functions and imports that takes
references, and the front compiles a reference export in place from that view while the module's
table of added functions holds the function itself. The two must agree: the function of a view's
name is the view's function (`RefDef.toFnDef`). This file states that agreement for a module
(`ModSrc.ViewsAgree`) and derives from it what the open program of a reference export needs
(`RefExportAdded`).

Theorem map:
- `RefExportAdded.of_views`: an exported function of a library module with a reference view meets
  `RefExportAdded` for the front's split, from the module's coherence and `ModSrc.ViewsAgree`.
- `RefViewsAgree.Statement` (open): the front accepts only modules whose views agree.
-/

namespace Millipede.Comp.X64

/-- The reference views of module `m` agree with its added functions: each view whose name an
added function carries is the added function that the table finds by that name. This is
proof-only evidence. -/
def _root_.Millipede.ModSrc.ViewsAgree (m : ModSrc) : Prop :=
  ∀ d ∈ m.refs, ∀ f ∈ m.extras, f.name = d.name → m.extras.get? d.name = some d.toFnDef

/-- An exported function `f` of module `m` whose reference view is `d` meets what the open program
of a reference export needs (`RefExportAdded`) for the views that the front passes to its split,
those of the exports and of the imports, when the added functions are coherent and the module's
views agree with them. The front's views find `d` by `f`'s name because `d` is the first view of
that name and `f` is exported, and every view they find is a view of the module. -/
theorem RefExportAdded.of_views {m : ModSrc} {f : FnDef} {d : RefDef} (hcoh : m.extras.Coh)
    (hf : f ∈ m.extras) (hex : f.name ∈ m.exports) (hd : m.refOf f.name = some d)
    (V : m.ViewsAgree) :
    RefExportAdded m.extras (m.exportRefs ++ m.importRefs) f d where
  coh := hcoh
  mem := hf
  view := by
    -- the first export view of `f`'s name is the first view of that name
    have hdn : d.name = f.name := by
      simpa using List.find?_some (p := fun x : RefDef => x.name == f.name) hd
    have he : m.exportRefs.find? (·.name == f.name) = some d := by
      unfold ModSrc.exportRefs
      rw [List.find?_filter]
      unfold ModSrc.refOf at hd
      rw [List.find?_eq_some_iff_append] at hd ⊢
      obtain ⟨hp, as, bs, hl, hno⟩ := hd
      refine ⟨by simp [hdn, hex], as, bs, hl, fun a ha => by
        have := hno a ha; simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this; simp [this]⟩
    simp [RefDef.find?, List.find?_append, he]
  views f' hf' d' hd' := by
    -- a view the front finds is a view of the module with the added function's name
    have hdn : d'.name = f'.name := by
      simpa using List.find?_some (p := fun x : RefDef => x.name == f'.name) hd'
    have hmem : d' ∈ m.refs := by
      have := List.mem_of_find?_eq_some hd'
      simp only [ModSrc.exportRefs, ModSrc.importRefs, List.mem_append, List.mem_filter] at this
      rcases this with h | h <;> exact h.1
    exact V d' hmem f' hf' hdn.symm

/-- The front accepts only modules whose reference views agree with their added functions: for
each view `d` that the module records and whose name an added function carries, the table of
added functions finds `d.toFnDef` by that name. -/
def RefViewsAgree.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrc) (s : Mod.Src), Mod.front o m = .ok s → m.ViewsAgree

end Millipede.Comp.X64
