module

public import Millipede.Link.LinkImage
public import Millipede.Top.ModFront

@[expose] public section

/-!
# The link of modules that `Mod.build` compiled one at a time

Each module of a link is compiled alone by `Mod.build`, and the link theorem of modules compiled by
interface (Link/LinkComposeI.lean) reads two facts off those compiles and their link, which this
file states and proves.

Theorem map:
- `linkInOrder_of_linkImage`: `Mod.linkImage` of modules that import only from modules before them
  is `Mod.linkInOrder`.
- `hasMain_init`: when exactly one module of a list holds the entry function and the last does, no
  module before it does.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Each module of `ms` imports only signatures that a module before it exports. -/
def ImportsBefore (ms : List Mod.Out) : Prop :=
  ∀ (i : Nat) (m : Mod.Out), ms[i]? = some m → ∀ sg ∈ m.imports,
    ∃ (j : Nat) (m' : Mod.Out), j < i ∧ ms[j]? = some m' ∧ ∃ sg' ∈ m'.exports, sg'.name = sg.name

/-- `Mod.linkImage` links modules that each import only from modules before them in the order
given, so it returns the image of `Mod.linkInOrder`. Its checks make the exported names distinct,
so the owner of each imported name is the module before that exports it, and the order check
passes. -/
theorem linkInOrder_of_linkImage {Tg : Mod.Tgt} {ms : List Mod.Out} {img : Image}
    (hb : ImportsBefore ms) (h : Mod.linkImage Tg ms = .ok img) : Mod.linkInOrder Tg ms = .ok img := by
  unfold Mod.linkImage at h
  split at h
  · exact h
  rename_i hin
  obtain ⟨u, hc, -⟩ := Link.bind_ok h
  have hn := (Mod.linkChecks_ok hc).2.1
  -- every import's owner is the module before that exports it
  refine absurd ?_ hin
  simp only [Mod.inOrder, List.all_eq_true]
  intro x hx sg hsg
  obtain ⟨j, m', hj, hm', sg', hmem, hname⟩ := hb x.2 x.1 (List.mem_zipIdx_iff_getElem?.1 hx) sg hsg
  simp only [Mod.ownerIn, ← hname, Mod.mapOfList_get hn (Mod.mem_expList hm' hmem)]
  simpa using hj

/-- In a list of modules that ends with one that holds the entry function, and of which exactly
one holds it, no module before the last holds it. -/
theorem hasMain_init {ms : List Mod.Out} {last : Mod.Out} (hl : last.hasMain = true)
    (h : ((ms ++ [last]).filter (·.hasMain)).length = 1) : ∀ out ∈ ms, out.hasMain = false := by
  simp only [List.filter_append, List.length_append, List.filter_cons, hl, ite_true, List.filter_nil,
    List.length_singleton, Nat.add_eq_right, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  intro out hout
  simpa using h out hout

end Millipede.Comp.X64
