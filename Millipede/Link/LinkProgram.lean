module

public import Millipede.Link.LinkGlue

@[expose] public section

/-!
# The program that compiled modules make together

Compiled modules in link order make one Lin program, in which each module's functions follow those
of the modules before it and each call of an import names the exporter's function.
`Layout D M ms Q π` states that program `Q` is such a program for the modules `ms`, whose contracts
name the data region of `M` bytes at `D`, with `π m` numbering the view of module `m` in `Q`.

An export of each module but the last is then a function of `Q` on its domain. `Layout.answers`
proves it by induction over the modules in link order. From an entry in its domain, an export's
open call answers as `Q`'s Lin call of its function, because its view runs in `Q` renumbered, with
`Q`'s data region, and every call of an import in the view is a call of an export of an earlier
module from an entry in that export's domain. The last module holds the entry function, and
`Layout.entry_answers` shows that every call of an import in its open run that meets the import's
precondition is answered in the same way, so that its open run follows `Q`'s closed run when all
of its calls of imports do.
-/

namespace Millipede.Comp.X64

open Millipede.Mod
open Flat (Frame Heap Operand)

/-- A module of a link: a compiled module with the contracts it imports. -/
abbrev LinkMod := Part × List Export

/-- What a link reads of a module that does not hold the entry function, in a program whose data
region is the `M` bytes at `D` (proof-only). It was compiled and holds no entry, and it imports one
contract per signature it was compiled against, each of which can stand for its signature. -/
structure LinkMod.Ok (D : UInt64) (M : Nat) (x : LinkMod) : Prop where
  compiled : x.1.Compiled
  top : x.1.s.top = none
  len : x.2.length = x.1.base
  shape : ∀ g e, x.2[g]? = some e → ImpShape D M x.1.k (Compile.x64C x.1.o) x.1.out g e

/-- Program `Q` holds the functions of the compiled modules `ms` in link order, whose contracts
name the data region of `M` bytes at `D`, and `renumbering m` numbers the view of module `m` in `Q`
(proof-only). Each own function of a module sits at its number with its calls renamed. Each import
sits at the number of an exported function of an earlier module, and the import is that function's
export. Own functions of different modules, or at different positions, have different numbers, and
no import of a module shares its number with a function of that module. -/
structure Layout (D : UInt64) (M : Nat) (ms : List LinkMod) (Q : Lin.Prog) (renumbering : Nat → Nat → Nat) :
    Prop where
  own : ∀ m P imps, ms[m]? = some (P, imps) → ∀ j fn, P.passes.p[j]? = some fn →
    ∃ n, Q.funs[renumbering m (P.base + j)]? = some (fn.renN (renumbering m) n)
  imp : ∀ m P imps, ms[m]? = some (P, imps) → ∀ g e, imps[g]? = some e →
    ∃ m' P' imps' j fn, m' < m ∧ ms[m']? = some (P', imps') ∧ P'.passes.p[j]? = some fn ∧
      P'.exported j fn = true ∧ e = P'.exp D M imps' j fn ∧ renumbering m g = renumbering m' (P'.base + j)
  inj : ∀ m P imps m' P' imps' j j', ms[m]? = some (P, imps) → ms[m']? = some (P', imps') →
    j < P.passes.p.length → j' < P'.passes.p.length → renumbering m (P.base + j) = renumbering m' (P'.base + j') →
    m = m' ∧ j = j'
  sep : ∀ m P imps, ms[m]? = some (P, imps) → ∀ g g', g < P.base → P.base ≤ g' → renumbering m g ≠ renumbering m g'

/-- The imports of module `m`'s view as `Q` answers them: the number of each import holds the
import, and every other number is a function of `Q`. -/
def impsAt (renumbering : Nat → Nat → Nat) (m : Nat) (P : Part) (imps : List Export) : ImpMap :=
  fun G => ((List.range P.base).find? fun g => renumbering m g == G).bind fun g =>
    imps[g]?.map fun e => e.imp P.k

/-- The export at a number of a module is what `impsAt` answers there. -/
theorem impsAt_some {renumbering : Nat → Nat → Nat} {m : Nat} {P : Part} {imps : List Export}
    {G : Nat} {im : Imp} (h : impsAt renumbering m P imps G = some im) :
    ∃ g e, g < P.base ∧ renumbering m g = G ∧ imps[g]? = some e ∧ im = e.imp P.k := by
  unfold impsAt at h
  cases hf : (List.range P.base).find? (fun g => renumbering m g == G) with
  | none => rw [hf] at h; cases h
  | some g =>
    rw [hf, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact ⟨g, e, List.mem_range.1 (List.mem_of_find?_eq_some hf),
      by simpa using List.find?_some hf, he, rfl⟩

namespace Layout

variable {D : UInt64} {M : Nat} {ms : List LinkMod} {Q : Lin.Prog} {renumbering : Nat → Nat → Nat}

/-- Two imports of a module at one number are one export, because both are the export of the
function at that number. -/
theorem imp_unique (L : Layout D M ms Q renumbering) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) {g₁ g₂ : Nat} {e₁ e₂ : Export} (h₁ : imps[g₁]? = some e₁)
    (h₂ : imps[g₂]? = some e₂) (he : renumbering m g₁ = renumbering m g₂) : e₁ = e₂ := by
  obtain ⟨m₁, P₁, imps₁, j₁, fn₁, -, hm₁, hj₁, -, rfl, hπ₁⟩ := L.imp m P imps hm g₁ e₁ h₁
  obtain ⟨m₂, P₂, imps₂, j₂, fn₂, -, hm₂, hj₂, -, rfl, hπ₂⟩ := L.imp m P imps hm g₂ e₂ h₂
  obtain ⟨rfl, rfl⟩ := L.inj _ _ _ _ _ _ _ _ hm₁ hm₂ (List.getElem?_eq_some_iff.1 hj₁).1
    (List.getElem?_eq_some_iff.1 hj₂).1 (hπ₁.symm.trans (he.trans hπ₂))
  rw [hm₁] at hm₂; cases hm₂
  rw [hj₁] at hj₂; cases hj₂
  rfl

/-- The import of a module at the number of its import `g` is the contract of `g`, because the
number of an import holds no function of the module. -/
theorem impsAt_call (L : Layout D M ms Q renumbering) {t : Nat} {T : Part} {imps : List Export}
    (ht : ms[t]? = some (T, imps)) (hI : imps.length = T.base) {g' : Nat} {im : Imp}
    (hJ : impsAt renumbering t T imps (renumbering t g') = some im) : ∃ e, imps[g']? = some e ∧ im = e.imp T.k := by
  obtain ⟨g₀, e, hg₀, hπ, he, rfl⟩ := impsAt_some hJ
  have hg' : g' < T.base := by
    rcases Nat.lt_or_ge g' T.base with h' | h'
    · exact h'
    · exact absurd hπ (L.sep t T imps ht g₀ g' hg₀ h')
  obtain ⟨e', he'⟩ : ∃ e', imps[g']? = some e' :=
    ⟨_, List.getElem?_eq_getElem (by rw [hI]; exact hg')⟩
  obtain rfl := L.imp_unique ht he he' hπ
  exact ⟨e, he', rfl⟩

/-- The number of an import of a module holds its import. -/
theorem impsAt_imp (L : Layout D M ms Q renumbering) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) (hI : imps.length = P.base) {g : Nat} {e : Export}
    (he : imps[g]? = some e) : impsAt renumbering m P imps (renumbering m g) = some (e.imp P.k) := by
  have hg : g < P.base := hI ▸ (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨g₀, hf⟩ : ∃ g₀, (List.range P.base).find? (fun x => renumbering m x == renumbering m g) = some g₀ :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨g, List.mem_range.2 hg, by simp⟩)
  have hg₀ : g₀ < P.base := List.mem_range.1 (List.mem_of_find?_eq_some hf)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, imps[g₀]? = some e₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [L.imp_unique hm he₀ he (by simpa using List.find?_some hf)] at he₀
  simp [impsAt, hf, he₀]

/-- The number of a function of a module holds no import. -/
theorem impsAt_own (L : Layout D M ms Q renumbering) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) {g : Nat} (hg : P.base ≤ g) :
    impsAt renumbering m P imps (renumbering m g) = none := by
  have : (List.range P.base).find? (fun x => renumbering m x == renumbering m g) = none :=
    List.find?_eq_none.2 fun x hx => by
      simpa using L.sep m P imps hm x g (List.mem_range.1 hx) hg
  simp [impsAt, this]

/-- `Q` holds the view of module `m` with `Q`'s data region, renumbered by `renumbering m`, with the
imports that `impsAt` answers. -/
theorem glued (L : Layout D M ms Q renumbering) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) (hI : imps.length = P.base) :
    Glued (P.viewM Q.mem) Q (imps.map (Export.imp P.k)) (impsAt renumbering m P imps) (renumbering m) := by
  have hown : ∀ i, Imp.ofList (imps.map (Export.imp P.k)) i = none → P.base ≤ i := by
    intro i hi
    simp only [Imp.ofList_apply, List.getElem?_map, Option.map_eq_none_iff,
      List.getElem?_eq_none_iff] at hi
    omega
  refine ⟨fun i fn hi hf => ?_, fun i fn hi hf g args d _ => ?_, rfl⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hown i hi)
    exact L.own m P imps hm j fn (by rw [← viewP_own]; exact hf)
  · rcases Nat.lt_or_ge g P.base with hg | hg
    · obtain ⟨e, he⟩ : ∃ e, imps[g]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [L.impsAt_imp hm hI he]
      simp [he]
    · rw [L.impsAt_own hm hg]
      simp [List.getElem?_eq_none (by omega : imps.length ≤ g)]

/-- A call of an import of module `t` that meets the import's precondition is answered at its
renumbered callee by the Lin call of the exporter's function in `Q`, when the exports of the
modules before `t` are on their domains. The callee is an export of an earlier module, at the
number of its function, and its precondition is its domain. -/
theorem answered_of (L : Layout D Q.mem ms Q renumbering) {k : Nat}
    (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    {t : Nat} {T : Part} {imps : List Export} (ht : ms[t]? = some (T, imps))
    (hI : imps.length = T.base) {oracle : Oracle}
    (IH : ∀ m' P' imps', m' < t → ms[m']? = some (P', imps') → ∀ j fn, P'.passes.p[j]? = some fn →
      P'.exported j fn = true → ∀ vs h w, w.halted = false →
      ((P'.exp D Q.mem imps' j fn).imp P'.k).pre oracle D vs h w →
      ((P'.exp D Q.mem imps' j fn).imp P'.k).Answers Millipede.X64.costModel D Q oracle
        (renumbering m' (P'.base + j)) vs h w)
    {y : Lin.State} {g' : Nat} {args : List Operand} {im : Imp} (hyw : y.world.halted = false)
    (hJ : impsAt renumbering t T imps (renumbering t g') = some im)
    (hpre : im.pre oracle D (args.map (Operand.eval y.frame)) y.mem y.world) :
    im.Answers Millipede.X64.costModel D Q oracle (renumbering t g') (args.map (Operand.eval y.frame)) y.mem y.world := by
  obtain ⟨e, he', rfl⟩ := L.impsAt_call ht hI hJ
  obtain ⟨m', P', imps', j', fnE, hmm, hm', hj', hex', rfl, hπ'⟩ := L.imp t T imps ht g' _ he'
  have hkk : T.k = P'.k := (hk t T imps ht).trans (hk m' P' imps' hm').symm
  rw [hπ', hkk]
  rw [hkk] at hpre
  exact IH m' P' imps' hmm hm' j' fnE hj' hex' _ y.mem y.world hyw hpre

/-- Each export of a module before the last is a function of `Q` on its domain. Called from an open
semantics with `Q`'s data region and words `vs` in a running world, from an entry in its domain,
the export's import has the outcome and the cost of the Lin call of its function in `Q`.

The proof is by induction over the modules in link order. The module's view runs in `Q`
renumbered, and each call of an import that the view's run makes calls an export of an earlier
module from an entry in that export's domain, which the induction answers. -/
theorem answers (L : Layout D Q.mem ms Q renumbering) {k : Nat}
    (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    (hok : ∀ m x, ms[m]? = some x → m + 1 < ms.length → x.Ok D Q.mem) :
    ∀ m P imps, ms[m]? = some (P, imps) → m + 1 < ms.length → ∀ j fn, P.passes.p[j]? = some fn →
      P.exported j fn = true → ∀ oracle vs h w, w.halted = false →
      ((P.exp D Q.mem imps j fn).imp P.k).pre oracle D vs h w →
      ((P.exp D Q.mem imps j fn).imp P.k).Answers Millipede.X64.costModel D Q oracle (renumbering m (P.base + j)) vs h w := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro P imps hm hlast j fn hj hex oracle vs h w _ hd
  have ok := hok m (P, imps) hm hlast
  refine Part.exp_linAnswers ok.compiled ok.len ok.shape hj hd (L.glued hm ok.len)
    (fun _ y _ _ _ _ _ _ hyw _ _ hJ hpre => L.answered_of hk hm ok.len
      (fun m' P' imps' hmm hm' j' fn' hj' hex' vs' h' w' hw' hd' =>
        IH m' hmm P' imps' hm' (by omega) j' fn' hj' hex' oracle vs' h' w' hw' hd') hyw hJ hpre)

/-- Every call of an import that the open run of a function of module `t` makes, with `Q`'s data
region, is answered at its renumbered callee by the Lin call of the exporter's function in `Q`,
when every such call meets the import's precondition. The module is the one that holds the entry
function, and the call is answered by `Layout.answers` at the exporter's module. -/
theorem entry_answers (L : Layout D Q.mem ms Q renumbering) {k : Nat}
    (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    (hok : ∀ m x, ms[m]? = some x → m + 1 < ms.length → x.Ok D Q.mem)
    {t : Nat} {T : Part} {imps : List Export}
    (ht : ms[t]? = some (T, imps)) (hI : imps.length = T.base)
    {g : Nat} {oracle : Oracle} {f : Frame} {h : Heap} {w : World}
    (hC : CallsMeet Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k)) oracle (linEntry g f h w)) :
    ∀ k' y fn g' args d im,
      (osem Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k))).run oracle (linEntry g f h w) k' =
        some y → y.world.halted = false → (T.viewM Q.mem).funs[y.fn]? = some fn →
      fn.code[y.pc]? = some (.call g' args d) → impsAt renumbering t T imps (renumbering t g') = some im →
      im.Answers Millipede.X64.costModel D Q oracle (renumbering t g') (args.map (Operand.eval y.frame)) y.mem y.world := by
  intro k' y fn g' args d im hy hyw hf hc hJ
  obtain ⟨e, he, rfl⟩ := L.impsAt_call ht hI hJ
  have hpre := hC k' y (e.imp T.k) args d hy hyw
    (impAt_eq_some.2 ⟨fn, g', hf, hc, by simp [he]⟩)
  exact L.answered_of hk ht hI
    (fun m' P' imps' hmm hm' j fn hj hex vs h w hw hd => L.answers hk hok m' P' imps' hm'
      (by have := (List.getElem?_eq_some_iff.1 ht).1; omega) j fn hj hex oracle vs h w hw hd) hyw hJ hpre

end Layout

end Millipede.Comp.X64
