module

public import Millipede.Link.LinkGlue

@[expose] public section

/-!
# The program that compiled modules make together

Compiled modules in link order make one Lin program, in which each module's functions follow those
of the modules before it and each call of an import names the exporter's function. `Layout ms Q π`
states that program `Q` is such a program for the modules `ms`, with `π m` numbering the view of
module `m` in `Q`.

An export of each module but the last is then a function of `Q`. `Layout.answers` proves it by
induction over the modules in link order. An export's open call answers as `Q`'s Lin call of its
function, because its view runs in `Q` renumbered and every call of an import in the view is a
call of an export of an earlier module, which the module's base check places inside the region.
The last module holds the entry function, and `Layout.entry_closed` shows that each state of its
open run is, renumbered, a state of `Q`'s closed run.
-/

namespace Millipede.Comp.X64

open Millipede.Mod
open Flat (Frame Heap Operand)

/-- A module of a link: a compiled module with the contracts it imports. -/
abbrev LinkMod := Part × List Export

/-- What a link reads of a module that does not hold the entry function (proof-only). It was
compiled and holds no entry, it imports one contract per signature it was compiled against, each
of which can stand for its signature, and every open call of its exports returns. -/
structure LinkMod.Ok (x : LinkMod) : Prop where
  compiled : x.1.Compiled
  top : x.1.s.top = none
  len : x.2.length = x.1.base
  shape : ∀ g e, x.2[g]? = some e → ImpShape x.1.k (Compile.x64C x.1.o) x.1.out g e
  returns : x.1.Returns x.2

/-- Program `Q` holds the functions of the compiled modules `ms` in link order, and `π m` numbers
the view of module `m` in `Q` (proof-only). Each own function of a module sits at its number with
its calls renamed. Each import sits at the number of an exported function of an earlier module,
and the import is that function's export. Own functions of different modules, or at different
positions, have different numbers, and no import of a module shares its number with a function
of that module. -/
structure Layout (ms : List LinkMod) (Q : Lin.Prog) (π : Nat → Nat → Nat) : Prop where
  own : ∀ m P imps, ms[m]? = some (P, imps) → ∀ j fn, P.ps.p[j]? = some fn →
    ∃ n, Q.funs[π m (P.base + j)]? = some (fn.renN (π m) n)
  imp : ∀ m P imps, ms[m]? = some (P, imps) → ∀ g e, imps[g]? = some e →
    ∃ m' P' imps' j fn, m' < m ∧ ms[m']? = some (P', imps') ∧ P'.ps.p[j]? = some fn ∧
      P'.exported j fn = true ∧ e = P'.exp imps' j fn ∧ π m g = π m' (P'.base + j)
  inj : ∀ m P imps m' P' imps' j j', ms[m]? = some (P, imps) → ms[m']? = some (P', imps') →
    j < P.ps.p.length → j' < P'.ps.p.length → π m (P.base + j) = π m' (P'.base + j') →
    m = m' ∧ j = j'
  sep : ∀ m P imps, ms[m]? = some (P, imps) → ∀ g g', g < P.base → P.base ≤ g' → π m g ≠ π m g'

/-- The imports of module `m`'s view as `Q` answers them while the module runs an export with
region base `B`: the number of each import holds the import with its base fixed at `B`, and every
other number is a function of `Q`. -/
def impsAt (π : Nat → Nat → Nat) (m : Nat) (P : Part) (imps : List Export) (B : UInt64) : ImpMap :=
  fun G => ((List.range P.base).find? fun g => π m g == G).bind fun g =>
    imps[g]?.map fun e => (e.imp P.k).at B

/-- The export at a number of a module is what `impsAt` answers there. -/
theorem impsAt_some {π : Nat → Nat → Nat} {m : Nat} {P : Part} {imps : List Export} {B : UInt64}
    {G : Nat} {im : Imp} (h : impsAt π m P imps B G = some im) :
    ∃ g e, g < P.base ∧ π m g = G ∧ imps[g]? = some e ∧ im = (e.imp P.k).at B := by
  unfold impsAt at h
  cases hf : (List.range P.base).find? (fun g => π m g == G) with
  | none => rw [hf] at h; cases h
  | some g =>
    rw [hf, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact ⟨g, e, List.mem_range.1 (List.mem_of_find?_eq_some hf),
      by simpa using List.find?_some hf, he, rfl⟩

namespace Layout

variable {ms : List LinkMod} {Q : Lin.Prog} {π : Nat → Nat → Nat}

/-- Two imports of a module at one number are one export, because both are the export of the
function at that number. -/
theorem imp_unique (L : Layout ms Q π) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) {g₁ g₂ : Nat} {e₁ e₂ : Export} (h₁ : imps[g₁]? = some e₁)
    (h₂ : imps[g₂]? = some e₂) (he : π m g₁ = π m g₂) : e₁ = e₂ := by
  obtain ⟨m₁, P₁, imps₁, j₁, fn₁, -, hm₁, hj₁, -, rfl, hπ₁⟩ := L.imp m P imps hm g₁ e₁ h₁
  obtain ⟨m₂, P₂, imps₂, j₂, fn₂, -, hm₂, hj₂, -, rfl, hπ₂⟩ := L.imp m P imps hm g₂ e₂ h₂
  obtain ⟨rfl, rfl⟩ := L.inj _ _ _ _ _ _ _ _ hm₁ hm₂ (List.getElem?_eq_some_iff.1 hj₁).1
    (List.getElem?_eq_some_iff.1 hj₂).1 (hπ₁.symm.trans (he.trans hπ₂))
  rw [hm₁] at hm₂; cases hm₂
  rw [hj₁] at hj₂; cases hj₂
  rfl

/-- The number of an import of a module holds its import with the base fixed. -/
theorem impsAt_imp (L : Layout ms Q π) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) (hI : imps.length = P.base) (B : UInt64) {g : Nat} {e : Export}
    (he : imps[g]? = some e) : impsAt π m P imps B (π m g) = some ((e.imp P.k).at B) := by
  have hg : g < P.base := hI ▸ (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨g₀, hf⟩ : ∃ g₀, (List.range P.base).find? (fun x => π m x == π m g) = some g₀ :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨g, List.mem_range.2 hg, by simp⟩)
  have hg₀ : g₀ < P.base := List.mem_range.1 (List.mem_of_find?_eq_some hf)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, imps[g₀]? = some e₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [L.imp_unique hm he₀ he (by simpa using List.find?_some hf)] at he₀
  simp [impsAt, hf, he₀]

/-- The number of a function of a module holds no import. -/
theorem impsAt_own (L : Layout ms Q π) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) (B : UInt64) {g : Nat} (hg : P.base ≤ g) :
    impsAt π m P imps B (π m g) = none := by
  have : (List.range P.base).find? (fun x => π m x == π m g) = none :=
    List.find?_eq_none.2 fun x hx => by
      simpa using L.sep m P imps hm x g (List.mem_range.1 hx) hg
  simp [impsAt, this]

/-- `Q` holds the view of module `m` with a data region of `M` bytes at `B`, renumbered by `π m`,
with the imports that `impsAt` answers, when the region lies in `Q`'s region at `D` and either
`B` is `D` or the module has no `base` instruction. -/
theorem glued (L : Layout ms Q π) {m : Nat} {P : Part} {imps : List Export}
    (hm : ms[m]? = some (P, imps)) (hI : imps.length = P.base) {M : Nat} {B D : UInt64}
    (hlow : D.toNat ≤ B.toNat) (hhigh : B.toNat + M ≤ D.toNat + Q.mem) (hbase : B = D ∨ P.NoBase) :
    Glued (P.viewM M) Q (imps.map (Export.imp P.k)) (impsAt π m P imps B) (π m) B D := by
  have hown : ∀ i, Imp.ofList (imps.map (Export.imp P.k)) i = none → P.base ≤ i := by
    intro i hi
    simp only [Imp.ofList_apply, List.getElem?_map, Option.map_eq_none_iff,
      List.getElem?_eq_none_iff] at hi
    omega
  have hfn : ∀ i fn, Imp.ofList (imps.map (Export.imp P.k)) i = none →
      (P.viewM M).funs[i]? = some fn → ∃ j, i = P.base + j ∧ P.ps.p[j]? = some fn := by
    intro i fn hi hf
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hown i hi)
    exact ⟨j, rfl, by rw [← viewP_own]; exact hf⟩
  refine ⟨fun i fn hi hf => ?_, fun i fn hi hf g args d _ => ?_, hlow, hhigh, ?_⟩
  · obtain ⟨j, rfl, hj⟩ := hfn i fn hi hf
    exact L.own m P imps hm j fn hj
  · rcases Nat.lt_or_ge g P.base with hg | hg
    · obtain ⟨e, he⟩ : ∃ e, imps[g]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact .inr ⟨_, _, by simp [he], L.impsAt_imp hm hI B he, Imp.agree_at _ _ _⟩
    · refine .inl ⟨?_, L.impsAt_own hm B hg⟩
      simp only [Imp.ofList_apply, List.getElem?_map, Option.map_eq_none_iff,
        List.getElem?_eq_none_iff]
      omega
  · rcases hbase with h | hnb
    · exact .inl h
    · refine .inr fun i fn hi hf x hx => ?_
      obtain ⟨j, rfl, hj⟩ := hfn i fn hi hf
      exact hnb j fn x hj hx

/-- An export's argument words put its region base last, so its entry has the base as its last
word. -/
theorem base_last (P : Part) (imps : List Export) (j : Nat) (fn : Lin.Fn) (Cb : UInt64)
    (vs : List UInt64) :
    (P.exp imps j fn).sig.baseOfArgs Cb (argWords P.k (P.exp imps j fn).sig Cb vs) =
      (argWords P.k (P.exp imps j fn).sig Cb vs).getD (P.ar j - 1) 0 := rfl

/-- The region of an export entered from base `Cb` with words `vs` lies in `Q`'s region at `D`
and does not wrap (proof-only). -/
def Within (Q : Lin.Prog) (D : UInt64) (k : Nat) (e : Export) (Cb : UInt64) (vs : List UInt64) :
    Prop :=
  D.toNat ≤ (e.sig.baseOfArgs Cb (argWords k e.sig Cb vs)).toNat ∧
    (e.sig.baseOfArgs Cb (argWords k e.sig Cb vs)).toNat + e.sig.memNeed ≤ D.toNat + Q.mem ∧
    (e.sig.baseOfArgs Cb (argWords k e.sig Cb vs)).toNat + e.sig.memNeed < 2 ^ 64

/-- An import call that the region inside `Q`'s region contains passes a region inside `Q`'s. -/
theorem within_of {Q : Lin.Prog} {D B : UInt64} {M : Nat} {k : Nat} {e : Export}
    {vs : List UInt64} (hlo : D.toNat ≤ B.toNat) (hhi : B.toNat + M ≤ D.toNat + Q.mem)
    (hw : B.toNat + M < 2 ^ 64)
    (hreg : e.InRegion B M (e.sig.baseOfArgs B (argWords k e.sig B vs))) :
    Within Q D k e B vs := by
  unfold Export.InRegion at hreg
  unfold Within
  omega

/-- Each export of a module before the last is a function of `Q`. Called from an open semantics
with region base `Cb` and words `vs` in a running world, with a region inside `Q`'s, the export's
import has the outcome and the cost of the Lin call of its function in `Q`.

The proof is by induction over the modules in link order. The module's view runs in `Q`
renumbered, and each call of an import that the view's run makes calls an export of an earlier
module with a region inside the caller's, which the module's base check gives, so the induction
answers it. -/
theorem answers (L : Layout ms Q π) {k : Nat} (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    (hok : ∀ m x, ms[m]? = some x → m + 1 < ms.length → x.Ok) (D : UInt64) :
    ∀ m P imps, ms[m]? = some (P, imps) → m + 1 < ms.length → ∀ j fn, P.ps.p[j]? = some fn →
      P.exported j fn = true → ∀ (Cb : UInt64) ω vs h w, w.halted = false →
      Within Q D P.k (P.exp imps j fn) Cb vs →
      (((P.exp imps j fn).imp P.k).at Cb).Answers Millipede.X64.κ D Q ω (π m (P.base + j)) vs h w := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro P imps hm hlast j fn hj hex Cb ω vs h w hw ⟨hlo, hhi, hwrap⟩
  have ok := hok m (P, imps) hm hlast
  have har : 0 < P.ar j ∧ P.ar j ≤ 6 := ok.compiled.ar j fn hj hex
  have hlen : (argWords P.k (P.exp imps j fn).sig Cb vs).length = P.ar j := by
    rw [argWords_length]; rfl
  have hfit : P.Fits j ((P.exp imps j fn).sig.baseOfArgs Cb
      (argWords P.k (P.exp imps j fn).sig Cb vs)) (argWords P.k (P.exp imps j fn).sig Cb vs) :=
    ⟨base_last P imps j fn Cb vs, hwrap⟩
  refine Part.exp_linAnswers ok.compiled ok.top ok.len ok.shape hj hex rfl rfl hfit
    (ok.returns j fn hj hex ω _ _ h w hlen hw)
    (L.glued hm ok.len hlo hhi (.inr (Part.noBase ok.compiled.run ok.top)))
    (fun k' y fn' g' args d im hy hyw hf hc hJ => ?_)
  obtain ⟨g, e, hg, hπ, he, rfl⟩ := impsAt_some hJ
  have hg' : g' < P.base := by
    rcases Nat.lt_or_ge g' P.base with h' | h'
    · exact h'
    · exact absurd hπ (L.sep m P imps hm g g' hg h')
  obtain ⟨e', he'⟩ : ∃ e', imps[g']? = some e' :=
    ⟨_, List.getElem?_eq_getElem (by rw [ok.len]; exact hg')⟩
  obtain rfl := L.imp_unique hm he he' hπ
  obtain ⟨m', P', imps', j', fnE, hmm, hm', hj', hex', rfl, hπ'⟩ := L.imp m P imps hm g' _ he'
  have hfr : P.k + Compile.x64Args.getD (P.ar j - 1) 0 ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
      Frame.ofList vs (P.k + Compile.x64Args.getD (P.ar j - 1) 0) =
        (P.exp imps j fn).sig.baseOfArgs Cb (argWords P.k (P.exp imps j fn).sig Cb vs) := by
    intro hl
    have hr : (P.exp imps j fn).sig.reads (P.ar j - 1) = true := by
      simpa [Part.exp, Part.sig] using hl
    have hB : (argWords P.k (P.exp imps j fn).sig Cb vs).getD (P.ar j - 1) 0 =
        vs.getD (P.k + Compile.x64Args.getD (P.ar j - 1) 0) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega),
        Option.getD_some, argWords_getElem]
      simp [hr]
    rw [base_last, hB]; rfl
  have hreg := Part.passesBase_of (Part.passesBaseM ok.compiled.run ok.top ok.compiled.baseAt)
    ok.len ok.shape j fn hj ω _ (Frame.ofList vs) h w k' y hfr hfit.2 hy fn' g' args d _ hf hc he'
  have hkk : P.k = P'.k := (hk m P imps hm).trans (hk m' P' imps' hm').symm
  rw [hπ', hkk]
  rw [hkk] at hreg hlo hhi hwrap
  exact IH m' hmm P' imps' hm' (by omega) j' fnE hj' hex' _ ω _ y.mem y.world hyw
    (within_of hlo hhi hwrap hreg)

/-- Each state of the open run of a function of module `t` with its region at `Q`'s base `D` is,
renumbered, a state of `Q`'s closed run, or both have halted alike, when the module's view has a
region inside `Q`'s and every call of an import that the run makes passes a region inside `Q`'s.
The module is the one that holds the entry function, whose open run from its entry is then `Q`'s
closed run from the entry. The last hypothesis is the base check of a module without the entry
function stated for this module's run, which the entry module's compile does not run. -/
theorem entry_closed (L : Layout ms Q π) {k : Nat}
    (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    (hok : ∀ m x, ms[m]? = some x → m + 1 < ms.length → x.Ok) {D : UInt64}
    (hD : D.toNat + Q.mem < 2 ^ 64) {t : Nat} {T : Part} {imps : List Export}
    (ht : ms[t]? = some (T, imps)) (hI : imps.length = T.base) {M : Nat} (hM : M ≤ Q.mem)
    {g : Nat} (hg : T.base ≤ g) {ω : Oracle} {f : Frame} {h : Heap} {w : World}
    (hreg : ∀ k' y fn g' args d e,
      (osem Millipede.X64.κ D (T.viewM M) (imps.map (Export.imp T.k))).run ω (linEntry g f h w) k' =
        some y → (T.viewM M).funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      imps[g']? = some e →
      e.InRegion D Q.mem (e.sig.baseOfArgs D (argWords T.k e.sig D (args.map (Operand.eval y.frame)))))
    {n : Nat} {s : Lin.State}
    (hrun : (osem Millipede.X64.κ D (T.viewM M) (imps.map (Export.imp T.k))).run ω
      (linEntry g f h w) n = some s) :
    ∃ m u, (Lin.sem Millipede.X64.κ D Q).run ω (linEntry (π t g) f h w) m = some u ∧
      Same (s.ren (π t)) u := by
  have G := L.glued ht hI (M := M) (B := D) (D := D) (Nat.le_refl _) (by omega) (.inl rfl)
  have hgI : Imp.ofList (imps.map (Export.imp T.k)) g = none := by
    simp only [Imp.ofList_apply, List.getElem?_map, Option.map_eq_none_iff,
      List.getElem?_eq_none_iff]
    omega
  refine G.orun_closed hgI hrun fun k' y fn' g' args d im hy hyw hf hc hJ => ?_
  obtain ⟨g₀, e, hg₀, hπ, he, rfl⟩ := impsAt_some hJ
  have hg' : g' < T.base := by
    rcases Nat.lt_or_ge g' T.base with h' | h'
    · exact h'
    · exact absurd hπ (L.sep t T imps ht g₀ g' hg₀ h')
  obtain ⟨e', he'⟩ : ∃ e', imps[g']? = some e' :=
    ⟨_, List.getElem?_eq_getElem (by rw [hI]; exact hg')⟩
  obtain rfl := L.imp_unique ht he he' hπ
  obtain ⟨m', P', imps', j', fnE, hmm, hm', hj', hex', rfl, hπ'⟩ := L.imp t T imps ht g' _ he'
  have hr := hreg k' y fn' g' args d _ hy hf hc he'
  have hkk : T.k = P'.k := (hk t T imps ht).trans (hk m' P' imps' hm').symm
  rw [hπ', hkk]
  rw [hkk] at hr
  unfold Export.InRegion at hr
  exact L.answers hk hok D m' P' imps' hm'
    (by have := (List.getElem?_eq_some_iff.1 ht).1; omega) j' fnE hj' hex' _ ω _ y.mem y.world hyw
    ⟨hr.1, hr.2, by omega⟩

end Layout

end Millipede.Comp.X64
