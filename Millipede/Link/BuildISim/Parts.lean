module

public import Millipede.Link.HeadlineI

@[expose] public section

/-!
# The sources of a link of parts, from the facts of each function

`Mod.buildAll` compiles the parts of the source modules (`ModSrcI.parts`) in order, so the link
theorem `modulesI_sound` asks its source facts (`LinkSrcI`, `RootOfI`) of the parts. A member's
part holds one function whose callees are all imports, the interfaces of the function's callees,
so the facts of a member's part are the facts of its function over its callees' interfaces, which
`mp def` gives per function: its contract with its declared charge and stack (`ExportIfaceOk`) and
the safety of its term under every meaning of the callees that meets their postconditions
(`MpDef.LSafe.Statement`). `SrcLinkI` collects these facts with the order of the source modules,
`RootSrcI` says what the root of the last source module is, `partsLink` gives the parts' `LinkSrcI`
from them, and `partsRoot` gives the parts' `RootOfI`. `Mod.checkModule` refuses a module that gives
one function two interfaces or whose inline function calls one not defined before it, so a part's
imports resolve to earlier parts. The link refuses two exports of one name, so each import of a
part means the one export of its name, and each member's part means what its member does.

## Theorem map

- `FLib.sem_meets`: a library's meaning meets its imports' postconditions and the trivial one at
  each own member (`FLib.posts`), from `FLib.sem_halts`.
- `ownSafe_of_lsafe`: a module whose bodies are each safe under every meaning of their callees that
  meets their postconditions (`PartFnI.lsafe`) meets its obligations (`OwnSafe`), from
  `FLib.sem_meets` and `FEnv.Meets.pull`.
- `exportPart`: a module's export is the export of its member's part, with the same interface, from
  `checkModule_membersOk`, `FLib.body_of_name`, `FMem.mem_all` and `memberAt_of_mem`.
- `partImports`: an import of a part is an import of its module or an earlier part's export, from
  `FLib.body_callees_after`, `inlCallees_after` and `FMem.all_pairwise`, because a function's
  callees are defined before it and the parts follow definition order.
- `flatMap_split` and `partsResolve`: the parts resolve their imports in order, from `partImports`
  and `exportPart`.
- `partsLink`: the parts fit together (`LinkSrcI`), from `partsResolve`, `PartFnI.contract` and
  `ownSafe_of_lsafe`.
- `means_unique`: two exports of the parts that one import resolves to mean the same, from
  `export_unique`, when the parts' export names are distinct.
- `memberPart_heq` and `rootPart_heq`: a member's part means what its member does, and a root's
  facts carry over to its part, when each import of the part means what the member it stands for
  does, from `calleeIfaces_heq`, `FLib.sem_get_body` and `rootIs_heq`.
- `partsMean`: each member's part means at the parts' link what its member means at `srcSems`, the
  sources' meaning that gives each import the meaning of the part exporting it, by strong
  induction in link order on `calleeMeans` and `memberPart_heq`.
- `partsRoot`: the root of the last part is the program (`RootOfI`), from `partsMean`,
  `means_unique`, `partsLink` and `rootPart_heq`.
-/

namespace Millipede

/-- The postconditions of the members of `fnSigs` read through a renaming into `fnSigs'`. -/
def PostEnv.pull {fnSigs' : List FSig} (posts : PostEnv fnSigs') :
    {fnSigs : List FSig} → FRen fnSigs fnSigs' → PostEnv fnSigs
  | _, .nil => .nil
  | _, .cons m fnRen => .cons (posts.get m) (posts.pull fnRen)

theorem PostEnv.pull_get {fnSigs fnSigs' : List FSig} (posts : PostEnv fnSigs') (fnRen : FRen fnSigs fnSigs')
    {s : FSig} (m : FMem s fnSigs) : (posts.pull fnRen).get m = posts.get (fnRen.get m) := by
  induction m with
  | here => cases fnRen; rfl
  | there k ih => cases fnRen; exact ih _

/-- An environment that meets postconditions meets them read through a renaming. -/
theorem FEnv.Meets.pull {fnSigs fnSigs' : List FSig} {calleeSems : FEnv fnSigs'} {posts : PostEnv fnSigs'}
    (h : calleeSems.Meets posts) (fnRen : FRen fnSigs fnSigs') : (calleeSems.pull fnRen).Meets (posts.pull fnRen) :=
  ⟨h.1.pull fnRen, fun m env w hr => by
    rw [PostEnv.pull_get, FEnv.pull_get]; exact h.2 _ env w hr⟩

/-- The postconditions of a library's members over the imports' `posts`: each import's own, and
the postcondition that always holds at each own member. -/
def FLib.posts {importSigs : List FSig} (posts : PostEnv importSigs) :
    {fnSigs : List FSig} → FLib importSigs fnSigs → PostEnv fnSigs
  | _, .nil => posts
  | _, .cons L _ _ _ _ => .cons (fun _ _ _ => True) (FLib.posts posts L)

/-- A library's meaning meets its imports' postconditions and the trivial one at each own member
when the imports' meaning meets theirs. -/
theorem FLib.sem_meets (oracle : Oracle) {importSigs : List FSig} {calleeSems : FEnv importSigs}
    {posts : PostEnv importSigs} (h : calleeSems.Meets posts) :
    {fnSigs : List FSig} → (L : FLib importSigs fnSigs) → (L.sem oracle calleeSems).Meets (L.posts posts)
  | _, .nil => h
  | _, .cons L _ _ _ _ => ⟨FLib.sem_halts oracle h.1 (.cons L _ _ _ _), fun m env w hr => by
      cases m with
      | here => trivial
      | there m => exact (FLib.sem_meets oracle h L).2 m env w hr⟩

end Millipede

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## The facts of each function -/

/-- The facts of the functions of a part (proof-only evidence). A member's part holds one function
over its callees' interfaces, so these are that function's: its contract, and the safety of its term
under every meaning of its callees that meets their postconditions, which `mp def` proves as
`f.lsafe`. The root's part has no function and no export. -/
structure PartFnI (p : ModSrcI) : Prop where
  /-- each export meets its interface within its declared charge and stack -/
  contract : ∀ e ∈ p.exports, ExportIfaceOk p e
  /-- each body is safe at every meaning of its callees that meets their postconditions -/
  lsafe : ∀ {s : FSig} (n : FMem s p.ownSigs) (B : BodyAt p.ownSigs s), p.own.body n = some B →
    MpDef.LSafe.Statement B.body s.req ((p.own.posts p.posts).pull B.fnRen)

/-- A module whose bodies are each safe at every meaning of their callees that meets their
postconditions meets its obligations at every meaning of its imports that meets theirs, because
its own meaning meets the imports' postconditions and the trivial one at each own member. -/
theorem ownSafe_of_lsafe {p : ModSrcI} (h : PartFnI p) (calleeSems : Oracle → FEnv (IfaceConv.sigs p.imports))
    (hm : ∀ oracle, (calleeSems oracle).Meets p.posts) : OwnSafe p calleeSems :=
  fun n B hb oracle env w _ hr =>
    h.lsafe n B hb oracle _ ((FLib.sem_meets oracle (hm oracle) p.own).pull B.fnRen) env w hr

/-- The charge of one call of each function of module `m` that its root's part counts: the
declared charge of the interface of each own member (`ModSrcI.memberIface`) and of each import. -/
def _root_.Millipede.ModSrcI.ifaceCosts (m : ModSrcI) : CostEnv m.ownSigs :=
  (m.calleeIfaces (FRen.id m.ownSigs)).2 ▸ IfaceConv.costs (m.calleeIfaces (FRen.id m.ownSigs)).1

/-- The stack bytes of one call of each function of module `m` that its root's part counts, which
the interfaces declare as `ModSrcI.ifaceCosts` does charges. -/
def _root_.Millipede.ModSrcI.ifaceStacks (m : ModSrcI) : StackEnv m.ownSigs :=
  (m.calleeIfaces (FRen.id m.ownSigs)).2 ▸ IfaceConv.stacks (m.calleeIfaces (FRen.id m.ownSigs)).1

/-- Each function that module `m` inlines calls only imports and functions defined before it, which
come after it in the module's signatures. -/
def InlOrdered (m : ModSrcI) : Prop :=
  ∀ e ∈ m.inl, ∀ c ∈ e.body.fnRen.toList, e.mem.idx < c.2.idx ∨ (m.own.locate c.2).isLeft

/-- The source modules `ms` fit together, given the facts of their functions (proof-only evidence):
each import resolves to an export of an earlier module, and every part of every module has the
facts of its functions. -/
structure SrcLinkI (ms : List ModSrcI) : Prop where
  /-- each import resolves to an export of an earlier module -/
  resolves : ∀ i (hi : i < ms.length), ∀ x ∈ ms[i].imports,
    ∃ j, ∃ hj : j < i, ResolvesIn x (ms[j]'(Nat.lt_trans hj hi))
  /-- the functions of each part meet their contracts and are safe -/
  fns : ∀ m ∈ ms, ∀ p ∈ m.parts, PartFnI p

/-- The last of the source modules `ms` holds a root that program `p` is at every meaning of the
link of the sources (proof-only evidence), as `RootOfI` says, with each own function and import
charged what its interface declares, as the root's part charges them. -/
structure RootSrcI (ms : List ModSrcI) (p : Program) : Prop where
  /-- the last module holds a root that `p` runs as at every meaning of the link -/
  last : ∃ (i : Nat) (hi : i < ms.length) (r : LibRootI ms[i].ownSigs), i + 1 = ms.length ∧
    ms[i].root = some r ∧
    ∀ S, LinkMeaning ms S → (∀ j (hj : j < ms.length) oracle, (S j hj oracle).Meets ms[j].posts) →
      RootIs r (fun oracle => ms[i].own.sem oracle (S i hi oracle)) ms[i].ifaceCosts ms[i].ifaceStacks p ∧
        ∀ oracle, r.Safe oracle (ms[i].own.sem oracle (S i hi oracle))
  /-- the program's obligations hold -/
  safe : p.Safe

/-! ## The facts of the parts -/

/-! ## The imports of a module's parts -/

/-- The members that a renaming moved past a new head reaches are its own, each one further. -/
theorem _root_.Millipede.FRen.toList_weaken {s' : FSig} : {fnSigs fnSigs' : List FSig} → (fnRen : FRen fnSigs fnSigs') →
    (fnRen.weaken (s' := s')).toList = fnRen.toList.map fun c => ⟨c.1, .there c.2⟩
  | _, _, .nil => rfl
  | _, _, .cons _ fnRen => by simp [FRen.weaken, FRen.toList, FRen.toList_weaken fnRen]

theorem _root_.Millipede.FRen.toList_append {fnSigs' more : List FSig} : {fnSigs : List FSig} →
    (fnRen : FRen fnSigs fnSigs') → (other : FRen more fnSigs') →
    (fnRen.append other).toList = fnRen.toList ++ other.toList
  | _, .nil, _ => rfl
  | _, .cons _ fnRen, other => by simp [FRen.append, FRen.toList, FRen.toList_append fnRen other]

theorem _root_.Millipede.FRen.toList_ofList {fnSigs' : List FSig} :
    (cs : List ((s : FSig) × FMem s fnSigs')) → (FRen.ofList cs).toList = cs
  | [] => rfl
  | _ :: cs => by simp [FRen.ofList, FRen.toList, FRen.toList_ofList cs]

/-- Each callee of a library's body is defined before it, so it comes after it in the signatures. -/
theorem _root_.Millipede.FLib.body_callees_after {importSigs : List FSig} : {fnSigs : List FSig} → {s : FSig} →
    (L : FLib importSigs fnSigs) → (mem : FMem s fnSigs) → {B : BodyAt fnSigs s} → L.body mem = some B →
    ∀ c ∈ B.fnRen.toList, mem.idx < c.2.idx
  | _, _, .nil, _, _, h => by simp [FLib.body] at h
  | _, _, .cons _ _ _ _ _, .here, _, h => by
    simp only [FLib.body, Option.some.injEq] at h; subst h
    simp [FRen.toList_weaken, FMem.idx]
  | _, _, .cons L _ _ _ _, .there mem, _, h => by
    simp only [FLib.body, Option.map_eq_some_iff] at h
    obtain ⟨B, hB, rfl⟩ := h
    intro c hc
    simp only [BodyAt.weaken, FRen.toList_weaken, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    have := FLib.body_callees_after L mem hB c' hc'
    simp only [FMem.idx]; omega

/-- A member that a library locates as an own function of name `n` has that name. -/
theorem _root_.Millipede.FLib.name_of_locate {importSigs : List FSig} : {fnSigs : List FSig} → {s : FSig} →
    (L : FLib importSigs fnSigs) → (mem : FMem s fnSigs) → {n : String} → L.locate mem = .inr n →
    L.name? mem = some n
  | _, _, .nil, _, _, h => by simp [FLib.locate] at h
  | _, _, .cons _ _ _ _ _, .here, _, h => by simpa [FLib.locate, FLib.name?] using h
  | _, _, .cons L _ _ _ _, .there mem, _, h => FLib.name_of_locate L mem h

theorem _root_.Millipede.IfaceConv.at_mem : (xs : List IfaceConv) → {s : FSig} → (i : FMem s (IfaceConv.sigs xs)) →
    (IfaceConv.at xs i).1 ∈ xs
  | _ :: _, _, .here => List.mem_cons_self
  | _ :: xs, _, .there i => List.mem_cons_of_mem _ (IfaceConv.at_mem xs i)

/-- A function of a library with a body comes before each import in the library's signatures. -/
theorem _root_.Millipede.FLib.idx_lt_of_locate {importSigs : List FSig} : {fnSigs : List FSig} → {s s' : FSig} →
    (L : FLib importSigs fnSigs) → (mem : FMem s fnSigs) → {B : BodyAt fnSigs s} → L.body mem = some B →
    (c : FMem s' fnSigs) → {i : FMem s' importSigs} → L.locate c = .inl i → mem.idx < c.idx
  | _, _, _, .nil, _, _, h, _, _, _ => by simp [FLib.body] at h
  | _, _, _, .cons _ _ _ _ _, _, _, _, .here, _, hl => by simp [FLib.locate] at hl
  | _, _, _, .cons _ _ _ _ _, .here, _, _, .there _, _, _ => by simp [FMem.idx]
  | _, _, _, .cons L _ _ _ _, .there mem, _, h, .there c, _, hl => by
    simp only [FLib.body, Option.map_eq_some_iff] at h
    obtain ⟨B, hB, -⟩ := h
    have := FLib.idx_lt_of_locate L mem hB c hl
    simp only [FMem.idx]; omega

/-- An interface of a callee of a module is an import of the module or the interface of an own
function with a name. -/
theorem ifaceAt_cases (m : ModSrcI) {s : FSig} (c : FMem s m.ownSigs) :
    (m.ifaceAt c).1 ∈ m.imports ∨ ∃ n, m.own.name? c = some n ∧ (m.ifaceAt c).1 = (m.memberIface c n).1 := by
  unfold ModSrcI.ifaceAt
  split
  · exact .inl (IfaceConv.at_mem _ _)
  · rename_i n hn; exact .inr ⟨n, FLib.name_of_locate _ _ hn, rfl⟩

theorem calleeIfaces_mem (m : ModSrcI) : {bodySigs : List FSig} → (fnRen : FRen bodySigs m.ownSigs) →
    ∀ x ∈ (m.calleeIfaces fnRen).1, ∃ c ∈ fnRen.toList, x = (m.ifaceAt c.2).1
  | _, .nil => by simp [ModSrcI.calleeIfaces]
  | _, .cons c fnRen => by
    intro x hx
    simp only [ModSrcI.calleeIfaces, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨⟨_, c⟩, List.mem_cons_self, rfl⟩
    · obtain ⟨c', hc', rfl⟩ := calleeIfaces_mem m fnRen x hx
      exact ⟨c', List.mem_cons_of_mem _ hc', rfl⟩

/-- The interface of an own function resolves to the export of its part. -/
theorem memberIface_resolves (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (n : String) (B : BodyAt m.ownSigs s) :
    ResolvesIn (m.memberIface mem n).1 (m.memberPart mem n B) := by
  exact ⟨_, List.mem_filter.2 ⟨List.mem_singleton_self _, rfl⟩, IfaceDecl.Implies.refl _, rfl⟩

/-- The part of an own function with a name and a body is among the parts that a list of members
gives. -/
theorem memberPart_mem_filterMap (m : ModSrcI) {L : List ((s : FSig) × FMem s m.ownSigs)} {s : FSig}
    {mem : FMem s m.ownSigs} (hm : ⟨s, mem⟩ ∈ L) {n : String} (hn : m.own.name? mem = some n)
    {B : BodyAt m.ownSigs s} (hB : m.own.body mem = some B) :
    m.memberPart mem n B ∈ L.filterMap fun ⟨_, mem⟩ => match m.own.name? mem, m.own.body mem with
      | some n, some B => some (m.memberPart mem n B)
      | _, _ => none :=
  List.mem_filterMap.2 ⟨_, hm, by simp only [hn, hB]⟩

/-- The members of a signature list come in increasing index. -/
theorem _root_.Millipede.FMem.all_pairwise : (fnSigs : List FSig) →
    (FMem.all fnSigs).Pairwise fun a b => a.2.idx < b.2.idx
  | [] => .nil
  | _ :: fnSigs => by
    simp only [FMem.all, List.pairwise_cons, List.mem_map, List.pairwise_map]
    refine ⟨?_, (FMem.all_pairwise fnSigs).imp fun h => by simp [FMem.idx, h]⟩
    rintro _ ⟨c, -, rfl⟩; simp [FMem.idx]

/-- An element of a list that `filterMap` keeps sits after what the elements before it give. -/
theorem filterMap_split {α β : Type _} (g : α → Option β) {q : β} {after : List β} :
    (L : List α) → (before : List β) → L.filterMap g = before ++ q :: after →
    ∃ L1 a L2, L = L1 ++ a :: L2 ∧ g a = some q ∧ before = L1.filterMap g
  | [], before, h => by simp at h
  | a :: L, before, h => by
    cases hg : g a with
    | none =>
      rw [List.filterMap_cons_none hg] at h
      obtain ⟨L1, b, L2, rfl, hb, rfl⟩ := filterMap_split g L before h
      exact ⟨a :: L1, b, L2, rfl, hb, by simp [hg]⟩
    | some r =>
      rw [List.filterMap_cons_some hg] at h
      cases before with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨[], a, L, rfl, hg, rfl⟩
      | cons b before =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨L1, c, L2, rfl, hc, rfl⟩ := filterMap_split g L before h
        exact ⟨a :: L1, c, L2, rfl, hc, by simp [hg]⟩

/-- The table of a module's inline functions gives, at a member, a body whose callees are those of
the inline function of that member. -/
theorem InlFn.at?_toList {fnSigs : List FSig} (e : InlFn fnSigs) {s : FSig} (mem : FMem s fnSigs)
    {B : BodyAt fnSigs s} (h : e.at? mem = some B) : e.mem.idx = mem.idx ∧ B.fnRen.toList = e.body.fnRen.toList := by
  obtain ⟨mem', body⟩ := e
  unfold InlFn.at? at h
  split at h
  · rename_i hi
    obtain ⟨rfl, hm⟩ := Sigma.mk.inj (FMem.eq_of_idx mem' mem hi)
    cases hm; cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- The callees of the inline bodies that a part of a body with callees `fnRen` imports come after
one of those callees, when each inline function calls only functions defined before it. -/
theorem inlCallees_after {m : ModSrcI} (hio : InlOrdered m) {bodySigs : List FSig} (fnRen : FRen bodySigs m.ownSigs) :
    ∀ c ∈ m.inlCallees fnRen, ∃ c0 ∈ fnRen.toList, c0.2.idx < c.2.idx ∨ (m.own.locate c.2).isLeft := by
  -- the fold keeps only callees of inline bodies
  have fold : ∀ (inner acc : List ((s : FSig) × FMem s m.ownSigs)), ∀ c ∈ inner.foldl
      (fun acc c => if (fnRen.toList ++ acc).any (·.2.idx == c.2.idx) then acc else acc ++ [c]) acc,
      c ∈ acc ∨ c ∈ inner := by
    intro inner
    induction inner with
    | nil => intro acc c hc; exact .inl hc
    | cons d inner ih =>
      intro acc c hc
      rcases ih _ c hc with hc | hc
      · dsimp only at hc
        split at hc
        · exact .inl hc
        · rcases List.mem_append.1 hc with hc | hc
          · exact .inl hc
          · exact .inr (by simp_all)
      · exact .inr (List.mem_cons_of_mem _ hc)
  intro c hc
  rcases fold _ [] c hc with hc | hc
  · cases hc
  obtain ⟨c0, hc0, hc⟩ := List.mem_flatMap.1 hc
  cases hT : InlTable.ofList m.inl c0.2 with
  | none => simp [hT] at hc
  | some B =>
    simp only [hT, Option.map_some, Option.getD_some] at hc
    obtain ⟨e, he, hat⟩ := List.exists_of_findSome?_eq_some hT
    obtain ⟨hi, hl⟩ := InlFn.at?_toList e c0.2 hat
    rw [hl] at hc
    exact ⟨c0, hc0, hi ▸ hio e he c hc⟩

/-- Each own function's interface of a module that passed its checks names its member at the
convention its types give. -/
theorem checkModule_membersOk {m : ModSrcI} (h : Mod.checkModule m = .ok ()) :
    ∀ e ∈ m.members, memberOk m e = true := by
  intro e he
  cases hf : m.members.find? (fun x => !memberOk m x) with
  | none => simpa using List.find?_eq_none.1 hf e he
  | some e2 =>
    exfalso
    simp only [Mod.checkModule, hf] at h
    split at h <;> (try split at h) <;> simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A module that passed its checks gives each own function at most one interface. -/
theorem checkModule_distinct {m : ModSrcI} (h : Mod.checkModule m = .ok ()) :
    (m.members.map (·.mem.idx)).Nodup := by
  refine Classical.byContradiction fun hn => ?_
  simp only [Mod.checkModule] at h
  repeat (first | split at h | simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])

/-- Each inline function of a module that passed its checks calls only functions defined before it. -/
theorem checkModule_inlOrdered {m : ModSrcI} (h : Mod.checkModule m = .ok ()) : InlOrdered m := by
  intro e he c hc
  cases hf : m.inl.find? (fun e => !e.body.fnRen.toList.all fun c =>
      e.mem.idx < c.2.idx || (m.own.locate c.2).isLeft) with
  | none => have := List.find?_eq_none.1 hf e he; simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this; exact this c hc
  | some e2 =>
    exfalso
    simp only [Mod.checkModule, hf] at h
    repeat (first | split at h | simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])

/-- A member of a library with a name has a body. -/
theorem _root_.Millipede.FLib.body_of_name {importSigs : List FSig} : {fnSigs : List FSig} → {s : FSig} →
    (L : FLib importSigs fnSigs) → (mem : FMem s fnSigs) → {n : String} → L.name? mem = some n →
    ∃ B, L.body mem = some B
  | _, _, .nil, _, _, h => by simp [FLib.name?] at h
  | _, _, .cons _ _ _ _ _, .here, _, _ => ⟨_, rfl⟩
  | _, _, .cons L _ _ _ _, .there mem, _, h => by
    obtain ⟨B, hB⟩ := FLib.body_of_name L mem h
    exact ⟨B.weaken, by simp [FLib.body, hB]⟩

/-- Every member of a signature list is among `FMem.all`. -/
theorem _root_.Millipede.FMem.mem_all : {fnSigs : List FSig} → {s : FSig} → (mem : FMem s fnSigs) → ⟨s, mem⟩ ∈ FMem.all fnSigs
  | _ :: _, _, .here => by simp [FMem.all]
  | _ :: _, _, .there mem => by
    simp only [FMem.all, List.mem_cons, List.mem_map]
    exact .inr ⟨_, FMem.mem_all mem, rfl⟩

/-- The interface of an own function is the one at its index when no two interfaces name the same
function. -/
theorem memberAt_of_mem {m : ModSrcI} (hd : (m.members.map (·.mem.idx)).Nodup) {e : MemberI m.ownSigs}
    (he : e ∈ m.members) : m.memberAt e.mem.idx = some e := by
  unfold ModSrcI.memberAt
  obtain ⟨as, bs, hab⟩ := List.append_of_mem he
  rw [hab] at hd ⊢
  rw [List.find?_append]
  have : as.find? (·.mem.idx == e.mem.idx) = none := by
    rw [List.find?_eq_none]
    intro x hx hxe
    simp only [List.map_append, List.map_cons, List.nodup_append, List.mem_map, List.mem_cons] at hd
    exact hd.2.2 _ ⟨x, hx, rfl⟩ _ (.inl (by simpa using hxe)) rfl
  simp [this]

/-- Each export of a module that passed its checks is the export of one of its parts, with the same interface: the part of the export's member, whose
interface is the member's own, because an exported member keeps its name and declared ceilings. -/
theorem exportPart {m : ModSrcI} (hc : Mod.checkModule m = .ok ())
    {e : MemberI m.ownSigs} (he : e ∈ m.exports) : ∃ q ∈ m.parts,
      (∃ B, m.own.body e.mem = some B ∧ q = m.memberPart e.mem e.conv.decl.name B) ∧
      ∃ e' ∈ q.exports, e'.conv = e.conv := by
  have hd := checkModule_distinct hc
  have hm : e ∈ m.members := (List.mem_filter.1 he).1
  have hx : e.exported = true := by simpa using (List.mem_filter.1 he).2
  have hok := checkModule_membersOk hc e hm
  simp only [memberOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨B, hB⟩ := FLib.body_of_name m.own e.mem hok.1.1
  -- the part of `e`'s member exports `e`'s interface
  refine ⟨m.memberPart e.mem e.conv.decl.name B, ?_, ⟨B, hB, rfl⟩, _,
    (by simp only [ModSrcI.exports, ModSrcI.memberPart, List.filter_cons_of_pos, List.filter_nil]; exact List.mem_singleton_self _), ?_⟩
  · unfold ModSrcI.parts
    refine List.mem_append_left _ (List.mem_filterMap.2 ⟨⟨_, e.mem⟩, List.mem_reverse.2 (FMem.mem_all _), ?_⟩)
    simp only [hok.1.1, hB]
  · have hsym : m.memberSym e.conv.decl.name = e.conv.decl.name := by
      have hany : (m.exports.any fun x => x.conv.decl.name == e.conv.decl.name) = true :=
        List.any_eq_true.2 ⟨e, he, by simp⟩
      simp [ModSrcI.memberSym, hany]
    simp only [ModSrcI.memberIface]
    split
    · rename_i e2 he2
      rw [memberAt_of_mem hd hm] at he2
      cases he2
      rw [hsym, ite_eq_left hx, ite_eq_left hx]
    · rename_i he2
      rw [memberAt_of_mem hd hm] at he2
      cases he2

/-- Each import of a part of a module whose inline functions call only functions defined before them
is an import of the module or resolves to the export of a part before it: the parts follow the
order in which the module defines its functions, and a function's callees, and the callees of the
inline bodies it calls, are defined before it. -/
theorem partImports {m : ModSrcI} (hio : InlOrdered m) {before after : List ModSrcI} {q : ModSrcI}
    (hp : m.parts = before ++ q :: after) : ∀ x ∈ q.imports, x ∈ m.imports ∨ ∃ q' ∈ before, ResolvesIn x q' := by
  let g : ((s : FSig) × FMem s m.ownSigs) → Option ModSrcI := fun ⟨_, mem⟩ =>
    match m.own.name? mem, m.own.body mem with
    | some n, some B => some (m.memberPart mem n B)
    | _, _ => none
  -- a callee among `L` is an import or resolves to its part among those that `L` gives
  have callee : ∀ (L : List ((s : FSig) × FMem s m.ownSigs)) (c : (s : FSig) × FMem s m.ownSigs), c ∈ L →
      (m.ifaceAt c.2).1 ∈ m.imports ∨ ∃ q' ∈ L.filterMap g, ResolvesIn (m.ifaceAt c.2).1 q' := by
    intro L c hc
    rcases ifaceAt_cases m c.2 with h | ⟨n, hn, h⟩
    · exact .inl h
    · obtain ⟨B, hB⟩ := FLib.body_of_name m.own c.2 hn
      exact .inr ⟨_, memberPart_mem_filterMap m hc hn hB, by rw [h]; exact memberIface_resolves m c.2 n B⟩
  -- the root's part imports every function of the module, whose parts are all before it
  have root : ∀ r, q = m.rootPart r → before = (FMem.all m.ownSigs).reverse.filterMap g →
      ∀ x ∈ q.imports, x ∈ m.imports ∨ ∃ q' ∈ before, ResolvesIn x q' := by
    rintro r rfl rfl x hx
    obtain ⟨c, -, rfl⟩ := calleeIfaces_mem m _ x hx
    exact callee _ c (List.mem_reverse.2 (FMem.mem_all c.2))
  unfold ModSrcI.parts at hp
  rcases List.append_eq_append_iff.1 hp with ⟨a', rfl, hR⟩ | ⟨c', hA, hR⟩
  · cases hr : m.root <;> rw [hr] at hR
    · simp at hR
    · cases a' with
      | nil => simp only [Option.map_some, Option.toList_some, List.nil_append, List.cons.injEq] at hR
               exact root _ hR.1.symm (List.append_nil _)
      | cons _ _ => simp at hR
  cases c' with
  | nil =>
    cases hr : m.root <;> rw [hr] at hR
    · simp at hR
    · simp only [Option.map_some, Option.toList_some, List.nil_append, List.cons.injEq] at hR
      exact root _ hR.1 (hA.trans (List.append_nil _)).symm
  | cons d c'' =>
    -- a member's part: its callees come after the member, so their parts are before its own
    simp only [List.cons_append, List.cons.injEq] at hR
    obtain ⟨rfl, -⟩ := hR
    obtain ⟨L1, ⟨s, mem⟩, L2, hL, hga, rfl⟩ := filterMap_split g _ before hA
    simp only [g] at hga
    split at hga
    · rename_i n B hn hB
      cases hga
      intro x hx
      obtain ⟨c, hc, rfl⟩ := calleeIfaces_mem m _ x hx
      have after : mem.idx < c.2.idx := by
        rw [FRen.toList_append, FRen.toList_ofList, List.mem_append] at hc
        rcases hc with hc | hc
        · exact FLib.body_callees_after m.own mem hB c hc
        · obtain ⟨c0, hc0, hlt | himp⟩ := inlCallees_after hio B.fnRen c hc
          · have := FLib.body_callees_after m.own mem hB c0 hc0
            omega
          · cases hl : m.own.locate c.2 with
            | inl i => exact FLib.idx_lt_of_locate m.own mem hB c.2 hl
            | inr n => simp [hl] at himp
      -- the members come in decreasing index, so `c` is among those before `mem`
      have hpw := List.pairwise_reverse.2 (FMem.all_pairwise m.ownSigs)
      have hcm : c ∈ L1 ++ ⟨s, mem⟩ :: L2 := hL ▸ List.mem_reverse.2 (FMem.mem_all c.2)
      rw [hL, List.pairwise_append, List.pairwise_cons] at hpw
      rcases List.mem_append.1 hcm with hc1 | hc2
      · exact callee L1 c hc1
      · rcases List.mem_cons.1 hc2 with rfl | hc2
        · exact absurd after (Nat.lt_irrefl _)
        · have := hpw.2.1.1 c hc2; dsimp only at this; omega
    · cases hga

/-- An element of a flattened list sits in the list of one element `k`, after what the lists of the
elements before `k` and its own elements before it hold. -/
theorem flatMap_split {α β : Type _} (f : α → List β) {q : β} {after : List β} :
    (ms : List α) → (before : List β) → ms.flatMap f = before ++ q :: after →
    ∃ k, ∃ hk : k < ms.length, ∃ before' after', f ms[k] = before' ++ q :: after' ∧
      before = (ms.take k).flatMap f ++ before'
  | [], before, h => by simp at h
  | a :: ms, before, h => by
    rw [List.flatMap_cons, List.append_eq_append_iff] at h
    rcases h with ⟨rest, rfl, h⟩ | ⟨c, hc, h⟩
    · obtain ⟨k, hk, b, a', hk', rfl⟩ := flatMap_split f ms rest h
      exact ⟨k + 1, by simpa using hk, b, a', hk', by simp⟩
    · cases c with
      | nil =>
        obtain ⟨k, hk, b, a', hk', hb⟩ := flatMap_split f ms [] (by simpa using h.symm)
        exact ⟨k + 1, by simpa using hk, b, a', hk', by simp [hc, ← hb]⟩
      | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨0, by simp, before, cs, by simpa using hc, by simp⟩

/-- The parts of source modules that passed their checks resolve each import to an export of an
earlier part when the sources resolve theirs. An import of a part is an earlier part's export
(`partImports`), or an import of its module, which resolves to an export of an earlier module, the
export of one of that module's parts (`exportPart`). -/
theorem partsResolve {ms : List ModSrcI} (hc : ∀ m ∈ ms, Mod.checkModule m = .ok ()) (hs : SrcLinkI ms) :
    ∀ i (hi : i < (ms.flatMap ModSrcI.parts).length), ∀ x ∈ (ms.flatMap ModSrcI.parts)[i].imports,
      ∃ j, ∃ hj : j < i, ResolvesIn x ((ms.flatMap ModSrcI.parts)[j]'(Nat.lt_trans hj hi)) := by
  intro i hi x hx
  -- it suffices to find a part before part `i` that exports what `x` resolves to
  suffices h : ∃ q' ∈ (ms.flatMap ModSrcI.parts).take i, ResolvesIn x q' by
    obtain ⟨q', hq', hr⟩ := h
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hq'
    exact ⟨j, by omega, hr⟩
  have hsplit : ms.flatMap ModSrcI.parts = (ms.flatMap ModSrcI.parts).take i ++
      (ms.flatMap ModSrcI.parts)[i] :: (ms.flatMap ModSrcI.parts).drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  obtain ⟨k, hk, before, after, hpk, hX⟩ := flatMap_split ModSrcI.parts ms _ hsplit
  rw [hX]
  rcases partImports (checkModule_inlOrdered (hc _ (List.getElem_mem hk))) hpk x hx with
    hx | ⟨q', hq', hr⟩
  · -- an import of the module resolves to an export of an earlier module, which one of its parts exports
    obtain ⟨j, hj, e, he, hR⟩ := hs.resolves k hk x hx
    have hjm : ms[j] ∈ ms.take k := List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
    obtain ⟨q, hq, -, e', he', hconv⟩ := exportPart (hc _ (List.getElem_mem _)) he
    refine ⟨q, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hjm, hq⟩), e', he', ?_⟩
    simp only [ResolvesTo, hconv]; exact hR
  · exact ⟨q', List.mem_append_right _ hq', hr⟩

/-- The parts of source modules that passed their checks fit together when the sources fit together
and the facts of their functions hold: the parts resolve their imports in order (`partsResolve`),
and each part's exports meet their contracts and its bodies are safe by the facts of its functions
(`ownSafe_of_lsafe`). -/
theorem partsLink {ms : List ModSrcI} (hc : ∀ m ∈ ms, Mod.checkModule m = .ok ()) (hs : SrcLinkI ms) :
    LinkSrcI (ms.flatMap ModSrcI.parts) := by
  -- every part has the facts of its functions
  have fns : ∀ q ∈ ms.flatMap ModSrcI.parts, PartFnI q := fun q hq => by
    obtain ⟨m, hm, hq⟩ := List.mem_flatMap.1 hq
    exact hs.fns m hm q hq
  exact ⟨partsResolve hc hs, fun q hq => (fns q hq).contract,
    fun q hq calleeSems hm => ownSafe_of_lsafe (fns q hq) calleeSems hm⟩

/-! ## The meaning of the parts

At a meaning `partSems` of the link of the parts, each import of a source module means what the one
part that exports its name means, so the sources have a meaning of their link, `srcSems`. Each
member's part means at `partSems` what its member means at `srcSems` (`partsMean`), and the root's
part sees at its imports what the root of its source module sees, so the root's facts carry over. -/

/-- A meaning read across an interface implication is the same function up to the equal types. -/
theorem transportSem_heq (x : IfaceConv) {d : IfaceDecl} (h : x.decl.Implies d)
    (sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) (oracle : Oracle) :
    x.transportSem h sem oracle ≍ sem oracle := by
  obtain ⟨⟨gname, ⟨gps, gret, greq⟩, gpost, gconv, gdecl, gcost, gstack⟩, res, outs, split, muts⟩ := x
  obtain ⟨dname, ⟨dps, dret, dreq⟩, dpost, dconv, ddecl, dcost, dstack⟩ := d
  obtain ⟨-, hp, hr, -⟩ := id h
  dsimp only at hp hr
  subst hp hr
  rfl

/-- A member of a library at an import means what the imports' meaning gives that import. -/
theorem _root_.Millipede.FLib.sem_get_locate (oracle : Oracle) {importSigs : List FSig} :
    {fnSigs : List FSig} → {s : FSig} → (L : FLib importSigs fnSigs) → (c : FMem s fnSigs) →
    {i : FMem s importSigs} → L.locate c = .inl i → ∀ calleeSems, (L.sem oracle calleeSems).get c = calleeSems.get i
  | _, _, .nil, _, _, h, _ => by simp only [FLib.locate, Sum.inl.injEq] at h; subst h; rfl
  | _, _, .cons _ _ _ _ _, .here, _, h, _ => by simp [FLib.locate] at h
  | _, _, .cons L _ _ _ _, .there c, _, h, calleeSems => FLib.sem_get_locate oracle L c h calleeSems

/-- A member of a library with a body means the body at the library's meaning of its callees. -/
theorem _root_.Millipede.FLib.sem_get_body (oracle : Oracle) {importSigs : List FSig} :
    {fnSigs : List FSig} → {s : FSig} → (L : FLib importSigs fnSigs) → (c : FMem s fnSigs) →
    {B : BodyAt fnSigs s} → L.body c = some B → ∀ calleeSems, (L.sem oracle calleeSems).get c =
      fun env w => B.body.denote oracle ((L.sem oracle calleeSems).pull B.fnRen) env w
  | _, _, .nil, _, _, h, _ => by simp [FLib.body] at h
  | _, _, .cons _ _ _ _ _, .here, _, h, _ => by
    simp only [FLib.body, Option.some.injEq] at h; subst h
    simp only [FLib.sem, FEnv.get, FEnv.pull_weaken]
  | _, _, .cons L _ _ _ _, .there c, _, h, calleeSems => by
    simp only [FLib.body, Option.map_eq_some_iff] at h
    obtain ⟨B, hB, rfl⟩ := h
    simp only [FLib.sem, FEnv.get, BodyAt.weaken, FEnv.pull_weaken]
    exact FLib.sem_get_body oracle L c hB calleeSems

/-- An environment built one member per interface gives at each member that member's meaning. -/
theorem _root_.Millipede.FEnv.ofMem_get (oracle : Oracle) : (xs : List IfaceConv) →
    (F : ∀ x ∈ xs, Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → {s : FSig} →
    (i : FMem s (IfaceConv.sigs xs)) → (FEnv.ofMem xs F oracle).get i ≍ F _ (IfaceConv.at_mem xs i) oracle
  | _ :: _, _, _, .here => HEq.rfl
  | _ :: xs, _, _, .there i => FEnv.ofMem_get oracle xs _ i

/-- Every environment of a nonempty list is a head and a tail. -/
theorem _root_.Millipede.FEnv.exists_cons {s : FSig} {fnSigs : List FSig} (Z : FEnv (s :: fnSigs)) :
    ∃ f Z', Z = .cons f Z' := by cases Z; exact ⟨_, _, rfl⟩

theorem _root_.Millipede.FEnv.cons_heq {s s' : FSig} {fnSigs fnSigs' : List FSig} (hs : s = s')
    (hl : fnSigs = fnSigs') {f : Env s.params → World → s.ret.carrier × World}
    {f' : Env s'.params → World → s'.ret.carrier × World} {Z : FEnv fnSigs} {Z' : FEnv fnSigs'}
    (hf : f ≍ f') (hZ : Z ≍ Z') : FEnv.cons f Z ≍ FEnv.cons f' Z' := by
  subst hs hl; cases hf; cases hZ; rfl

theorem _root_.Millipede.FEnv.pull_heq {fnSigs fnSigs' bodySigs : List FSig} (h : fnSigs = fnSigs')
    {Z : FEnv fnSigs} {Z' : FEnv fnSigs'} {fnRen : FRen bodySigs fnSigs} {fnRen' : FRen bodySigs fnSigs'}
    (hZ : Z ≍ Z') (hR : fnRen ≍ fnRen') : Z.pull fnRen = Z'.pull fnRen' := by
  subst h; cases hZ; cases hR; rfl

/-- Reading an environment through the renaming of two lists and then back to the first list is
reading it through the first renaming. -/
theorem _root_.Millipede.FEnv.pull_append_inl {fnSigs' more : List FSig} (Z : FEnv fnSigs')
    (other : FRen more fnSigs') : {bodySigs : List FSig} → (fnRen : FRen bodySigs fnSigs') →
    (Z.pull (fnRen.append other)).pull (FRen.inl bodySigs more) = Z.pull fnRen
  | _, .nil => rfl
  | _, .cons c fnRen => by
    simp only [FRen.append, FRen.inl, FEnv.pull, FEnv.get, FEnv.pull_weaken, FEnv.pull_append_inl Z other fnRen]

theorem _root_.Millipede.FEnv.get_heq_here {s s' : FSig} {fnSigs : List FSig} (h : s' = s)
    (f : Env s.params → World → s.ret.carrier × World) (Z : FEnv fnSigs) (c : FMem s' (s :: fnSigs))
    (hc : c ≍ (FMem.here : FMem s (s :: fnSigs))) : (FEnv.cons f Z).get c ≍ f := by
  subst h; cases hc; rfl

/-- The environment of the interfaces of a body's callees means at each callee what the module's
meaning `sems` gives it, when each meaning of which `P` holds at the interface of a member is that
member's. -/
theorem calleeIfaces_heq (m : ModSrcI)
    {P : ∀ x : IfaceConv, (Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → Prop}
    (sems : Oracle → FEnv m.ownSigs)
    (hP : ∀ {s : FSig} (c : FMem s m.ownSigs) f, P (m.ifaceAt c).1 f → ∀ oracle, f oracle ≍ (sems oracle).get c) :
    {bodySigs : List FSig} → (fnRen : FRen bodySigs m.ownSigs) →
    (X : Oracle → FEnv (IfaceConv.sigs (m.calleeIfaces fnRen).1)) → FEnv.AllOf P _ X →
    ∀ oracle, X oracle ≍ (sems oracle).pull fnRen
  | _, .nil, X, _, oracle => by
    have : ∀ Z : FEnv [], Z = .nil := fun Z => by cases Z; rfl
    rw [this (X oracle)]; rfl
  | _, .cons c fnRen, X, hall, oracle => by
    obtain ⟨f, Z, hZ⟩ := FEnv.exists_cons (X oracle)
    have h1 := hP c _ hall.1 oracle
    have h2 := calleeIfaces_heq m sems hP fnRen _ hall.2 oracle
    simp only [hZ] at h1 h2 ⊢
    exact FEnv.cons_heq (m.ifaceAt c).2 (m.calleeIfaces fnRen).2 h1 h2

/-- The export of the part of member `mem` means at the part's imports' meaning `partSems` what the
member means at its module's, when each of the part's imports means what its member does: the part's
body is the member's, over the interfaces of the member's callees. -/
theorem memberPart_heq (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (n : String)
    (B : BodyAt m.ownSigs s) (hB : m.own.body mem = some B) (srcSems : Oracle → FEnv (IfaceConv.sigs m.imports))
    {P : ∀ x : IfaceConv, (Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → Prop}
    (hP : ∀ {s : FSig} (c : FMem s m.ownSigs) f, P (m.ifaceAt c).1 f →
      ∀ oracle, f oracle ≍ (m.own.sem oracle (srcSems oracle)).get c)
    (q : ModSrcI) (hq : q = m.memberPart mem n B) (partSems : Oracle → FEnv (IfaceConv.sigs q.imports))
    (hall : FEnv.AllOf P q.imports partSems) :
    ∀ e ∈ q.exports, ∀ oracle, (q.own.sem oracle (partSems oracle)).get e.mem ≍ (m.own.sem oracle (srcSems oracle)).get mem := by
  subst hq
  intro e he oracle
  -- the part's one export is its member
  simp only [ModSrcI.exports, ModSrcI.memberPart, List.filter_cons_of_pos, List.filter_nil] at he
  cases he with
  | tail _ h => cases h
  | head =>
  have hX := calleeIfaces_heq m (fun oracle => m.own.sem oracle (srcSems oracle)) hP _ partSems hall oracle
  rw [FLib.sem_get_body oracle m.own mem hB]
  refine (FEnv.get_heq_here (m.memberIface mem n).2 _ _ _ (cast_heq _ _)).trans (heq_of_eq ?_)
  -- the part reads its imports as the member reads its callees
  funext env w
  congr 1
  refine (FEnv.pull_heq (m.calleeIfaces _).2 hX ?_).trans (FEnv.pull_append_inl _ _ _)
  first | exact eqRec_heq _ _ | exact cast_heq _ _ | exact HEq.symm (eqRec_heq _ _) | simp [eq_mpr_eq_cast, cast_heq]

/-- A root's facts carry over to the same root read across equal signature lists. -/
theorem rootIs_heq {fnSigs fnSigs' : List FSig} (h : fnSigs = fnSigs') {r : LibRootI fnSigs}
    {r' : LibRootI fnSigs'} {sems : Oracle → FEnv fnSigs} {sems' : Oracle → FEnv fnSigs'} {costs : CostEnv fnSigs}
    {costs' : CostEnv fnSigs'} {stacks : StackEnv fnSigs} {stacks' : StackEnv fnSigs'} {p : Program}
    (hr : r ≍ r') (hsems : ∀ oracle, sems oracle ≍ sems' oracle) (hcost : costs ≍ costs') (hstack : stacks ≍ stacks')
    (hroot : RootIs r sems costs stacks p ∧ ∀ oracle, r.Safe oracle (sems oracle)) :
    RootIs r' sems' costs' stacks' p ∧ ∀ oracle, r'.Safe oracle (sems' oracle) := by
  subst h; cases hr; cases hcost; cases hstack
  obtain rfl : sems = sems' := funext fun oracle => eq_of_heq (hsems oracle)
  exact hroot

/-- A root's facts at the meaning of its module's members carry over to the root's part, whose
imports are the interfaces of all of them, when each of the part's imports means what its member
does. -/
theorem rootPart_heq (m : ModSrcI) (r : LibRootI m.ownSigs) (srcSems : Oracle → FEnv (IfaceConv.sigs m.imports))
    {P : ∀ x : IfaceConv, (Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → Prop}
    (hP : ∀ {s : FSig} (c : FMem s m.ownSigs) f, P (m.ifaceAt c).1 f →
      ∀ oracle, f oracle ≍ (m.own.sem oracle (srcSems oracle)).get c)
    (q : ModSrcI) (hq : q = m.rootPart r) (partSems : Oracle → FEnv (IfaceConv.sigs q.imports))
    (hall : FEnv.AllOf P q.imports partSems) {p : Program}
    (h : RootIs r (fun oracle => m.own.sem oracle (srcSems oracle)) m.ifaceCosts m.ifaceStacks p ∧
      ∀ oracle, r.Safe oracle (m.own.sem oracle (srcSems oracle)))
    (r' : LibRootI q.ownSigs) (hr' : q.root = some r') :
    RootIs r' (fun oracle => q.own.sem oracle (partSems oracle)) q.costs q.stacks p ∧
      ∀ oracle, r'.Safe oracle (q.own.sem oracle (partSems oracle)) := by
  subst hq
  cases Option.some.inj hr'
  have hX := calleeIfaces_heq m (fun oracle => m.own.sem oracle (srcSems oracle)) hP _ partSems hall
  -- the part's signatures are the module's, read through `calleeIfaces`
  refine rootIs_heq (m.calleeIfaces (FRen.id m.ownSigs)).2.symm ?_ (fun oracle => ?_) ?_ ?_ h
  · first | exact (cast_heq _ _).symm | exact (eqRec_heq _ _).symm | simp [eq_mpr_eq_cast, cast_heq]
  · have := hX oracle; rw [FEnv.pull_id] at this; exact this.symm
  · first | exact eqRec_heq _ _ | exact cast_heq _ _ | (simp only [ModSrcI.ifaceCosts]; exact eqRec_heq _ _)
  · first | exact eqRec_heq _ _ | exact cast_heq _ _ | (simp only [ModSrcI.ifaceStacks]; exact eqRec_heq _ _)

/-- A part of a module exports at most one function, so its export names are distinct. -/
theorem parts_exportNames_nodup {m q : ModSrcI} (h : q ∈ m.parts) : q.exportNames.Nodup := by
  simp only [ModSrcI.parts, List.mem_append, List.mem_filterMap, Option.mem_toList,
    Option.map_eq_some_iff] at h
  rcases h with ⟨⟨_, mem⟩, -, h⟩ | ⟨r, -, rfl⟩
  · split at h
    · cases h; simp [ModSrcI.exportNames, ModSrcI.exports, ModSrcI.memberPart]
    · cases h
  · simp [ModSrcI.exportNames, ModSrcI.exports, ModSrcI.rootPart]

/-- A flattened list has no repeats and lies within another flattened list when the two lists align
and each piece of the first has no repeats and lies within its partner, which the second, without
repeats, keeps apart. -/
theorem nodup_flatMap_of_sub {α β γ : Type _} (A : α → List γ) (B : β → List γ) : ∀ (xs : List α) (ys : List β),
    xs.length = ys.length → (∀ i (h1 : i < xs.length) (h2 : i < ys.length), (A xs[i]).Nodup ∧ ∀ a ∈ A xs[i], a ∈ B ys[i]) →
    (ys.flatMap B).Nodup → (xs.flatMap A).Nodup ∧ ∀ a ∈ xs.flatMap A, a ∈ ys.flatMap B
  | [], _, _, _, _ => by simp
  | _ :: _, [], hl, _, _ => by simp at hl
  | _ :: xs, _ :: ys, hl, h, hn => by
    simp only [List.flatMap_cons, List.nodup_append] at hn ⊢
    obtain ⟨ih1, ih2⟩ := nodup_flatMap_of_sub A B xs ys (by simpa using hl)
      (fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2)) hn.2.1
    have h0 := h 0 (by simp) (by simp)
    refine ⟨⟨h0.1, ih1, fun a ha b hb => hn.2.2 a (h0.2 a ha) b (ih2 b hb)⟩, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ (h0.2 a ha)
    · exact List.mem_append_right _ (ih2 a ha)

/-- A map without repeats takes distinct members of the list to distinct values. -/
theorem nodup_map_inj {α β : Type _} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | _ :: _, h, _, _, hx, hy, hf => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    cases hx with
    | head => cases hy with
      | head => rfl
      | tail _ hy => exact absurd hf.symm (h.1 _ hy)
    | tail _ hx => cases hy with
      | head => exact absurd hf (h.1 _ hx)
      | tail _ hy => exact nodup_map_inj h.2 hx hy hf

/-- Two exports of the parts with one name are one export of one part, when the parts' export names
are distinct. -/
theorem export_unique {ps : List ModSrcI} (hnd : (ps.flatMap ModSrcI.exportNames).Nodup) :
    ∀ {j1 j2 : Nat} {h1 : j1 < ps.length} {h2 : j2 < ps.length} {e1 : MemberI (ps[j1]'h1).ownSigs}
      {e2 : MemberI (ps[j2]'h2).ownSigs},
    e1 ∈ (ps[j1]'h1).exports → e2 ∈ (ps[j2]'h2).exports → e1.conv.decl.name = e2.conv.decl.name →
    j1 = j2 ∧ e1 ≍ e2 := by
  induction ps with
  | nil => intro j1; simp
  | cons q ps ih =>
    intro j1 j2 h1 h2 e1 e2 he1 he2 hn
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    have name : ∀ {j} {h : j < ps.length} {e : MemberI (ps[j]'h).ownSigs}, e ∈ (ps[j]'h).exports → e.conv.decl.name ∈ ps.flatMap ModSrcI.exportNames :=
      fun he => List.mem_flatMap.2 ⟨_, List.getElem_mem _, List.mem_map_of_mem he⟩
    cases j1 <;> cases j2
    · refine ⟨rfl, heq_of_eq ?_⟩
      exact nodup_map_inj hnd.1 he1 he2 hn
    · exact absurd hn (hnd.2.2 _ (List.mem_map_of_mem he1) _ (name he2))
    · exact absurd hn.symm (hnd.2.2 _ (List.mem_map_of_mem he2) _ (name he1))
    · obtain ⟨rfl, h⟩ := ih hnd.2.1 he1 he2 hn
      exact ⟨rfl, h⟩

/-- Two meanings of one import, each what an export of the parts means at their meaning `partSems`,
are one, when the parts' export names are distinct. -/
theorem means_unique {ps : List ModSrcI} (hnd : (ps.flatMap ModSrcI.exportNames).Nodup)
    (partSems : (t : Nat) → (ht : t < ps.length) → Oracle → FEnv (IfaceConv.sigs ps[t].imports))
    {x : IfaceConv} {f1 f2 : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World}
    {j1 j2 : Nat} {h1 : j1 < ps.length} {h2 : j2 < ps.length}
    (m1 : MeansExport x f1 ps[j1] (partSems j1 h1)) (m2 : MeansExport x f2 ps[j2] (partSems j2 h2)) : f1 = f2 := by
  obtain ⟨e1, he1, hR1, rfl⟩ := m1
  obtain ⟨e2, he2, hR2, rfl⟩ := m2
  obtain ⟨rfl, h⟩ := export_unique hnd he1 he2 (hR1.1.name.trans hR2.1.name.symm)
  cases eq_of_heq h
  rfl

section PartsMean

variable {ms : List ModSrcI} (hc : ∀ m ∈ ms, Mod.checkModule m = .ok ()) (hs : SrcLinkI ms)
  (partSems : (t : Nat) → (ht : t < (ms.flatMap ModSrcI.parts).length) → Oracle →
    FEnv (IfaceConv.sigs (ms.flatMap ModSrcI.parts)[t].imports))

include hc hs in
/-- Each import of a source module is what some part exports, with a meaning at `partSems`: the
export of the part of the member of an earlier module that the import resolves to. -/
theorem partExported {k : Nat} {hk : k < ms.length} {x : IfaceConv} (hx : x ∈ ms[k].imports) :
    ∃ f, ∃ t, ∃ ht : t < (ms.flatMap ModSrcI.parts).length,
      MeansExport x f (ms.flatMap ModSrcI.parts)[t] (partSems t ht) := by
  obtain ⟨j, hj, e, he, hR⟩ := hs.resolves k hk x hx
  obtain ⟨q, hq, -, e', he', hconv⟩ := exportPart (hc _ (List.getElem_mem _)) he
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (List.mem_flatMap.2 ⟨_, List.getElem_mem (Nat.lt_trans hj hk), hq⟩)
  exact ⟨_, t, ht, e', he', by simp only [ResolvesTo, hconv]; exact hR, rfl⟩

/-- The meaning of the sources' imports at the parts' meaning `partSems`: each import means what the
part that exports it means. -/
noncomputable def srcSems (k : Nat) (hk : k < ms.length) : Oracle → FEnv (IfaceConv.sigs ms[k].imports) :=
  FEnv.ofMem ms[k].imports fun _ hx => Classical.choose (partExported hc hs partSems hx)

include hc hs in
/-- An import of a source module means at `srcSems` what an export of a part means. -/
theorem srcSems_means {k : Nat} {hk : k < ms.length} {s : FSig} (i : FMem s (IfaceConv.sigs ms[k].imports)) :
    ∃ t ht, MeansExport (IfaceConv.at _ i).1 (Classical.choose (partExported hc hs partSems (IfaceConv.at_mem _ i)))
      (ms.flatMap ModSrcI.parts)[t] (partSems t ht) :=
  Classical.choose_spec (partExported hc hs partSems (IfaceConv.at_mem _ i))

variable (hnd : ((ms.flatMap ModSrcI.parts).flatMap ModSrcI.exportNames).Nodup)
  (hlink : LinkMeaning (ms.flatMap ModSrcI.parts) partSems)

/-- What the export of part `t` means at `partSems` is what its member means at `srcSems`. -/
def PartMeans (t : Nat) : Prop :=
  ∀ (ht : t < (ms.flatMap ModSrcI.parts).length) k (hk : k < ms.length) {s : FSig} (mem : FMem s ms[k].ownSigs) n B,
    ms[k].own.body mem = some B → (ms.flatMap ModSrcI.parts)[t] = ms[k].memberPart mem n B →
    ∀ e : MemberI (ms.flatMap ModSrcI.parts)[t].ownSigs, e ∈ (ms.flatMap ModSrcI.parts)[t].exports → ∀ oracle,
      ((ms.flatMap ModSrcI.parts)[t].own.sem oracle (partSems t ht oracle)).get e.mem ≍
        (ms[k].own.sem oracle (srcSems hc hs partSems k hk oracle)).get mem

include hnd in
/-- A meaning that an export of a part before part `t` gives the interface of member `c` of a source
module is the member's meaning at `srcSems`, when the exports of those parts mean their members'
meanings. An import of the module is the one part's export of its name, which `srcSems` chose; an own
function is its part's export, the only one of its name. -/
theorem calleeMeans {t : Nat} (ht : t < (ms.flatMap ModSrcI.parts).length) (ih : ∀ j < t, PartMeans hc hs partSems j)
    {k : Nat} (hk : k < ms.length) {s : FSig} (c : FMem s ms[k].ownSigs)
    (f : Oracle → Env (ms[k].ifaceAt c).1.params → World → (ms[k].ifaceAt c).1.decl.fsig.ret.carrier × World)
    (hf : ∃ j, ∃ hj : j < t, MeansExport (ms[k].ifaceAt c).1 f (ms.flatMap ModSrcI.parts)[j] (partSems j (Nat.lt_trans hj ht))) :
    ∀ oracle, f oracle ≍ (ms[k].own.sem oracle (srcSems hc hs partSems k hk oracle)).get c := by
  obtain ⟨j, hj, hm⟩ := hf
  intro oracle
  revert f
  cases hl : ms[k].own.locate c with
  | inl i =>
    -- an import: the meaning that `srcSems` chose
    have hx : ms[k].ifaceAt c = IfaceConv.at ms[k].imports i := by simp only [ModSrcI.ifaceAt, hl]
    rw [hx, FLib.sem_get_locate oracle _ c hl]
    intro f hm
    obtain ⟨t0, ht0, h0⟩ := srcSems_means hc hs partSems i
    rw [means_unique hnd partSems hm h0]
    exact (FEnv.ofMem_get oracle ms[k].imports
      (fun _ hx => Classical.choose (partExported hc hs partSems (k := k) (hk := hk) hx)) i).symm
  | inr n =>
    -- an own function: the export of its part
    have hx : ms[k].ifaceAt c = ms[k].memberIface c n := by simp only [ModSrcI.ifaceAt, hl]
    rw [hx]
    intro f hm
    obtain ⟨B, hB⟩ := FLib.body_of_name _ c (FLib.name_of_locate _ c hl)
    have hmp : ms[k].memberPart c n B ∈ ms[k].parts := by
      unfold ModSrcI.parts
      exact List.mem_append_left _ (memberPart_mem_filterMap ms[k] (List.mem_reverse.2 (FMem.mem_all c))
        (FLib.name_of_locate _ c hl) hB)
    obtain ⟨tc, htc, hpc⟩ := List.getElem_of_mem (List.mem_flatMap.2 ⟨_, List.getElem_mem hk, hmp⟩)
    have hres : ResolvesIn (ms[k].memberIface c n).1 (ms.flatMap ModSrcI.parts)[tc] := by
      rw [hpc]; exact memberIface_resolves ms[k] c n B
    obtain ⟨ec, hec, hRc⟩ := hres
    obtain ⟨e1, he1, hR1, rfl⟩ := hm
    obtain ⟨rfl, -⟩ := export_unique hnd he1 hec (hR1.1.name.trans hRc.1.name.symm)
    exact (transportSem_heq _ _ _ _).trans (ih j hj _ k hk c n B hB hpc e1 he1 oracle)

include hnd hlink in
/-- Each export of a part means at `partSems` what its member means at `srcSems`, by strong induction
in link order. -/
theorem partsMean : ∀ t, PartMeans hc hs partSems t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro ht k hk s mem n B hB hpt
    exact memberPart_heq _ mem n B hB _ (calleeMeans hc hs partSems hnd ht ih hk) _ hpt _ (hlink t ht)

end PartsMean

/-- A program that the root of the last source module is at every meaning of the link of the
sources is the root of the last part at every meaning of the link of the parts, when the sources
passed their checks and fit together and the parts' export names are distinct. At a meaning of the
parts' link, the sources' imports mean what the parts that export them mean (`srcSems`), which is a
meaning of the sources' link because each part means what its member does (`partsMean`), and the
root's part sees at each import what the root sees at the member or import it stands for. -/
theorem partsRoot {ms : List ModSrcI} {p : Program} (hc : ∀ m ∈ ms, Mod.checkModule m = .ok ())
    (hs : SrcLinkI ms) (hnd : ((ms.flatMap ModSrcI.parts).flatMap ModSrcI.exportNames).Nodup)
    (hroot : RootSrcI ms p) : RootOfI (ms.flatMap ModSrcI.parts) p := by
  refine ⟨?_, hroot.safe⟩
  obtain ⟨i, hi, r, hlast, hr, hR⟩ := hroot.last
  -- the root's part is the last part
  have hms : ms = ms.take i ++ [ms[i]] := by
    conv => lhs; rw [← List.take_append_drop i ms]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]
  obtain ⟨t, ht, htl, hpt⟩ : ∃ t, ∃ ht : t < (ms.flatMap ModSrcI.parts).length,
      t + 1 = (ms.flatMap ModSrcI.parts).length ∧ (ms.flatMap ModSrcI.parts)[t] = ms[i].rootPart r := by
    obtain ⟨X, hp⟩ : ∃ X, ms[i].parts = X ++ [ms[i].rootPart r] := ⟨_, by unfold ModSrcI.parts; rw [hr]; rfl⟩
    have hb : ms.flatMap ModSrcI.parts = ((ms.take i).flatMap ModSrcI.parts ++ X) ++ [ms[i].rootPart r] := by
      conv => lhs; rw [hms]
      rw [List.flatMap_append, List.flatMap_singleton, List.append_assoc, ← hp]
    rw [hb]
    refine ⟨((ms.take i).flatMap ModSrcI.parts ++ X).length, by simp, by simp; omega, ?_⟩
    first | simp | exact List.getElem_concat_length rfl
  have hsome : ((ms.flatMap ModSrcI.parts)[t]).root.isSome := by rw [hpt]; rfl
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨t, ht, r', htl, hr', fun partSems hlink hmeets => ?_⟩
  -- the sources' meaning at the parts' meaning is a meaning of their link
  have hmean := partsMean hc hs partSems hnd hlink
  have link : LinkMeaning ms (srcSems hc hs partSems) := fun k hk => by
    refine FEnv.ofMem_allOf _ _ _ fun x hx => ?_
    obtain ⟨j, hj, e, he, hRe⟩ := hs.resolves k hk x hx
    obtain ⟨q, hq, ⟨B, hB, hqB⟩, e', he', hconv⟩ := exportPart (hc _ (List.getElem_mem _)) he
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (List.mem_flatMap.2 ⟨_, List.getElem_mem (Nat.lt_trans hj hk), hq⟩)
    have h0 : MeansExport x _ (ms.flatMap ModSrcI.parts)[t] (partSems t ht) :=
      ⟨e', he', by simp only [ResolvesTo, hconv]; exact hRe, rfl⟩
    obtain ⟨t1, ht1, h1⟩ := Classical.choose_spec (partExported hc hs partSems hx)
    refine ⟨j, hj, e, he, hRe, funext fun oracle => eq_of_heq ?_⟩
    rw [means_unique hnd partSems h1 h0]
    exact ((transportSem_heq _ _ _ _).trans (hmean t ht j _ e.mem _ B hB hqB e' he' oracle)).trans
      (transportSem_heq _ _ _ _).symm
  have meets : ∀ k (hk : k < ms.length) oracle, (srcSems hc hs partSems k hk oracle).Meets ms[k].posts := by
    intro k hk oracle
    refine FEnv.ofMem_meets _ _ oracle fun x hx => ?_
    obtain ⟨t, ht, e, he, hRe, hf⟩ := Classical.choose_spec (partExported hc hs partSems hx)
    rw [hf]
    exact FnMeets.transport hRe.1 (((partsLink hc hs).meets _ (List.getElem_mem ht) e he).meets oracle _ (hmeets t ht oracle))
  exact rootPart_heq ms[i] r _ (calleeMeans hc hs partSems hnd ht (fun j _ => hmean j) hi) _ hpt _ (hlink _ _)
    (hR _ link meets) r' hr'

end Millipede.Comp.X64
