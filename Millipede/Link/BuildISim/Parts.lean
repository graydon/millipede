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
from them, and the open `PartsRoot.Statement` gives the parts' `RootOfI`.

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
  `ownSafe_of_lsafe`. `PartsRoot.Statement`, that the root of the last source module is the root
  of the last part, is open.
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

/-- Each function that module `m` inlines calls only functions defined before it, which come after it
in the module's signatures. -/
def InlOrdered (m : ModSrcI) : Prop :=
  ∀ e ∈ m.inl, ∀ c ∈ e.body.fnRen.toList, e.mem.idx < c.2.idx

/-- The source modules `ms` fit together, given the facts of their functions (proof-only evidence):
each import resolves to an export of an earlier module, and every part of every module has the
facts of its functions. -/
structure SrcLinkI (ms : List ModSrcI) : Prop where
  /-- each import resolves to an export of an earlier module -/
  resolves : ∀ i (hi : i < ms.length), ∀ x ∈ ms[i].imports,
    ∃ j, ∃ hj : j < i, ResolvesIn x (ms[j]'(Nat.lt_trans hj hi))
  /-- the functions of each part meet their contracts and are safe -/
  fns : ∀ m ∈ ms, ∀ p ∈ m.parts, PartFnI p
  /-- no two interfaces of a module name the same own function -/
  distinct : ∀ m ∈ ms, (m.members.map (·.mem.idx)).Nodup
  /-- each inline function's body calls only functions defined before it -/
  inlOrdered : ∀ m ∈ ms, InlOrdered m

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
    ∀ c ∈ m.inlCallees fnRen, ∃ c0 ∈ fnRen.toList, c0.2.idx < c.2.idx := by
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

/-- Each export of a module that passed its checks and gives each own function at most one interface
is the export of one of its parts, with the same interface: the part of the export's member, whose
interface is the member's own, because an exported member keeps its name and declared ceilings. -/
theorem exportPart {m : ModSrcI} (hc : Mod.checkModule m = .ok ()) (hd : (m.members.map (·.mem.idx)).Nodup)
    {e : MemberI m.ownSigs} (he : e ∈ m.exports) : ∃ q ∈ m.parts, ∃ e' ∈ q.exports, e'.conv = e.conv := by
  have hm : e ∈ m.members := (List.mem_filter.1 he).1
  have hx : e.exported = true := by simpa using (List.mem_filter.1 he).2
  have hok := checkModule_membersOk hc e hm
  simp only [memberOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨B, hB⟩ := FLib.body_of_name m.own e.mem hok.1.1
  -- the part of `e`'s member exports `e`'s interface
  refine ⟨m.memberPart e.mem e.conv.decl.name B, ?_, _,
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
        · obtain ⟨c0, hc0, hlt⟩ := inlCallees_after hio B.fnRen c hc
          have := FLib.body_callees_after m.own mem hB c0 hc0
          omega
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
  rcases partImports (hs.inlOrdered _ (List.getElem_mem hk)) hpk x hx with
    hx | ⟨q', hq', hr⟩
  · -- an import of the module resolves to an export of an earlier module, which one of its parts exports
    obtain ⟨j, hj, e, he, hR⟩ := hs.resolves k hk x hx
    have hjm : ms[j] ∈ ms.take k := List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
    obtain ⟨q, hq, e', he', hconv⟩ := exportPart (hc _ (List.getElem_mem _))
      (hs.distinct _ (List.getElem_mem _)) he
    refine ⟨q, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hjm, hq⟩), e', he', ?_⟩
    simp only [ResolvesTo, hconv]; exact hR
  · exact ⟨q', List.mem_append_right _ hq', hr⟩

/-- A program that the root of the last source module is at the link of the sources is the root of
the last part at the link of the parts, when `Mod.buildAll` compiles the sources and `Mod.linkImage`
links them. The link refuses two exports of one name, so each import of a part resolves to one
export, and the parts' meaning of each own function is the source module's. It is open. -/
def PartsRoot.Statement : Prop :=
  ∀ (o : Compile.Options) (ms : List ModSrcI) (outs : List Mod.Out) (img : Image) (p : Program),
    Mod.buildAll o ms = .ok outs → Mod.linkImage (Mod.x64Tgt o) outs = .ok img → SrcLinkI ms →
    RootSrcI ms p → RootOfI (ms.flatMap ModSrcI.parts) p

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

end Millipede.Comp.X64
