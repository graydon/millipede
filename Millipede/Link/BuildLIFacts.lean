module

public import Millipede.Link.BuildLFacts
public import Millipede.Link.BuildIFactsHyp
public import Millipede.Compile.LowerTabProof
public import Millipede.Link.SrcOpenLower

@[expose] public section

/-!
# The table facts of the build that lowers by signature

`Mod.build` compiles a module whose own members each become one function of a table that begins
with the imports' empty callees, and `BuildIFacts` (Link/BuildIFactsHyp) is what the export and root
proofs read of that table. This file proves those facts of every successful build, for the module
that the front compiled, which is the optimised module or the source.

## Theorem map

- `Flat.LT.Grows` and its combinators (`grows_lowerTA` from `lowerTA_simS`, `grows_fnCodeSig`,
  `grows_mainL`): each step of the table lowering keeps the table's index right and only appends
  functions. `addsFn_addFnSigExit` and `addsFn_addRefMember` add that the returned number holds a
  compiled function of the member's symbol.
- `Mod.addMembers_fold` follows the fold over the members: each entry of the members' list is the
  function of a member of its symbol (`Mod.MemberAt`), and each member with a body has an entry.
  `Mod.tableL_inv` adds that the imports' callees come first, and `Mod.tableLFacts` collects both
  for the table of a module that passed the front, with the number `Mod.layoutL` gives each member.
- `resolveOwn_get` places a compiled function of the table in the resolved table at its renamed
  number, and `nameL_name` reads the symbol that `Mod.nameL` gives it.
- `ModSrcI.targetsL_import` and `ModSrcI.targetsL_conv` read the call targets: an import member's is
  its interface's, and every target of an own symbol has the member's convention, which the unit
  records (`Mod.FrontShape.convOf`).
- `Mod.build_buildIFacts` is the headline, from `Mod.buildIFacts_of_front`, which names the part
  (`Part.ofBuild`) and the layout of a front's table. The members' compile steps come from
  `Mod.addMember_cases`, and each export is the compiled function of its member, which the build's
  check `Mod.exportCallable` makes exported. `Part.compiled_of_compile` with
  `Part.CompiledI.recordDecls` gives the compiled part.
-/

namespace Millipede.Flat.LT

open Tab

/-- The table lowering step `m` keeps the index of functions right and only appends functions. -/
def Grows (m : LSt → LSt) : Prop :=
  ∀ st : LSt, st.t.Good → (m st).t.Good ∧ st.t.fns.toList <+: (m st).t.fns.toList

/-- Two growing steps in a row grow. -/
theorem Grows.trans {a b : LSt → LSt} (ha : Grows a) (hb : Grows b) : Grows (fun st => b (a st)) :=
  fun st h => let A := ha st h; let B := hb _ A.1; ⟨B.1, A.2.trans B.2⟩

/-- Every state is right for the empty table of Core functions when its index is. -/
theorem inv_nil {st : LSt} (h : st.t.Good) : Inv [] st :=
  ⟨h, fun _ _ _ f hf => by simp [FnTable.get?] at hf⟩

/-- A step that hoists a Flat statement grows the table. -/
theorem Grows.ofSim {m : LM} {s : Flat.Stmt} (h : Sim [] m s) : Grows fun st => (m st).2 :=
  fun st hg => by
    obtain ⟨-, h2, h3⟩ := h st (inv_nil hg)
    exact ⟨h3.1, by rw [h2]; exact hoistS_prefix _ _⟩

/-- Emitting a statement grows the table. -/
theorem grows_emit (s : Flat.Stmt) : Grows fun st => (emitM s st).2 := Grows.ofSim (emit_sim _ s)

/-- Steps in sequence grow the table. -/
theorem grows_seq {a b : LM} (ha : Grows fun st => (a st).2) (hb : Grows fun st => (b st).2) :
    Grows fun st => (seqM a b st).2 := Grows.trans ha hb

/-- A loop's steps grow the table. -/
theorem grows_while {a b : LM} (c : Operand) (ha : Grows fun st => (a st).2) (hb : Grows fun st => (b st).2) :
    Grows fun st => (whileM a c b st).2 := Grows.trans ha hb

/-- Either branch of a choice of steps grows the table. -/
theorem grows_ite {c : Prop} [Decidable c] {a b : LM} (ha : Grows fun st => (a st).2)
    (hb : Grows fun st => (b st).2) : Grows fun st => ((if c then a else b) st).2 := by
  by_cases h : c <;> simp only [h, ite_true, ite_false] <;> assumption

/-- Lowering a body around the result pointer grows the table. -/
theorem grows_sretM {b : LM} (q save res size : Nat) (hb : Grows fun st => (b st).2) :
    Grows fun st => (sretM q save res size b st).2 :=
  grows_seq (grows_emit _) (grows_seq (grows_emit _) (grows_seq hb (grows_seq (grows_emit _) (grows_emit _))))

/-- Every term is coherent with the empty table, which names no function. -/
theorem cohS_nil {fnSigs : List FSig} {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    e.CohS [] := by
  induction e <;> simp_all [Exp.CohS, FnTable.get?]

/-- The table lowering of a term grows the table. -/
theorem grows_lowerTA {fnSigs : List FSig} (targets : List CallTarget) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (an : SBT) (tm : Tl) (pos : CodePos) (sρ : Nat) :
    Grows fun st => (lowerTA [] e an tm pos sρ targets st).2 :=
  Grows.ofSim (lowerTA_simS [] (fun _ _ h => by simp [FnTable.get?] at h) targets e (cohS_nil e) an tm pos sρ)

/-- The code of a call key around a growing body grows the table. -/
theorem grows_codeM {b : LM} (k : CallKey) (hb : Grows fun st => (b st).2) :
    Grows fun st => (k.codeM b st).2 := by
  unfold CallKey.codeM
  have hi : Grows fun st => ((match k.loadRet with
      | none => b
      | some (K, nw) => seqM b (emitM (ldSlots (scalarWidth (k.n - k.d)) K (.slot BP) k.d nw))) st).2 := by
    cases k.loadRet with
    | none => exact hb
    | some p => obtain ⟨K, nw⟩ := p; exact grows_seq hb (grows_emit _)
  refine grows_ite (grows_seq (grows_emit _) (grows_ite (grows_sretM _ _ _ _ hi) hi))
    (grows_seq (grows_seq (grows_emit _) (grows_ite (grows_sretM _ _ _ _ hi) hi)) (grows_emit _))

/-- Adding a function keeps the index right, appends at most that function, and the function sits
at the index `addFnT` returns. -/
theorem addFnT_grows (fn : Tab.Fn) {t : FnTab} (h : t.Good) :
    (addFnT fn t).2.Good ∧ t.fns.toList <+: (addFnT fn t).2.fns.toList ∧
      (addFnT fn t).2.fns.toList[(addFnT fn t).1]? = some fn := by
  obtain ⟨c1, c2, c3⟩ := addFnT_spec fn t h
  rw [c1, c2]
  exact ⟨c3, addFn_prefix _ _, addFn_get _ _⟩

/-- The code of a function compiled by its convention grows the table. -/
theorem grows_fnCodeSig {fnSigs : List FSig} (targets : List CallTarget) (c : SigConv) {ps : List Ty} {r : Ty}
    (body : Exp fnSigs ps r) : Grows fun st => (fnCodeSig [] targets c body st).2 := by
  unfold fnCodeSig
  exact grows_seq (grows_emit _) (grows_ite (grows_sretM _ _ _ _ (grows_seq (grows_emit _) (grows_lowerTA _ _ _ _ _ _)))
    (grows_ite (grows_seq (grows_emit _) (grows_lowerTA _ _ _ _ _ _))
      (grows_seq (grows_emit _) (grows_seq (grows_lowerTA _ _ _ _ _ _) (grows_emit _)))))

end Millipede.Flat.LT

namespace Millipede

open Flat Flat.LT

/-- What a step that adds one function named `sym` to the table gives: the index stays right, the
table only grows, and the returned index holds a compiled function of that name (proof-only
evidence). -/
structure AddsFn (f : LSt → Nat × LSt) (sym : String) (st : LSt) : Prop where
  /-- the index stays right -/
  good : (f st).2.t.Good
  /-- the table only grows -/
  grows : st.t.fns.toList <+: (f st).2.t.fns.toList
  /-- the returned index holds a compiled function of the name -/
  fn : ∃ fn : Tab.Fn, (f st).2.t.fns.toList[(f st).1]? = some fn ∧ fn.name = sym ∧ fn.isImport = false

/-- `addFnSigExit` adds the member's function under the target's symbol. -/
theorem addsFn_addFnSigExit {fnSigs : List FSig} (targets : List CallTarget) (tg : CallTarget) {ps : List Ty} {r : Ty}
    (body : Exp fnSigs ps r) (exit : List Stmt) {st : LSt} (h : st.t.Good) :
    AddsFn (addFnSigExit targets tg body exit) tg.sym st := by
  unfold addFnSigExit
  split
  · unfold addFnSig
    obtain ⟨g1, g2⟩ := grows_fnCodeSig targets tg.conv body st h
    obtain ⟨a1, a2, a3⟩ := addFnT_grows ⟨tg.sym, _, (fnCodeSig [] targets tg.conv body st).1, _, _, _⟩ g1
    exact ⟨a1, g2.trans a2, ⟨_, a3, rfl, by simp [Tab.Fn.isImport, fnCodeSig, seqM]⟩⟩
  · obtain ⟨g1, g2⟩ := grows_seq (grows_fnCodeSig targets tg.conv body) (grows_emit (seqAll exit)) st h
    obtain ⟨a1, a2, a3⟩ := addFnT_grows ⟨tg.sym, _, (seqM (fnCodeSig [] targets tg.conv body) (emitM (seqAll exit)) st).1, _, _, _⟩ g1
    exact ⟨a1, g2.trans a2, ⟨_, a3, rfl, by simp [Tab.Fn.isImport, fnCodeSig, seqM]⟩⟩

/-- `Mod.addRefMember` adds the reference member's function under its symbol. -/
theorem addsFn_addRefMember {fnSigs : List FSig} (targets : List CallTarget) (name : String) {ps os : List Ty} {r : Ty}
    (modes : RModes ps os) (body : Exp fnSigs ps (.pair r (.tup os))) {st : LSt} (h : st.t.Good) :
    AddsFn (Mod.addRefMember targets name modes body) name st := by
  unfold Mod.addRefMember addKeyM
  obtain ⟨g1, g2⟩ := grows_codeM _ (grows_seq (grows_emit _) (grows_lowerTA targets body _ _ _ _)) st h
  obtain ⟨a1, a2, a3⟩ := addFnT_grows ⟨_, _, ((CallKey.codeM _ (seqM (emitM _)
    (lowerTA [] body _ _ _ _ targets))) st).1, _, _, _⟩ g1
  refine ⟨a1, g2.trans a2, ⟨_, a3, by simp [refMemberKey]; split <;> (try split) <;> rfl, ?_⟩⟩
  simp only [Tab.Fn.isImport, CallKey.codeM]
  split <;> simp [seqM]

/-- The entry function's code grows the table. -/
theorem grows_mainL {ownSigs : List FSig} (targets : List CallTarget) (r : LibRootI ownSigs) :
    Grows fun st => (Mod.mainL targets r st).2 := by
  unfold Mod.mainL
  exact grows_seq (grows_emit _) (grows_seq (grows_lowerTA _ _ _ _ _ _)
    (grows_while _ (grows_emit _) (grows_ite (grows_lowerTA _ _ _ _ _ _)
      (grows_seq (grows_lowerTA _ _ _ _ _ _) (grows_emit _)))))

end Millipede

namespace Millipede

open Flat Flat.LT

/-- A prefix of a list agrees with the list below its length. -/
theorem prefix_getElem? {α : Type _} {l₁ l₂ : List α} (h : l₁ <+: l₂) {n : Nat} (hn : n < l₁.length) :
    l₁[n]? = l₂[n]? := by
  obtain ⟨t, rfl⟩ := h; exact (List.getElem?_append_left hn).symm

/-- Member `mem` sits in the list of all members at its index. -/
theorem FMem.all_get : ∀ {fnSigs : List FSig} {s : FSig} (mem : FMem s fnSigs),
    (FMem.all fnSigs)[mem.idx]? = some ⟨s, mem⟩
  | _ :: _, _, .here => rfl
  | _ :: _, _, .there mem => by simp [FMem.all, FMem.idx, FMem.all_get mem]

/-- Two members at one index are the same member. -/
theorem FMem.eq_of_idx : ∀ {fnSigs : List FSig} {s s' : FSig} (a : FMem s fnSigs) (b : FMem s' fnSigs),
    a.idx = b.idx → (⟨s, a⟩ : (s : FSig) × FMem s fnSigs) = ⟨s', b⟩
  | _ :: _, _, _, .here, .here, _ => rfl
  | _ :: _, _, _, .there a, .there b, h => by
    have := FMem.eq_of_idx a b (by simpa [FMem.idx] using h)
    cases this; rfl
  | _ :: _, _, _, .here, .there b, h => by simp [FMem.idx] at h
  | _ :: _, _, _, .there a, .here, h => by simp [FMem.idx] at h

/-- A member of a library has a name exactly when it has a body. -/
theorem FLib.name?_isSome {importSigs : List FSig} : ∀ {fnSigs : List FSig} (L : FLib importSigs fnSigs)
    {s : FSig} (mem : FMem s fnSigs), (L.name? mem).isSome = (L.body mem).isSome
  | _, .nil, _, _ => rfl
  | _, .cons _ _ _ _ _, _, .here => rfl
  | _, .cons L _ _ _ _, _, .there mem => by simp [FLib.name?, FLib.body, FLib.name?_isSome L mem]

namespace Mod

/-- The function compiled for member `mem` of module `m`, with symbol `name` and body `B`, sits at
index `j` of the table `fns`: some compile step of the member returned `j`, and the table holds
that step's functions up to it (proof-only evidence). -/
structure MemberAt (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (name : String) (j : Nat)
    (fns : List Tab.Fn) : Prop where
  /-- the member's symbol -/
  named : m.own.name? mem = some name
  /-- the step that compiled the member -/
  step : ∃ (B : BodyAt m.ownSigs s) (st : LSt) (r : Nat × LSt), m.own.body mem = some B ∧
    st.t.Good ∧ addMember m mem name B st = .ok r ∧ r.1 = j ∧
    (∃ fn : Tab.Fn, r.2.t.fns.toList[j]? = some fn ∧ fn.name = name ∧ fn.isImport = false) ∧
    r.2.t.fns.toList <+: fns

/-- A member's function stays where it is when the table grows. -/
theorem MemberAt.mono {m : ModSrcI} {s : FSig} {mem : FMem s m.ownSigs} {name : String} {j : Nat}
    {fns fns' : List Tab.Fn} (h : MemberAt m mem name j fns) (hp : fns <+: fns') :
    MemberAt m mem name j fns' :=
  ⟨h.named, by obtain ⟨B, st, r, a, b, c, d, e, f⟩ := h.step; exact ⟨B, st, r, a, b, c, d, e, f.trans hp⟩⟩

/-- A member's compile step keeps the index right and only appends functions. -/
theorem addMember_adds {m : ModSrcI} {s : FSig} {mem : FMem s m.ownSigs} {name : String}
    {B : BodyAt m.ownSigs s} {st : LSt} {r : Nat × LSt} (h : addMember m mem name B st = .ok r)
    (hg : st.t.Good) : r.2.t.Good ∧ st.t.fns.toList <+: r.2.t.fns.toList ∧
      ∃ fn : Tab.Fn, r.2.t.fns.toList[r.1]? = some fn ∧ fn.name = name ∧ fn.isImport = false := by
  unfold addMember at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · split at h
      · cases h; exact (fun A => ⟨A.good, A.grows, A.fn⟩) (addsFn_addRefMember _ _ _ _ hg)
      · cases h
    · split at h
      · cases h; exact (fun A => ⟨A.good, A.grows, A.fn⟩) (addsFn_addFnSigExit _ _ _ _ hg)
      · cases h
  · cases h

/-- The fold of `Mod.addMembers` over members `ys`, from the list `acc` and the table `st`: the
index stays right, the table grows, the list keeps `acc`, each new entry is a member of `ys` at its
function, and each member of `ys` with a body has an entry. -/
theorem addMembers_fold (m : ModSrcI) : ∀ (ys : List ((s : FSig) × FMem s m.ownSigs))
    (acc : List (String × Nat)) (st : LSt) (res : List (String × Nat) × LSt),
    ys.foldlM (fun (acc, st) ⟨_, mem⟩ =>
      match m.own.name? mem, m.own.body mem with
      | some n, some B => do
        let r ← addMember m mem n B st
        pure (acc ++ [(n, r.1)], r.2)
      | _, _ => pure (acc, st)) (acc, st) = .ok res → st.t.Good →
    res.2.t.Good ∧ st.t.fns.toList <+: res.2.t.fns.toList ∧ (∀ p ∈ acc, p ∈ res.1) ∧
      (∀ p ∈ res.1, p ∈ acc ∨ ∃ x ∈ ys, MemberAt m x.2 p.1 p.2 res.2.t.fns.toList) ∧
      (∀ x ∈ ys, (m.own.body x.2).isSome = true → ∃ p ∈ res.1, MemberAt m x.2 p.1 p.2 res.2.t.fns.toList)
  | [], acc, st, res, h, hg => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hg, List.prefix_refl _, fun p hp => hp, fun p hp => .inl hp, fun x hx => by simp at hx⟩
  | ⟨s, mem⟩ :: ys, acc, st, res, h, hg => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    -- the step of the head member
    have hname := FLib.name?_isSome m.own mem
    cases hn : m.own.name? mem with
    | none =>
      have hb : m.own.body mem = none := by
        rw [hn] at hname; simpa [Option.isSome_iff_ne_none] using hname.symm
      simp only [hn, pure, Except.pure] at h
      obtain ⟨g, p, hacc, hnew, hall⟩ := addMembers_fold m ys acc st res h hg
      refine ⟨g, p, hacc, fun q hq => (hnew q hq).imp_right fun ⟨x, hx, hq⟩ => ⟨x, .tail _ hx, hq⟩, ?_⟩
      intro x hx hbx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [hb] at hbx
      · exact hall x hx hbx
    | some n =>
      cases hB : m.own.body mem with
      | none => rw [hn, hB] at hname; cases hname
      | some B =>
        simp only [hn, hB] at h
        cases hr : addMember m mem n B st with
        | error e => simp [hr] at h
        | ok r =>
          simp only [hr, pure, Except.pure] at h
          obtain ⟨r1, r2, r3⟩ := addMember_adds hr hg
          obtain ⟨g, p, hacc, hnew, hall⟩ := addMembers_fold m ys _ _ res h r1
          have hat : MemberAt m mem n r.1 res.2.t.fns.toList :=
            ⟨hn, ⟨B, st, r, hB, hg, hr, rfl, r3, p⟩⟩
          refine ⟨g, r2.trans p, fun q hq => hacc q (List.mem_append_left _ hq), fun q hq => ?_,
            fun x hx hbx => ?_⟩
          · rcases hnew q hq with hq | ⟨x, hx, hq⟩
            · rcases List.mem_append.1 hq with hq | hq
              · exact .inl hq
              · simp only [List.mem_singleton] at hq; subst hq
                exact .inr ⟨⟨s, mem⟩, List.mem_cons_self, hat⟩
            · exact .inr ⟨x, .tail _ hx, hq⟩
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨(n, r.1), hacc _ (by simp), hat⟩
            · exact hall x hx hbx

end Mod

end Millipede

namespace Millipede

open Flat Flat.LT

/-! ## The table that `Mod.tableL` builds -/

theorem findFn_none_of_not_mem {fn : Tab.Fn} {l : List Tab.Fn} (h : fn ∉ l) : Tab.findFn fn l = none := by
  cases hf : Tab.findFn fn l with
  | none => rfl
  | some g => exact (h (List.mem_of_getElem? (Tab.findFn_get fn l g hf))).elim

/-- Adding functions that are not yet in the table, one by one, appends them in order. -/
theorem addFnT_foldl_nodup : ∀ (fs : List Tab.Fn) (t : Tab.FnTab), t.Good → (t.fns.toList ++ fs).Nodup →
    (fs.foldl (fun t f => (Tab.addFnT f t).2) t).Good ∧
      (fs.foldl (fun t f => (Tab.addFnT f t).2) t).fns.toList = t.fns.toList ++ fs
  | [], t, h, _ => ⟨h, by simp⟩
  | f :: fs, t, h, hnd => by
    obtain ⟨-, c2, c3⟩ := Tab.addFnT_spec f t h
    have hf : f ∉ t.fns.toList := fun hm => by
      have := (List.nodup_append.1 hnd).2.2 f hm f (by simp); exact this rfl
    have hadd : (Tab.addFnT f t).2.fns.toList = t.fns.toList ++ [f] := by
      rw [c2]; simp [Tab.addFn, findFn_none_of_not_mem hf]
    have ih := addFnT_foldl_nodup fs _ c3 (by rw [hadd]; simpa using hnd)
    simp only [List.foldl_cons]
    exact ⟨ih.1, by rw [ih.2, hadd]; simp⟩

namespace Mod

/-- What `Mod.tableL` built its table from: the imports' callees at the first numbers, the fold of
`Mod.addMembers` from there, and its table, which the entry function's code may extend. -/
theorem tableL_inv {m : ModSrcI} {tab : TableL} (h : tableL m = .ok tab) (hnd : m.importFns.Nodup) :
    ∃ st0 st : LSt, st0.t.fns.toList = m.importFns ∧ st0.t.Good ∧
      addMembers m st0 = .ok (tab.members, st) ∧ st.t.Good ∧ st.t.fns.toList <+: tab.funs := by
  have h0 : (⟨#[], ∅⟩ : Tab.FnTab).Good := fun fn => by simp [Tab.findFn]
  obtain ⟨g0, f0⟩ := addFnT_foldl_nodup m.importFns ⟨#[], ∅⟩ h0 (by simpa using hnd)
  unfold tableL at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  rename_i res hres
  obtain ⟨members, st⟩ := res
  have hst := (addMembers_fold m _ [] _ _ hres g0)
  -- the members' table, then the entry function's code
  have hm : tab.members = members ∧ st.t.fns.toList <+: tab.funs := by
    split at h
    · cases h; exact ⟨rfl, List.prefix_refl _⟩
    · split at h
      · cases h; exact ⟨rfl, (grows_mainL m.targetsL _ st hst.1).2⟩
      · cases h
  rw [hm.1]
  exact ⟨_, st, by simpa using f0, g0, hres, hst.1, hm.2⟩

end Mod

/-! ## Resolving and naming the table -/

/-- Renaming the calls of a function keeps whether it is an empty callee. -/
@[simp] theorem isImport_mapCalls (f : Tab.Fn) (π : Nat → Nat) :
    ({ f with body := f.body.mapCalls π } : Tab.Fn).isImport = f.isImport := by
  cases f with
  | mk name frame body ret words data =>
    cases body <;> rfl

/-- A compiled function of the table, which is no empty callee, stays where calls of it go, at its
number among the kept functions. -/
theorem resolveOwn_get {fns : List Tab.Fn} {i : Nat} {f : Tab.Fn} (hf : fns[i]? = some f)
    (hi : f.isImport = false) : resolveTarget fns i = i ∧
      (resolveOwn fns)[resolveIdx fns i]? = some { f with body := f.body.mapCalls (resolveIdx fns) } := by
  have ht : resolveTarget fns i = i := by simp [resolveTarget, hf, hi]
  refine ⟨ht, ?_⟩
  have hk : resolveKeep fns i = true := by simp [resolveKeep, ht]
  -- the kept pairs below `i` come first, then `i` itself
  have key : ∀ (l : List Tab.Fn) (k j : Nat), l[j]? = some f → resolveKeep fns (k + j) = true →
      ((l.zipIdx k).filter (resolveKeep fns ·.2))[((List.range' k j).filter (resolveKeep fns)).length]? =
        some (f, k + j) := by
    intro l
    induction l with
    | nil => intro k j h; simp at h
    | cons a l ih =>
      intro k j h hkj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
        simp_all [List.zipIdx_cons]
      | succ j =>
        have := ih (k + 1) j (by simpa using h) (by rwa [show k + 1 + j = k + (j + 1) by omega])
        rw [show k + 1 + j = k + (j + 1) by omega] at this
        simp only [List.zipIdx_cons, List.filter_cons, List.range'_succ]
        split <;> simp_all
  have := key fns 0 i hf (by simpa using hk)
  simp only [resolveOwn, resolveIdx, ht, List.getElem?_map, List.range_eq_range']
  rw [show (0 : Nat) + i = i by omega] at this
  simp at this ⊢
  simp [this]

/-- Naming keeps the number of functions. -/
@[simp] theorem nameL_length (fns : List Tab.Fn) (names : List (String × Nat)) :
    (Mod.nameL fns names).length = fns.length := by
  unfold Mod.nameL
  suffices ∀ (l : List (String × Nat)) (acc : List Tab.Fn),
      (l.foldl (fun fs (n, j) => fs.modify j fun f => { f with name := n }) acc).length = acc.length by
    rw [this]; exact Tab.nameFns_length fns
  intro l; induction l with
  | nil => intro acc; rfl
  | cons p l ih => intro acc; simp [ih]

/-- The function at number `r` of the named table carries the name `n` when the names put there
are all `n` and one is. -/
theorem nameL_name {fns : List Tab.Fn} {names : List (String × Nat)} {n : String} {r : Nat}
    (hr : r < fns.length) (hin : (n, r) ∈ names) (hall : ∀ p ∈ names, p.2 = r → p.1 = n) :
    (Mod.nameL fns names)[r]?.map (·.name) = some n := by
  unfold Mod.nameL
  suffices ∀ (l : List (String × Nat)) (acc : List Tab.Fn), r < acc.length → (∀ p ∈ l, p.2 = r → p.1 = n) →
      ((n, r) ∈ l ∨ acc[r]?.map (·.name) = some n) →
      (l.foldl (fun fs (n, j) => fs.modify j fun f => { f with name := n }) acc)[r]?.map (·.name) = some n by
    exact this names _ (by simpa [Tab.nameFns_length] using hr) hall (.inl hin)
  intro l; induction l with
  | nil => intro acc _ _ h; simpa using h
  | cons p l ih =>
    intro acc hlt hl h
    obtain ⟨n', j⟩ := p
    simp only [List.foldl_cons]
    refine ih _ (by simpa using hlt) (fun q hq => hl q (.tail _ hq)) ?_
    by_cases hj : j = r
    · subst hj
      have := hl _ List.mem_cons_self rfl
      simp only at this; subst this
      exact .inr (by simp [hlt])
    · rcases h with h | h
      · rcases List.mem_cons.1 h with h | h
        · cases h; exact absurd rfl hj
        · exact .inl h
      · exact .inr (by simp [hj, h])

end Millipede

namespace Millipede

open Flat Flat.LT

/-! ## Members by name and index -/

/-- Two positions of a list whose images under `f` are one element of a list without duplicates
are one position. -/
theorem filterMap_idx_eq {α β : Type _} (f : α → Option β) {k : β} :
    ∀ (l : List α), (l.filterMap f).Nodup → ∀ (i j : Nat) (x y : α), l[i]? = some x → l[j]? = some y →
      f x = some k → f y = some k → i = j
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | a :: l, hnd, i, j, x, y, hx, hy, fx, fy => by
    have hnd' : (l.filterMap f).Nodup := by
      cases ha : f a <;> simp only [List.filterMap_cons, ha] at hnd
      · exact hnd
      · exact (List.nodup_cons.1 hnd).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
        simp only [List.filterMap_cons, fx, List.nodup_cons] at hnd
        exact (hnd.1 (List.mem_filterMap.2 ⟨y, List.mem_of_getElem? (by simpa using hy), fy⟩)).elim
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy
        simp only [List.filterMap_cons, fy, List.nodup_cons] at hnd
        exact (hnd.1 (List.mem_filterMap.2 ⟨x, List.mem_of_getElem? (by simpa using hx), fx⟩)).elim
      | succ j =>
        rw [filterMap_idx_eq f l hnd' i j x y (by simpa using hx) (by simpa using hy) fx fy]

/-- An entry that `List.lookup` finds is in the list. -/
theorem lookup_mem {α β : Type _} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (k, v) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk; cases h; simp at hk; subst hk; exact List.mem_cons_self
    · exact .tail _ (lookup_mem h)

/-- `List.lookup` finds a key that the list holds. -/
theorem lookup_isSome {α β : Type _} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, (a, b) ∈ l → (l.lookup a).isSome = true
  | [], h => by simp at h
  | (k, v) :: l, h => by
    rw [List.lookup_cons]
    split
    · rfl
    · rename_i hk
      rcases List.mem_cons.1 h with h | h
      · cases h; simp at hk
      · exact lookup_isSome h

/-- The interfaces' signatures are one per interface. -/
theorem IfaceConv.sigs_length : ∀ xs : List IfaceConv, (IfaceConv.sigs xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [IfaceConv.sigs, IfaceConv.sigs_length xs]

/-- A member of a library without a body is one of the imports, which come last. -/
theorem FLib.idx_of_body_none {importSigs : List FSig} : ∀ {fnSigs : List FSig} (L : FLib importSigs fnSigs)
    {s : FSig} (mem : FMem s fnSigs), L.body mem = none →
      importSigs.length ≤ fnSigs.length ∧ fnSigs.length - importSigs.length ≤ mem.idx
  | _, .nil, _, _, _ => ⟨Nat.le_refl _, by simp⟩
  | _, .cons _ _ _ _ _, _, .here, h => by simp [FLib.body] at h
  | _, .cons L _ _ _ _, _, .there mem, h => by
    have := FLib.idx_of_body_none L mem (by simpa [FLib.body] using h)
    simp only [List.length_cons, FMem.idx]; omega

/-- A member's index is below the number of signatures. -/
theorem FLib.idx_lt {fnSigs : List FSig} : ∀ {s : FSig} (mem : FMem s fnSigs), mem.idx < fnSigs.length
  | _, .here => by simp [FMem.idx]
  | _, .there mem => by simpa [FMem.idx] using FLib.idx_lt mem

namespace ModSrcI

/-- The symbol of the member at index `i` of module `m`, or `none` for an import. -/
def nameAt (m : ModSrcI) (i : Nat) : Option String :=
  ((FMem.all m.ownSigs)[i]?).bind fun x => m.own.name? x.2

theorem nameAt_mem (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) : m.nameAt mem.idx = m.own.name? mem := by
  simp [nameAt, FMem.all_get]

/-- Two own members of one symbol are one member, when the module's names are distinct. -/
theorem idx_eq_of_name {m : ModSrcI} (hnd : m.ownNames.Nodup) {s s' : FSig} {a : FMem s m.ownSigs}
    {b : FMem s' m.ownSigs} {n : String} (ha : m.own.name? a = some n) (hb : m.own.name? b = some n) :
    a.idx = b.idx :=
  filterMap_idx_eq (fun x : (s : FSig) × FMem s m.ownSigs => m.own.name? x.2) _ hnd _ _ ⟨s, a⟩ ⟨s', b⟩
    (FMem.all_get a) (FMem.all_get b) ha hb

/-- The call target of each member is read off its symbol or its import. -/
theorem targetsL_get (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) :
    m.targetsL[mem.idx]? = some (match m.own.name? mem with
      | some n => ⟨n, m.typeConv mem⟩
      | none =>
        match m.imports[mem.idx - (m.ownSigs.length - m.imports.length)]? with
        | some x => ⟨x.decl.name, x.decl.conv⟩
        | none => default) := by
  simp only [targetsL, List.getElem?_map, FMem.all_get, Option.map_some]
  rfl

/-- The import of a member without a body, at its index among the imports. -/
theorem import_at (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (h : m.own.body mem = none) :
    m.own.name? mem = none ∧
      ∃ x, m.imports[mem.idx - (m.ownSigs.length - m.imports.length)]? = some x := by
  have hn : m.own.name? mem = none := by
    have := FLib.name?_isSome m.own mem; rw [h] at this; simpa [Option.isSome_iff_ne_none] using this
  obtain ⟨h1, h2⟩ := FLib.idx_of_body_none m.own mem h
  have hl := IfaceConv.sigs_length m.imports
  have hlt := FLib.idx_lt mem
  exact ⟨hn, _, List.getElem?_eq_getElem (by simp at h1 h2; omega)⟩

/-- A member without a body is an import, whose target is its interface's symbol and convention. -/
theorem targetsL_import (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (h : m.own.body mem = none) :
    ∃ (g : Nat) (x : IfaceConv), m.imports[g]? = some x ∧
      m.targetsL.getD mem.idx default = ⟨x.decl.name, x.decl.conv⟩ := by
  obtain ⟨hn, x, hx⟩ := import_at m mem h
  exact ⟨_, x, hx, by simp [List.getD_eq_getElem?_getD, targetsL_get, hn, hx]⟩

/-- The entry of the list of all members at index `i` is the member of index `i`. -/
theorem _root_.Millipede.FMem.all_idx : ∀ {fnSigs : List FSig} (i : Nat) (x : (s : FSig) × FMem s fnSigs),
    (FMem.all fnSigs)[i]? = some x → x.2.idx = i
  | [], _, _, h => by simp [FMem.all] at h
  | _ :: _, 0, x, h => by simp [FMem.all] at h; subst h; rfl
  | _ :: _, i + 1, x, h => by
    simp only [FMem.all, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    simp [FMem.idx, FMem.all_idx i y hy]

/-- Every call target of symbol `n`, the symbol of own member `mem`, has the member's convention,
when the module's own names and imports' names are distinct. -/
theorem targetsL_conv {m : ModSrcI} (hnd : (m.ownNames ++ m.imports.map (·.decl.name)).Nodup)
    {s : FSig} {mem : FMem s m.ownSigs} {n : String} (hn : m.own.name? mem = some n) :
    ∀ t ∈ m.targetsL, t.sym = n → t.conv = m.typeConv mem := by
  intro t ht hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
  have hil : i < (FMem.all m.ownSigs).length := by
    have := (List.getElem?_eq_some_iff.1 hi).1; simpa [targetsL] using this
  obtain ⟨⟨s', mem'⟩, hm'⟩ : ∃ x, (FMem.all m.ownSigs)[i]? = some x := ⟨_, List.getElem?_eq_getElem hil⟩
  have hidx : mem'.idx = i := FMem.all_idx i _ hm'
  subst hidx
  rw [targetsL_get] at hi
  cases hi
  cases hn' : m.own.name? mem' with
  | some n' =>
    simp only [hn'] at hs ⊢
    subst hs
    -- the member of that symbol is `mem` itself
    cases FMem.eq_of_idx mem' mem (idx_eq_of_name (List.nodup_append.1 hnd).1 hn' hn)
    rfl
  | none =>
    -- an import's symbol is not an own member's
    have hb : m.own.body mem' = none := by
      have := FLib.name?_isSome m.own mem'; rw [hn'] at this; simpa [Option.isSome_iff_ne_none] using this.symm
    obtain ⟨-, x, hx⟩ := import_at m mem' hb
    simp only [hn', hx] at hs
    have h1 : n ∈ m.ownNames := List.mem_filterMap.2 ⟨⟨s, mem⟩, List.mem_of_getElem? (FMem.all_get mem), hn⟩
    have h2 : n ∈ m.imports.map (·.decl.name) := List.mem_map.2 ⟨x, List.mem_of_getElem? hx, hs⟩
    exact ((List.nodup_append.1 hnd).2.2 n h1 n h2 rfl).elim

end ModSrcI

end Millipede

namespace Millipede

open Flat Flat.LT

namespace Mod

/-- The two ways `Mod.addMember` compiles a member: by `addFnSigExit` at its type convention when it
has no reference view, and by `addRefMember` from the body of its view's member when it has one. -/
theorem addMember_cases {m : ModSrcI} {s : FSig} {mem : FMem s m.ownSigs} {name : String}
    {B : BodyAt m.ownSigs s} {st : LSt} {r : Nat × LSt} (h : addMember m mem name B st = .ok r) :
    (m.refAt mem.idx = none ∧ r = addFnSigExit (FRen.targets m.targetsL B.fnRen)
      ⟨name, SigConv.ofTypes s.params s.ret⟩ B.body (resultExit (SigConv.ofTypes s.params s.ret).retPtr s.ret) st) ∨
    (∃ v Bv, m.refAt mem.idx = some v ∧ m.own.body v.mem = some Bv ∧
      r = addRefMember (FRen.targets m.targetsL Bv.fnRen) name v.modes Bv.body st) := by
  unfold addMember at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · rename_i v hv
      split at h
      · rename_i Bv hBv
        cases h; exact .inr ⟨v, Bv, hv, hBv, rfl⟩
      · cases h
    · rename_i hv
      split at h
      · cases h; exact .inl ⟨hv, rfl⟩
      · cases h
  · cases h

/-- The table of the body-free build as `BuildIFacts` reads it: the functions, each member's call
target, each own member's symbol with the number of its function, the number of each member's
function by member index, and how each member hands back its result. This is data. -/
def layoutL (m : ModSrcI) (tab : TableL) : Comp.X64.BuildILayout m.ownSigs where
  funs := tab.funs
  targets := m.targetsL
  named := tab.members
  fnOf i := ((m.nameAt i).bind fun n => List.lookup n tab.members).getD 0
  hbOf i := Hb.of (((m.refAt i).map fun v => !v.outs.isEmpty).getD false)

/-- What the table of a module that passed the front holds (proof-only evidence): the imports'
callees at the first numbers, each entry of `members` at the function of a member of its symbol,
and the function of each member with a body at the number `layoutL` gives it. -/
structure TableLFacts (m : ModSrcI) (tab : TableL) : Prop where
  /-- the imports' callees come first -/
  imports : m.importFns <+: tab.funs
  /-- each entry is the function of a member of its symbol -/
  entries : ∀ p ∈ tab.members, ∃ x : (s : FSig) × FMem s m.ownSigs, MemberAt m x.2 p.1 p.2 tab.funs
  /-- each member with a body has an entry, at the number `layoutL` gives its function -/
  member : ∀ {s : FSig} (n : FMem s m.ownSigs) (name : String), m.own.name? n = some name →
    (name, (layoutL m tab).fnOf n.idx) ∈ tab.members ∧ MemberAt m n name ((layoutL m tab).fnOf n.idx) tab.funs

/-- The table of a module that passed the front has `Mod.TableLFacts`. -/
theorem tableLFacts {m : ModSrcI} {s : Src} {tab : TableL} (S : FrontShape m s tab) : TableLFacts m tab := by
  -- the imports' callees have distinct names, so the table adds each of them
  have hin : (m.importFns.map (·.name)) = m.imports.map (·.decl.name) := by
    simp [ModSrcI.importFns, importFn, Function.comp_def]
  have hnd : m.importFns.Nodup :=
    (List.pairwise_map.1 (hin ▸ (List.nodup_append.1 S.nodup).2.1 : (m.importFns.map (·.name)).Nodup)).imp
      fun h e => h (congrArg _ e)
  obtain ⟨st0, st, h0, g0, hadd, -, hpre⟩ := tableL_inv S.table hnd
  obtain ⟨-, p0, -, hnew, hall⟩ := addMembers_fold m _ [] st0 _ hadd g0
  have entries : ∀ p ∈ tab.members, ∃ x : (s : FSig) × FMem s m.ownSigs, MemberAt m x.2 p.1 p.2 tab.funs :=
    fun p hp => by
      rcases hnew p hp with hp | ⟨x, -, hx⟩
      · simp at hp
      · exact ⟨x, hx.mono hpre⟩
  refine ⟨h0 ▸ p0.trans hpre, entries, fun n name hn => ?_⟩
  -- the member's entry, which `lookup` finds since every entry of its symbol is its own
  have hb : (m.own.body n).isSome = true := by rw [← FLib.name?_isSome, hn]; rfl
  obtain ⟨p, hp, hat⟩ := hall ⟨_, n⟩ (List.mem_reverse.2 (List.mem_of_getElem? (FMem.all_get n))) hb
  have hp1 : p.1 = name := by have := hat.named; rw [hn] at this; exact (Option.some.inj this).symm
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (lookup_isSome (a := name) (b := p.2) (by rw [← hp1]; exact hp))
  have hfn : (layoutL m tab).fnOf n.idx = j := by simp [layoutL, ModSrcI.nameAt_mem, hn, hj]
  rw [hfn]
  have hjm := lookup_mem hj
  obtain ⟨⟨s', x⟩, hx⟩ := entries _ hjm
  cases FMem.eq_of_idx x n (ModSrcI.idx_eq_of_name (List.nodup_append.1 S.nodup).1 hx.named hn)
  exact ⟨hjm, hx⟩

/-- An import's empty callee is an empty callee. -/
theorem importFn_isImport (tg : CallTarget) (ps : List Ty) (r : Ty) : (importFn tg ps r).isImport = true := rfl

/-- Looking up a key in a list whose value at each key is a function of the key gives that
function's value at the key, when the key is in the list. -/
theorem find?_map_key {β γ : Type _} (f : String → γ) {n : String} {j : β} :
    ∀ {l : List (String × β)}, (n, j) ∈ l →
      ((l.map fun (k, _) => (k, f k)).find? (·.1 == n)).map (·.2) = some (f n)
  | [], h => by simp at h
  | (k, v) :: l, h => by
    by_cases hk : k = n
    · subst hk; simp
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact (hk rfl).elim
      · simpa [hk] using find?_map_key f h

/-- The unit records for an own member's symbol the convention of the member's type. -/
theorem FrontShape.convOf {m : ModSrcI} {s : Src} {tab : TableL} (S : FrontShape m s tab) {sg : FSig}
    {mem : FMem sg m.ownSigs} {n : String} {j : Nat} (hn : m.own.name? mem = some n) (hj : (n, j) ∈ tab.members) :
    s.convOf n = m.typeConv mem := by
  unfold Src.convOf
  rw [S.convs]
  erw [find?_map_key (fun n => ((m.targetsL.find? (·.sym == n)).map (·.conv)).getD ({} : SigConv)) hj]
  rw [Option.getD_some]
  -- the first target of the symbol has the member's convention
  have ht : (m.targetsL.find? (·.sym == n)).isSome = true := by
    refine List.find?_isSome.2 ⟨⟨n, m.typeConv mem⟩, List.mem_of_getElem? (i := mem.idx) ?_, by simp⟩
    rw [ModSrcI.targetsL_get, hn]
  obtain ⟨t, htf⟩ := Option.isSome_iff_exists.1 ht
  simp only [htf, Option.map_some, Option.getD_some]
  exact ModSrcI.targetsL_conv S.nodup hn t (List.mem_of_find?_eq_some htf) (by simpa using List.find?_some htf)

end Mod

namespace Comp.X64

open Millipede.Mod

/-- A compiled part stays compiled when the build records the module's declarations in its output,
since no fact of `Part.CompiledI` reads them. -/
theorem Part.CompiledI.recordDecls {P : Part} (C : P.CompiledI) (decls : List (String × Mod.Decl)) :
    ({ P with out := P.out.recordDecls decls } : Part).CompiledI :=
  ⟨⟨C.run.passes, C.run.exports, C.run.stackLe, C.run.pins, C.run.base, C.run.names, C.run.noEntry, C.run.emit,
    C.run.guard, C.run.hasMain, C.run.noC, C.run.opts⟩, C.sel, C.live, C.ar, C.cg, C.conv⟩

/-- The part of a compile of the unit `s` to `out₀`, whose output records the declarations
`decls`. This is data. -/
noncomputable abbrev Part.ofBuild (o : Compile.Options) (s : Mod.Src) (out₀ : Mod.Out)
    (decls : List (String × Mod.Decl)) : Part :=
  { Part.ofCompile o s out₀ with out := out₀.recordDecls decls }

/-- A module `m'` that passed the front as the unit `s` with the table `tab`, where `m'` is the
module `m` optimised or `m` itself, and whose unit compiled to `out₀` with every export callable,
gives the part of that compile, whose output records `m`'s declarations, the facts `BuildIFacts` at
the layout `layoutL m' tab`. The part is compiled. -/
theorem Mod.buildIFacts_of_front {o : Compile.Options} {m m' : ModSrcI} {sigs : String → Option Mod.Sig}
    {s : Mod.Src} {out₀ : Mod.Out} {tab : TableL} (hm' : m' = m.optimize (libOptL o) ∨ m' = m)
    (S : FrontShape m' s tab) (hc : compile (x64Tgt o) o s sigs = .ok out₀)
    (hcall : out₀.exports.all (exportCallable m) = true) :
    BuildIFacts o m' sigs (out₀.recordDecls m.decls) (Part.ofBuild o s out₀ m.decls) (layoutL m' tab) ∧
      (Part.ofBuild o s out₀ m.decls).CompiledI := by
  have T := tableLFacts S
  have C : ({ Part.ofCompile o s out₀ with out := out₀.recordDecls m.decls } : Part).CompiledI :=
    (Part.compiled_of_compile hc).recordDecls m.decls
  -- the source and the optimised module have the same imports and exports
  have hex : m'.exports.map (·.conv.decl.name) = m.exports.map (·.conv.decl.name) := by
    rcases hm' with rfl | rfl <;> rfl
  obtain ⟨imps, ps, hI, hps, himp, hexps, -⟩ := Mod.compile_ok hc
  refine ⟨⟨rfl, rfl, S.noC, C.run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, C⟩
  · -- the imported signatures carry the unit's import names, the interfaces' names
    obtain ⟨_, M⟩ := ModRun.of_compile hc
    show out₀.imports.map (·.name) = _
    rw [M.names, S.imports]
  · show ∀ sg ∈ out₀.imports, sigs sg.name = some sg
    rw [himp]; exact fun sg h => Mod.importSigs_name hI h
  · -- the imports' callees, at the first numbers of the table
    intro g x hx
    have hg : g < m'.importFns.length := by
      simp [ModSrcI.importFns, (List.getElem?_eq_some_iff.1 hx).1]
    show tab.funs[g]? = _
    rw [← prefix_getElem? T.imports hg]
    simp [ModSrcI.importFns, hx]
  · exact fun n hn => ModSrcI.targetsL_import m' n hn
  · -- a member without a reference view
    intro s n B hB hv
    have hname : (m'.own.name? n).isSome = true := by rw [FLib.name?_isSome, hB]; rfl
    obtain ⟨name, hn⟩ := Option.isSome_iff_exists.1 hname
    obtain ⟨-, hat⟩ := T.member n name hn
    obtain ⟨B', st, r, hB', -, hr, hrj, ⟨fn, hfn, -, -⟩, hpre⟩ := hat.step
    rw [hB] at hB'; cases hB'
    have htg : (layoutL m' tab).targets.getD n.idx default = ⟨name, SigConv.ofTypes s.params s.ret⟩ := by
      simp [layoutL, List.getD_eq_getElem?_getD, ModSrcI.targetsL_get, hn, ModSrcI.typeConv, hv]
    rcases addMember_cases hr with ⟨-, rfl⟩ | ⟨v, -, hv', -⟩
    · refine ⟨st, ?_⟩
      rw [htg, ← Array.getElem?_toList, ← hrj]
      exact (prefix_getElem? hpre (hrj ▸ (List.getElem?_eq_some_iff.1 hfn).1)).symm
    · rw [hv] at hv'; cases hv'
  · -- a member with a reference view
    intro s n B hB v hv
    have hname : (m'.own.name? n).isSome = true := by rw [FLib.name?_isSome, hB]; rfl
    obtain ⟨name, hn⟩ := Option.isSome_iff_exists.1 hname
    obtain ⟨-, hat⟩ := T.member n name hn
    obtain ⟨B', st, r, hB', -, hr, hrj, ⟨fn, hfn, -, -⟩, hpre⟩ := hat.step
    rw [hB] at hB'; cases hB'
    have htg : ((layoutL m' tab).targets.getD n.idx default).sym = name := by
      simp [layoutL, List.getD_eq_getElem?_getD, ModSrcI.targetsL_get, hn]
    rcases addMember_cases hr with ⟨hv', -⟩ | ⟨v', Bv, hv', hBv, rfl⟩
    · rw [hv] at hv'; cases hv'
    · rw [hv] at hv'; cases hv'
      refine ⟨Bv, st, hBv, ?_⟩
      rw [htg, ← Array.getElem?_toList, ← hrj]
      exact (prefix_getElem? hpre (hrj ▸ (List.getElem?_eq_some_iff.1 hfn).1)).symm
  · exact S.fns
  · -- each export's member is called at its interface's target
    intro e he
    have hok := S.exportsOk e he
    simp only [exportOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hn, hconv⟩, houts⟩, -⟩ := hok
    refine ⟨?_, ?_⟩
    · simp [layoutL, List.getD_eq_getElem?_getD, ModSrcI.targetsL_get, hn, hconv]
    · simp only [layoutL]
      cases hv : m'.refAt e.mem.idx <;> simp_all
  · -- each export is the compiled function of its member, exported under its interface
    intro e he
    have hok := S.exportsOk e he
    simp only [exportOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hn, hconv⟩, -⟩, -⟩ := hok
    obtain ⟨hmem, hat⟩ := T.member e.mem _ hn
    obtain ⟨-, -, r, -, -, -, -, ⟨fn, hfn, hfname, hfimp⟩, hpre⟩ := hat.step
    have hj0 : tab.funs[(layoutL m' tab).fnOf e.mem.idx]? = some fn := by
      rw [← prefix_getElem? hpre (List.getElem?_eq_some_iff.1 hfn).1, hfn]
    obtain ⟨-, hres⟩ := resolveOwn_get hj0 hfimp
    generalize hR : resolveIdx tab.funs ((layoutL m' tab).fnOf e.mem.idx) = R at hres
    -- the resolved table holds the imports' callees below the member's function
    have hnR : m'.imports.length ≤ R := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have h1 : (resolveOwn tab.funs)[R]? = m'.importFns[R]? := by
        rw [← S.importFns, List.getElem?_take_of_lt hlt]
      rw [hres] at h1
      simp only [ModSrcI.importFns, List.getElem?_map] at h1
      cases hx : m'.imports[R]? with
      | none => rw [hx] at h1; cases h1
      | some x =>
        rw [hx] at h1
        have := congrArg (Option.map Tab.Fn.isImport) h1
        simp [importFn_isImport, hfimp] at this
    -- the named table gives the member's function the interface's name
    have hRlt : R < (resolveOwn tab.funs).length := (List.getElem?_eq_some_iff.1 hres).1
    have hname : (nameL (resolveOwn tab.funs) (tab.members.map fun (n, j) => (n, resolveIdx tab.funs j)))[R]?.map
        (·.name) = some e.conv.decl.name := by
      refine nameL_name hRlt (List.mem_map.2 ⟨_, hmem, by simp [hR]⟩) ?_
      intro p hp hpR
      obtain ⟨⟨n', j'⟩, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨x, hx⟩ := T.entries _ hq
      obtain ⟨-, -, r', -, -, -, -, ⟨fn', hfn', hfname', hfimp'⟩, hpre'⟩ := hx.step
      have hj' : tab.funs[j']? = some fn' := by
        rw [← prefix_getElem? hpre' (List.getElem?_eq_some_iff.1 hfn').1, hfn']
      obtain ⟨-, hres'⟩ := resolveOwn_get hj' hfimp'
      simp only at hpR
      rw [hpR, hres] at hres'
      have := congrArg (·.name) (Option.some.inj hres')
      simp only at this
      have h' : fn'.name = n' := hfname'
      rw [← h', ← this, hfname]
    -- the compile's signature of that function
    obtain ⟨_, M⟩ := ModRun.of_compile hc
    have hbase : imps.length = m'.imports.length := by
      have := congrArg List.length (M.names.trans S.imports); simpa [himp] using this
    have F := Mod.PassFacts.of hps
    have hfl : R - m'.imports.length < s.fns.length := by
      rw [S.fns]; simp only [List.length_drop, nameL_length]; omega
    have hlen : R - m'.imports.length < out₀.exports.length := by
      have hl := F.lengths
      have hlin : s.fns.length ≤ s.lin.length := by simp [Src.lin]
      rw [hexps]; simp only [expsOf, List.length_map, List.length_zipIdx, List.length_zip]; omega
    obtain ⟨sg, hsg⟩ : ∃ sg, out₀.exports[R - m'.imports.length]? = some sg := ⟨_, List.getElem?_eq_getElem hlen⟩
    have hsg' := hsg
    rw [hexps] at hsg'
    obtain ⟨-, -, fp, -, -, hfp, -, -, -, hrets, -, -⟩ := expsOf_get hsg'
    obtain ⟨fo, hfo, hsname, hpot⟩ := expsOf_name_pot hsg'
    have hsgn : sg.name = e.conv.decl.name := by
      obtain ⟨f, hf, hfn⟩ := Option.map_eq_some_iff.1 hname
      have hsf : s.fns[R - m'.imports.length]? = some f := by
        rw [S.fns, List.getElem?_drop, show m'.imports.length + (R - m'.imports.length) = R by omega, hf]
      have h2 : s.lin[R - m'.imports.length]? = some (Lin.linFn f) := by
        simp [Src.lin, List.getElem?_append_left (show R - m'.imports.length < (s.fns.map Lin.linFn).length by simpa using hfl), hsf]
      rw [hfo] at h2; cases h2
      rw [hsname, ← hfn]; rfl
    -- the export is certified and returns at most two words, as the build checked
    have hcs := List.all_eq_true.1 hcall sg (List.mem_of_getElem? hsg)
    have hany : m.exports.any (·.conv.decl.name == sg.name) = true := by
      have : sg.name ∈ m.exports.map (·.conv.decl.name) := hex ▸ List.mem_map.2 ⟨e, he, hsgn.symm⟩
      obtain ⟨e', he', hn'⟩ := List.mem_map.1 this
      exact List.any_eq_true.2 ⟨e', he', by simp [hn']⟩
    simp only [exportCallable, hany, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hcs
    have htop : s.top = none := by
      have hr : m'.root = none := by
        cases hr : m'.root with
        | none => rfl
        | some _ => have := S.rootNoExports (by simp [hr]); rw [this] at he; cases he
      rw [S.top]
      have := Mod.tableL_top S.table
      rw [hr] at this
      cases ht : tab.top with
      | none => rfl
      | some _ => rw [ht] at this; cases this
    have hPp : (Part.ofCompile o s out₀).passes = ps := by
      have h := C.run.passes
      have h' : Mod.passes (x64Tgt o) o (fun x => imps.toArray[x]?) imps.length (argWordsAt s.words imps.length)
          s.lin = .ok (Part.ofCompile o s out₀).passes := by
        rw [← himp]; exact h
      rw [hps] at h'; exact (Except.ok.inj h').symm
    refine ⟨R - m'.imports.length, fp, ?_, ?_, ?_, ?_, ?_⟩
    · show (Part.ofCompile o s out₀).passes.p[_]? = _
      rw [hPp]; exact hfp
    · have hpot' : (ps.pot.get (imps.length + (R - m'.imports.length)) 0).isSome = true := by
        have := hcs.1; rw [hpot] at this; simpa using this
      have hr2 : fp.ret.length ≤ 2 := hrets ▸ hcs.2
      simp only [Part.exported, Part.base, Mod.Out.recordDecls, hPp, himp]
      simp only [hr2, hpot', decide_true, Bool.true_and, Bool.and_true, Bool.not_eq_true', Bool.and_eq_false_iff]
      exact .inl (by simp [show (Part.ofCompile o s out₀).s = s from rfl, htop])
    · exact (Part.name_eq (P := { Part.ofCompile o s out₀ with out := out₀.recordDecls m.decls }) hsg).trans hsgn
    · show ((out₀.exports[_]?).map Mod.Sig.conv).getD {} = _
      rw [hsg, Option.map_some, Option.getD_some, expsOf_conv hsg', hsgn, S.convOf hn hmem, hconv]
    · show resolveIdx tab.funs _ = out₀.imports.length + _
      rw [hR, himp, hbase]; omega

/-- Every successful `Mod.build` gives, for the module `m'` its front compiled, which is the
optimised or the source module, a compiled part and a table with the facts `BuildIFacts`. -/
theorem Mod.build_buildIFacts {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Mod.Sig}
    {out : Mod.Out} (h : build o m sigs = .ok out) :
    ∃ (m' : ModSrcI) (P : Part) (L : BuildILayout m'.ownSigs), (m' = m.optimize (libOptL o) ∨ m' = m) ∧
      BuildIFacts o m' sigs out P L ∧ P.CompiledI := by
  obtain ⟨-, s, out₀, hf, hc, hcall, rfl⟩ := Mod.build_run h
  obtain ⟨m', hm', hf'⟩ := Mod.front_ok hf
  obtain ⟨tab, S⟩ := Mod.frontOf_shape hf'
  obtain ⟨F, C⟩ := Mod.buildIFacts_of_front hm' S hc hcall
  exact ⟨m', _, _, hm', F, C⟩

end Comp.X64

end Millipede
