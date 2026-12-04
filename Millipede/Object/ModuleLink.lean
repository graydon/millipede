module

public import Millipede.Object.ModuleInit
public import Millipede.Object.ModuleCost
public import Millipede.Object.ModuleProof

@[expose] public section

/-!
# The link of the modules

`linkImage` links the modules' objects in the given order, after checking that each module comes
after the modules it imports from, and the order in which `compileAll` compiles the modules is
such an order. The linked objects are then the objects of the selected program the modules make together,
renamed into the names of the linked program, and the link reserves that program's stack bound.
-/

namespace Millipede.Mod

/-- A loop over `l` whose body only ever yields ran the body successfully on every element, when
the loop succeeded. -/
theorem forIn_ok_all {α : Type} {l : List α} {f : α → Unit → Except String (ForInStep Unit)}
    {u : Unit} (h : forIn l () f = .ok u)
    (hy : ∀ a x, f a () = .ok x → x = .yield ()) :
    ∀ a ∈ l, ∃ x, f a () = .ok x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨x, hx, h⟩ := Link.bind_ok h
    cases hy a x hx
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, hx⟩
    · exact ih h b hb

/-- What a successful `linkChecks` checked. Every module was compiled for the link's target under
the link's options and has a list of callees for each function, no two modules export one name,
and each import names an export of the same signature, which returns at most two words and has an
instruction bound. -/
theorem linkChecks_ok {T : Tgt} {ms : List Out} {u : Unit} (h : linkChecks T ms = .ok u) :
    (∀ m ∈ ms, m.opts = T.opts ∧ m.exports.length = m.calls.length) ∧ ((expList ms).map (·.1)).Nodup ∧
    (∀ m ∈ ms, ∀ s ∈ m.imports, ∃ i, (mapOfList (expList ms))[s.name]? = some (i, s) ∧
      s.rets ≤ 2 ∧ s.pot.isSome = true) := by
  unfold linkChecks at h
  simp only at h
  split at h
  case h_2 => cases h
  rename_i first _
  by_cases hall : (ms.all fun m => m.opts == T.opts && m.prog == first.prog &&
    m.exports.length == m.calls.length) = true
  case neg => rw [ite_eq_right_of_eq_false _ _ (eq_false hall)] at h; cases h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall)] at h
  by_cases hone : ((List.filter (fun x => x.hasMain) ms).length == 1) = true
  case neg => rw [ite_eq_right_of_eq_false _ _ (eq_false hone)] at h; cases h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hone)] at h
  by_cases hnd : Link.namesNodup (List.map (fun x => x.fst) (expList ms)) = true
  case neg => rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at h; cases h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)] at h
  obtain ⟨u, hloop, -⟩ := Link.bind_ok h
  refine ⟨fun m hm => by have := List.all_eq_true.1 hall m hm; simp at this; exact ⟨this.1.1, this.2⟩,
    by simpa [Link.namesNodup] using hnd, ?_⟩
  · -- the import check: each import's lookup succeeded and passed both checks
    intro m hm s hs
    obtain ⟨x, hx⟩ := forIn_ok_all hloop (fun a x hx => by
      obtain ⟨_, -, hx⟩ := Link.bind_ok hx; cases hx; rfl) m hm
    obtain ⟨v, hv, -⟩ := Link.bind_ok hx
    obtain ⟨y, hy⟩ := forIn_ok_all hv (fun a x hx => by
      split at hx
      · cases hx
      · split at hx <;> split at hx <;> first | (cases hx; rfl) | cases hx) s hs
    split at hy
    · cases hy
    · rename_i i s' hlook
      split at hy <;> split at hy <;> (try cases hy)
      rename_i h1 h2
      simp only [beq_iff_eq] at h1
      subst h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨i, hlook, h2⟩

/-- A successful `linkChecks` found exactly one module that holds the entry function. -/
theorem linkChecks_main {T : Tgt} {ms : List Out} {u : Unit} (h : linkChecks T ms = .ok u) :
    (ms.filter (·.hasMain)).length = 1 := by
  unfold linkChecks at h
  simp only at h
  split at h
  case h_2 => cases h
  rename_i first _
  by_cases hall : (ms.all fun m => m.opts == T.opts && m.prog == first.prog &&
    m.exports.length == m.calls.length) = true
  case neg => rw [ite_eq_right_of_eq_false _ _ (eq_false hall)] at h; cases h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall)] at h
  by_cases hone : ((List.filter (fun x => x.hasMain) ms).length == 1) = true
  case neg => rw [ite_eq_right_of_eq_false _ _ (eq_false hone)] at h; cases h
  simpa using hone

/-- A successful `linkInOrder` found exactly one module that holds the entry function, which
`linkChecks` checks. -/
theorem linkInOrder_main {T : Tgt} {ms : List Out} {img : Image} (h : linkInOrder T ms = .ok img) :
    (ms.filter (·.hasMain)).length = 1 := by
  unfold linkInOrder at h
  obtain ⟨u, hc, -⟩ := Link.bind_ok h
  exact linkChecks_main hc

/-- What a successful `linkInOrder` checked and ran: the checks of `linkChecks`, the modules' order
and the link of the objects of the functions that the entry function reaches. -/
theorem linkInOrder_run {T : Tgt} {ms : List Out} {img : Image} (h : linkInOrder T ms = .ok img) :
    (∀ m ∈ ms, m.opts = T.opts ∧ m.exports.length = m.calls.length) ∧ ((expList ms).map (·.1)).Nodup ∧
    (∀ m ∈ ms, ∀ s ∈ m.imports, ∃ i, (mapOfList (expList ms))[s.name]? = some (i, s) ∧
      s.rets ≤ 2 ∧ s.pot.isSome = true) ∧
    inOrder ms (fun n => ((mapOfList (expList ms))[n]?).map (·.1)) = true ∧
      ∃ main, (idxOf (fnsOf ms))[entrySym]? = some main ∧
        keepFcOk (fcOf (fnsOf ms)) (reachFc (fcOf (fnsOf ms)) main) main = true ∧
        ((keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms).flatMap
          fun o => o.symbols.map (·.name)).Nodup ∧
        (∀ ob ∈ droppedObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms, ∀ sy ∈ ob.symbols,
          sy.name ∉ (keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms).flatMap
            fun o => o.symbols.map (·.name)) ∧
        Link.link (T.linkCfg entrySym (stackOf (T.target.frameModel.words T.k T.c) (fcOf (fnsOf ms))
          ((fnsOf ms).map (·.1.data)) main))
          (keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms) = .ok img := by
  unfold linkInOrder at h
  obtain ⟨u, hc, h⟩ := Link.bind_ok h
  obtain ⟨hcl, hnd, himp⟩ := linkChecks_ok hc
  refine ⟨hcl, hnd, himp, ?_⟩
  -- the order check
  by_cases hin : inOrder ms (ownerIn ms) = true
  case neg => simp only [hin] at h; cases h
  simp only [hin, ↓reduceIte, markedAt_reachMarks, keptIn_idxOf] at h
  dsimp only [bind, Except.bind] at h
  refine ⟨hin, ?_⟩
  split at h
  · rename_i main hmain
    refine ⟨main, hmain, ?_⟩
    by_cases hk : keepFcOk (fcOf (fnsOf ms)) (reachFc (fcOf (fnsOf ms)) main) main = true
    case neg => simp only [hk] at h <;> cases h
    simp only [hk, ↓reduceIte] at h
    by_cases hob : Link.namesNodup ((keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main))
      ms).flatMap fun o => o.symbols.map (·.name)) = true
    case neg => simp only [hob] at h <;> cases h
    simp only [hob, ↓reduceIte] at h
    by_cases hdr : ((droppedObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms).all
      fun o => o.symbols.all fun sy => !((keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main))
        ms).flatMap fun o => o.symbols.map (·.name)).contains sy.name) = true
    case neg => simp only [hdr] at h <;> cases h
    simp only [hdr, ↓reduceIte] at h
    refine ⟨hk, by simpa [Link.namesNodup] using hob, fun ob hob sy hsy => ?_, h⟩
    have := List.all_eq_true.1 (List.all_eq_true.1 hdr ob hob) sy hsy
    simpa using this
  · cases h

/-- What a successful `linkImage` checked and ran, with the run read when the modules come in
order. Each import names an export of the same signature, which returns at most two words and has
an instruction bound. -/
theorem linkImage_ok {T : Tgt} {ms : List Out} {img : Image} (h : linkImage T ms = .ok img) :
    (∀ m ∈ ms, m.exports.length = m.calls.length) ∧ ((expList ms).map (·.1)).Nodup ∧
    (∀ m ∈ ms, ∀ s ∈ m.imports, ∃ i, (mapOfList (expList ms))[s.name]? = some (i, s) ∧
      s.rets ≤ 2 ∧ s.pot.isSome = true) ∧
    (inOrder ms (fun n => ((mapOfList (expList ms))[n]?).map (·.1)) = true →
      ∃ main, (idxOf (fnsOf ms))[entrySym]? = some main ∧
        keepFcOk (fcOf (fnsOf ms)) (reachFc (fcOf (fnsOf ms)) main) main = true ∧
        ((keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms).flatMap
          fun o => o.symbols.map (·.name)).Nodup ∧
        (∀ ob ∈ droppedObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms, ∀ sy ∈ ob.symbols,
          sy.name ∉ (keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms).flatMap
            fun o => o.symbols.map (·.name)) ∧
        Link.link (T.linkCfg entrySym (stackOf (T.target.frameModel.words T.k T.c) (fcOf (fnsOf ms))
          ((fnsOf ms).map (·.1.data)) main))
          (keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms) = .ok img) := by
  unfold linkImage at h
  split at h
  · obtain ⟨hcl, hnd, himp, -, hrun⟩ := linkInOrder_run h
    exact ⟨fun m hm => (hcl m hm).2, hnd, himp, fun _ => hrun⟩
  · rename_i hn
    obtain ⟨u, hc, -⟩ := Link.bind_ok h
    obtain ⟨hcl, hnd, himp⟩ := linkChecks_ok hc
    exact ⟨fun m hm => (hcl m hm).2, hnd, himp, fun hin => absurd hin hn⟩

/-- A successful `linkImage` is a successful `linkInOrder` on the modules either in the given
order or in the order of `orderOuts`. -/
theorem linkImage_inOrder {T : Tgt} {ms : List Out} {img : Image} (h : linkImage T ms = .ok img) :
    ∃ ms', (ms' = ms ∨ orderOuts ms = .ok ms') ∧ linkInOrder T ms' = .ok img := by
  unfold linkImage at h
  split at h
  · exact ⟨ms, Or.inl rfl, h⟩
  · obtain ⟨-, -, h⟩ := Link.bind_ok h
    obtain ⟨ms', ho, h⟩ := Link.bind_ok h
    exact ⟨ms', Or.inr ho, h⟩

/-- Every module that `linkImage` links was compiled for the link's target under the link's
options. -/
theorem linkImage_opts {T : Tgt} {ms : List Out} {img : Image} (h : linkImage T ms = .ok img) :
    ∀ m ∈ ms, m.opts = T.opts := by
  unfold linkImage at h
  split at h
  · exact fun m hm => ((linkInOrder_run h).1 m hm).1
  · obtain ⟨u, hc, -⟩ := Link.bind_ok h
    exact fun m hm => ((linkChecks_ok hc).1 m hm).1

/-! ## Lookups by name -/

theorem foldl_insert_notin {β : Type} : ∀ (l : List (String × β)) (m : Std.HashMap String β)
    (k : String), k ∉ l.map (·.1) → (l.foldl (fun m (p : String × β) => m.insert p.1 p.2) m)[k]? = m[k]?
  | [], _, _, _ => rfl
  | (k', v') :: l, m, k, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [foldl_insert_notin l _ k h.2, Std.HashMap.getElem?_insert]
    simp [Ne.symm h.1]

theorem foldl_insert_get {β : Type} : ∀ (l : List (String × β)) (m : Std.HashMap String β)
    (k : String) (v : β), (l.map (·.1)).Nodup → (k, v) ∈ l →
      (l.foldl (fun m (p : String × β) => m.insert p.1 p.2) m)[k]? = some v
  | [], _, _, _, _, h => by simp at h
  | (k', v') :: l, m, k, v, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with h | h
    · cases h
      rw [foldl_insert_notin l _ _ hn.1, Std.HashMap.getElem?_insert_self]
    · exact foldl_insert_get l _ k v hn.2 h

/-- The map of a list of pairs whose names are distinct maps the name of each pair to its
value. -/
theorem mapOfList_get {β : Type} {l : List (String × β)} {k : String} {v : β}
    (hn : (l.map (·.1)).Nodup) (h : (k, v) ∈ l) : (mapOfList l)[k]? = some v :=
  foldl_insert_get l _ k v hn h

/-- The function of `fns` that has a name has that name's number. -/
theorem idxOf_get {fns : List (Sig × List String)} (hn : (fns.map (·.1.name)).Nodup) {G : Nat}
    {n : String} (h : (fns.map (·.1.name))[G]? = some n) : (idxOf fns)[n]? = some G :=
  mapOfList_get (by rw [List.zipIdx_map_fst]; exact hn) (List.mem_zipIdx_iff_getElem?.2 h)

theorem mem_expList {outs : List Out} {i : Nat} {out : Out} {sg : Sig} (ho : outs[i]? = some out)
    (hs : sg ∈ out.exports) : (sg.name, (i, sg)) ∈ expList outs := by
  simp only [expList, List.mem_flatMap, List.mem_map]
  exact ⟨(out, i), List.mem_zipIdx_iff_getElem?.2 ho, sg, hs, rfl⟩

theorem expList_names (outs : List Out) :
    (expList outs).map (·.1) = (outs.flatMap (·.exports)).map (·.name) := by
  simp only [expList, List.map_flatMap, List.map_map]
  rw [← List.zipIdx_map_fst 0 outs, List.flatMap_map, List.zipIdx_map_fst]
  rfl

/-- A field `field` of the signatures of the functions the link reads is that field of the modules'
exports, in order. -/
theorem fnsOf_map {β : Type} (field : Sig → β) {outs : List Out}
    (hl : ∀ m ∈ outs, m.exports.length = m.calls.length) :
    (fnsOf outs).map (fun x => field x.1) = (outs.flatMap (·.exports)).map field := by
  induction outs with
  | nil => rfl
  | cons m ms ih =>
    simp only [fnsOf, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    have : (m.exports.zip m.calls).map (fun x => field x.1) =
        ((m.exports.zip m.calls).map Prod.fst).map field := by rw [List.map_map]; rfl
    rw [this, List.map_fst_zip (by rw [hl m List.mem_cons_self]; exact Nat.le_refl _)]

theorem fnsOf_names {outs : List Out} (hl : ∀ m ∈ outs, m.exports.length = m.calls.length) :
    (fnsOf outs).map (·.1.name) = (outs.flatMap (·.exports)).map (·.name) :=
  fnsOf_map (·.name) hl

theorem offAt_mono {ι : Type} (len : ι → Nat) (l : List ι) {i m : Nat} (h : i ≤ m) :
    offAt len l i ≤ offAt len l m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [offAt, List.take_add, List.map_append, List.sum_append]
  omega

theorem callees_renN (renumbering : Nat → Nat) (n : String) (fn : Lin.Fn) :
    callees (fn.renN renumbering n) = (callees fn).map renumbering := by
  simp only [callees, Lin.Fn.renN, List.filterMap_map, List.map_filterMap]
  congr 1; funext i; cases i <;> rfl

/-- The names of the symbols of an assembled object are the names its program defines. -/
theorem assembleObj_symNames {A : Asm.Arch} {asm : Asm.Assembler A} {ex : List String}
    {P : Asm.Prog A} {obj : Obj} (h : Asm.assembleObj asm ex P = .ok obj) :
    obj.symbols.map (·.name) = P.defNames := by
  simp only [Asm.assembleObj, bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  simp only [pure, Except.pure] at h
  split at h
  · split at h
    · cases h; simp [Asm.Prog.defNames, asmFns_names P.funs 0 hr, asmData_names, asmBss_names]
    · cases h
  · cases h

section
variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- An export at a number below the offset of module `i` belongs to a module before `i`. -/
theorem Outs.export_before (H : Outs srcs outs) {G i : Nat} {sg : Sig}
    (h : (outs.flatMap (·.exports))[G]? = some sg) (hG : G < offAt Src.len srcs i) :
    ∃ m out, m < i ∧ outs[m]? = some out ∧ sg ∈ out.exports := by
  obtain ⟨m, out, j, ho, -, rfl, he⟩ := getElem?_flatMap_inv (·.exports) (·.exports.length) outs
    (fun _ _ => rfl) G sg h
  refine ⟨m, out, ?_, ho, List.mem_of_getElem? he⟩
  rw [H.off_eq] at hG
  refine Nat.lt_of_not_le fun hc => ?_
  have := offAt_mono (·.exports.length) outs hc
  omega

/-- The modules that `compileAll` compiled come in order: each after the modules it imports
from. -/
theorem Run.in_order (R : Run T o srcs outs pss) (hn : ((expList outs).map (·.1)).Nodup) :
    inOrder outs (fun n => ((mapOfList (expList outs))[n]?).map (·.1)) = true := by
  simp only [Mod.inOrder, List.all_eq_true]
  intro x hx sg hsg
  have ho := List.mem_zipIdx_iff_getElem?.1 hx
  obtain ⟨s, hs⟩ : ∃ s, srcs[x.2]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [← R.hOuts.length]; exact (List.getElem?_eq_some_iff.1 ho).1)⟩
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hsg
  obtain ⟨h1, h2⟩ := R.imports x.2 s x.1 g sg hs ho hg
  obtain ⟨m, out, hm, hom, hmem⟩ := R.hOuts.export_before h2 h1
  rw [mapOfList_get hn (mem_expList hom hmem)]
  simpa using hm

/-- A function of a module's view, at its number in the program the modules make together, is
exported under the name that the module gives it. -/
theorem Run.name_at (R : Run T o srcs outs pss) {m : Nat} {s : Src} {out : Out} {ps : Passes}
    (hs : srcs[m]? = some s) (ho : outs[m]? = some out) (hp : pss[m]? = some ps) {g : Nat}
    (hg : g < out.imports.length + s.len) :
    ∃ sg, (outs.flatMap (·.exports))[atM srcs m s g]? = some sg ∧
      (out.imports.map (·.name) ++ out.exports.map (·.name))[g]? = some sg.name := by
  have M := R.run m s out ps hs ho hp
  have hl := R.hOuts.len hs ho
  by_cases hb : g < out.imports.length
  · obtain ⟨-, h⟩ := R.imports m s out g out.imports[g] hs ho (List.getElem?_eq_getElem hb)
    exact ⟨_, h, by rw [List.getElem?_append_left (by simpa using hb)]; simp [hb]⟩
  · rw [atM_ge (by rw [← M.base]; omega), ← M.base]
    refine ⟨_, R.hOuts.sig ho (List.getElem?_eq_getElem (i := g - out.imports.length) (by omega)), ?_⟩
    rw [List.getElem?_append_right (by simp; omega)]
    simp [show g - out.imports.length < out.exports.length by omega]

theorem flatMap_congr2 {α β γ : Type} {f : α → List γ} {g : β → List γ} :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (∀ (m : Nat) a b, l1[m]? = some a → l2[m]? = some b → f a = g b) → l1.flatMap f = l2.flatMap g
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l1, b :: l2, h, H => by
    rw [List.flatMap_cons, List.flatMap_cons, H 0 a b rfl rfl,
      flatMap_congr2 l1 l2 (by simpa using h) fun m a b ha hb =>
        H (m + 1) a b (by simpa using ha) (by simpa using hb)]

theorem Outs.names_flat (H : Outs srcs outs) :
    (outs.flatMap (·.exports)).map (·.name) = srcs.flatMap fun s => s.lin.map (·.name) := by
  rw [List.map_flatMap]
  exact flatMap_congr2 outs srcs H.length fun m out s ho hs => H.names m s out hs ho

/-- The modules export as many functions as the program the modules make together has. -/
theorem Run.flat_length (R : Run T o srcs outs pss) :
    (outs.flatMap (·.exports)).length = (funsP srcs pss).length := by
  rw [glob_length_eq R.pss_len R.lens_p, R.hOuts.off_eq, ← R.hOuts.length, List.length_flatMap]
  simp [offAt]

/-- The frames and callees the link reads from the modules are those of the functions of the
program the modules make together. -/
theorem Run.fc_eq (R : Run T o srcs outs pss) (hl : ∀ m ∈ outs, m.exports.length = m.calls.length)
    (hn : ((outs.flatMap (·.exports)).map (·.name)).Nodup) :
    fcOf (fnsOf outs) = (funsP srcs pss).map fun f => (f.frame, callees f) := by
  have hlen : (fnsOf outs).length = (funsP srcs pss).length := by
    rw [← R.flat_length, ← List.length_map (f := fun x : Sig × List String => x.1.name),
      fnsOf_names hl, List.length_map]
  apply List.ext_getElem?
  intro G
  simp only [Mod.fcOf, List.getElem?_map]
  cases hf : (funsP srcs pss)[G]? with
  | none =>
    have : (fnsOf outs)[G]? = none := by
      rw [List.getElem?_eq_none_iff] at hf ⊢; omega
    simp [this]
  | some f =>
    obtain ⟨m, s, ps, j, hs, hp, hj, rfl, hb⟩ := glob_inv R.pss_len R.lens_p hf
    obtain ⟨out, ho, M, F⟩ := R.ps_at hs hp
    rw [renBlock_get] at hb
    cases hfp : ps.p[j]? with
    | none => simp [hfp] at hb
    | some fp =>
    cases hn' : (s.lin.map (·.name))[j]? with
    | none => simp [hfp, hn'] at hb
    | some nm =>
    simp only [hfp, hn', Option.bind_some, Option.map_some, Option.some.injEq] at hb
    subst hb
    have hje : j < out.exports.length := by rw [R.hOuts.len hs ho]; exact hj
    obtain ⟨sg, hsg⟩ : ∃ sg, out.exports[j]? = some sg := ⟨_, List.getElem?_eq_getElem hje⟩
    obtain ⟨-, -, -, -, hcalls, -⟩ := M.emit_inv
    have hcj : out.calls[j]? = some ((callees fp).map fun g =>
        (out.imports.map (·.name) ++ out.exports.map (·.name)).toArray[g]?.getD "") := by
      rw [hcalls, List.getElem?_map, hfp]; rfl
    rw [R.hOuts.off_eq, fnsOf, getElem?_flatMap (fun m : Out => m.exports.zip m.calls) (·.exports.length) outs
      (fun x hx => by simp [hl x hx]) m out j ho hje, zip_get hsg hcj]
    rw [M.exports.choose_spec] at hsg
    obtain ⟨-, -, fp', -, -, hfp', -, hfr, -⟩ := expsOf_get hsg
    rw [hfp] at hfp'; cases hfp'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, callees_renN, List.map_map]
    refine ⟨by rw [hfr]; rfl, List.map_congr_left fun g hg => ?_⟩
    obtain ⟨ins, hins, hg'⟩ := List.mem_filterMap.1 hg
    cases ins with
    | call g' a d =>
      cases hg'
      have hlt := wfFn_call (F.wf_p hfp) hins
      obtain ⟨sg', h1, h2⟩ := R.name_at hs ho hp (g := g) (by omega)
      have hi := idxOf_get (by rw [fnsOf_names hl]; exact hn)
        (show ((fnsOf outs).map (·.1.name))[atM srcs m s g]? = some sg'.name by
          rw [fnsOf_names hl, List.getElem?_map, h1]; rfl)
      unfold fnsOf at hi
      simp [List.getElem?_toArray, h2, Std.HashMap.getD_eq_getD_getElem?, hi]
    | _ => cases hg'

/-- The data blocks the link reads from the modules are those of the functions of the program the
modules make together. Each export records the data block of its function after the passes, and the
renumbering into the combined program keeps it. -/
theorem Run.data_eq (R : Run T o srcs outs pss) (hl : ∀ m ∈ outs, m.exports.length = m.calls.length) :
    (fnsOf outs).map (·.1.data) = (funsP srcs pss).map (·.data) := by
  rw [fnsOf_map (·.data) hl]
  apply List.ext_getElem?
  intro G
  simp only [List.getElem?_map]
  cases hf : (funsP srcs pss)[G]? with
  | none =>
    have : (outs.flatMap (·.exports))[G]? = none := by
      rw [List.getElem?_eq_none_iff] at hf ⊢; rw [R.flat_length]; exact hf
    simp [this]
  | some f =>
    -- `f` is function `j` of module `m` after its passes, renumbered
    obtain ⟨m, s, ps, j, hs, hp, hj, rfl, hb⟩ := glob_inv R.pss_len R.lens_p hf
    obtain ⟨out, ho, M, -⟩ := R.ps_at hs hp
    rw [renBlock_get] at hb
    cases hfp : ps.p[j]? with
    | none => simp [hfp] at hb
    | some fp =>
    cases hn' : (s.lin.map (·.name))[j]? with
    | none => simp [hfp, hn'] at hb
    | some nm =>
    simp only [hfp, hn', Option.bind_some, Option.map_some, Option.some.injEq] at hb
    subst hb
    have hje : j < out.exports.length := by rw [R.hOuts.len hs ho]; exact hj
    obtain ⟨sg, hsg⟩ : ∃ sg, out.exports[j]? = some sg := ⟨_, List.getElem?_eq_getElem hje⟩
    rw [R.hOuts.off_eq, getElem?_flatMap (·.exports) (·.exports.length) outs (fun _ _ => rfl) m out j ho hje,
      hsg]
    rw [M.exports.choose_spec] at hsg
    obtain ⟨-, -, fp', -, -, hfp', -, -, hd, -⟩ := expsOf_get hsg
    rw [hfp] at hfp'; cases hfp'
    simp [hd, Lin.Fn.renN]

/-- The function at the entry's number in the program the modules make together is exported under
the entry's symbol, when the module that holds the entry comes last. -/
theorem Run.entry_name (R : Run T o srcs outs pss) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) :
    ((outs.flatMap (·.exports)).map (·.name))[(combined srcs).1.main]? = some entrySym := by
  have hm := R.main_succ hlast ht
  have hL : ((outs.flatMap (·.exports)).map (·.name)).length = (combined srcs).1.main + 1 := by
    rw [List.length_map, R.flat_length, hm]
  rw [show (combined srcs).1.main = ((outs.flatMap (·.exports)).map (·.name)).length - 1 by omega,
    ← List.getLast?_eq_getElem?, R.hOuts.names_flat]
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hlast
  obtain ⟨t, h⟩ := Option.isSome_iff_exists.1 ht
  simp [List.flatMap_append, Src.lin, h]

/-- The entry of the program the modules make together is one of its functions, when the module
that holds the entry comes last. -/
theorem Run.main_lt (R : Run T o srcs outs pss) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) : (combined srcs).1.main < (combined srcs).1.funs.length := by
  have hl1 : Lens srcs pss (·.f1) := R.lens _ fun F => F.lengths.1
  have hlp : (funsP srcs pss).length = (combined srcs).1.funs.length := by
    rw [glob_length R.lens_q R.lens_p, glob_length hl1 R.lens_q, R.length_f1]
  have := R.main_succ hlast ht
  omega

/-- An object that `asmPart` made is the part renamed by the renaming, assembled. -/
theorem asmPart_ren {ren : (String → String) → T.arch.SInstr → T.arch.SInstr} (RL : RenLaws T.asm ren)
    {mod : String} {fwd : String → String} {part : Asm.Prog T.arch} {ob : Obj}
    (h : asmPart T mod fwd part = .ok ob) :
    (∃ ex, Asm.assembleObj T.asm ex (renP ren fwd part) = .ok ob) ∧
      ob.symbols.map (·.name) = part.defNames.map fwd := by
  simp only [asmPart] at h
  obtain ⟨obj0, ha, h⟩ := Link.bind_ok h
  split at h
  · rename_i hr
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hn := assembleObj_symNames ha
    have hsub : ∀ x ∈ part.defNames ++ part.defNames, x ∈ obj0.names := by
      intro x hx
      have : x ∈ part.defNames := by rcases List.mem_append.1 hx with hx | hx <;> exact hx
      simp only [Obj.names, List.mem_append]; left; rw [hn]; exact this
    refine ⟨⟨_, assembleObj_ren RL ha fun a ha' b hb' he =>
      renameOk_inj hr a (hsub a ha') b (hsub b hb') he⟩, ?_⟩
    simp [Obj.rename, ← hn, List.map_map, Function.comp_def]
  · cases h

/-- The objects that the link keeps are objects of a selected program renamed into the names of the
linked program, when each of its functions and buffers is, after renaming by `symRen`, one that a
module selected, renamed by the module's renaming, and each of its functions is kept. -/
theorem Run.objectsKept (R : Run T o srcs outs pss)
    {ren : (String → String) → T.arch.SInstr → T.arch.SInstr} (RL : RenLaws T.asm ren)
    {A : Asm.Prog T.arch} {symRen : String → String} {kept : String → Bool}
    (hf : ∀ f ∈ A.funs, ∃ m s out ps sel, ModSel T srcs outs pss m s out ps sel ∧
      ∃ r ∈ sel, renFn ren symRen f = renFn ren (fwdOf s out) r.1 ∧ kept (symRen f.name) = true)
    (hd : ∀ d ∈ A.data, ∃ m s out ps sel, ModSel T srcs outs pss m s out ps sel ∧
      ∃ r ∈ sel, ∃ e ∈ r.2, (symRen d.1, d.2) = (fwdOf s out e.1, e.2))
    (hb : A.bss = [])
    (hnames : ((keptObjs kept outs).flatMap fun o => o.symbols.map (·.name)).Nodup) :
    Asm.ObjectsOf T.asm (renP ren symRen A) (keptObjs kept outs) := by
  have hdobj : ∀ m s out ps sel, ModSel T srcs outs pss m s out ps sel →
      ∃ j, Asm.PartObj T.asm (keptObjs kept outs)
        (renP ren (fwdOf s out) (dataPart (sel.flatMap (·.2)))) j out.dobj := by
    intro m s out ps sel ⟨hs, ho, hp, hsel⟩
    obtain ⟨sel', hsel', -, hdo, -, -⟩ := (R.run m s out ps hs ho hp).emit_inv
    rw [hsel] at hsel'; cases hsel'
    have hm : out.dobj ∈ keptObjs kept outs :=
      List.mem_flatMap.2 ⟨out, List.mem_of_getElem? ho, by simp⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    exact ⟨j, hj, (asmPart_ren RL hdo).1⟩
  refine ⟨fun f hf' => ?_, fun d hd' => ?_, fun b hb' => ?_, hnames⟩
  · obtain ⟨f, hfA, rfl⟩ := List.mem_map.1 hf'
    obtain ⟨m, s, out, ps, sel, ⟨hs, ho, hp, hsel⟩, r, hr, he, hk⟩ := hf f hfA
    obtain ⟨sel', hsel', hfo, -, -, -⟩ := (R.run m s out ps hs ho hp).emit_inv
    rw [hsel] at hsel'; cases hsel'
    obtain ⟨jr, hjr⟩ := List.mem_iff_getElem?.1 hr
    have hlen := length_mapM_ok hfo
    obtain ⟨ob, hob⟩ : ∃ ob, out.fobjs[jr]? = some ob := ⟨_, List.getElem?_eq_getElem (by
      have := (List.getElem?_eq_some_iff.1 hjr).1; omega)⟩
    obtain ⟨r', hr', hro⟩ := mapM_ok_get hfo jr ob hob
    rw [hjr] at hr'; cases hr'
    obtain ⟨hasm, hsym⟩ := asmPart_ren RL hro
    have hname : symRen f.name = fwdOf s out r.1.name := by
      have := congrArg Asm.Fn.name he; simpa [renFn] using this
    have hm : ob ∈ keptObjs kept outs := by
      refine List.mem_flatMap.2 ⟨out, List.mem_of_getElem? ho, List.mem_append_left _ ?_⟩
      refine List.mem_filter.2 ⟨List.mem_of_getElem? hob, List.any_eq_true.2 ?_⟩
      have : fwdOf s out r.1.name ∈ ob.symbols.map (·.name) := by
        rw [hsym]; simp [Asm.Prog.defNames]
      obtain ⟨sy, hsy, hsn⟩ := List.mem_map.1 this
      exact ⟨sy, hsy, by rw [hsn, ← hname]; exact hk⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    refine ⟨_, j, ob, ⟨hj, hasm⟩, ?_⟩
    rw [he]; simp [renP]
  · obtain ⟨d, hdA, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨m, s, out, ps, sel, H, r, hr, e, he, hde⟩ := hd d hdA
    obtain ⟨j, hj⟩ := hdobj m s out ps sel H
    refine ⟨_, j, out.dobj, hj, ?_⟩
    rw [hde]; simp only [renP, dataPart, List.mem_map, List.mem_flatMap]
    exact ⟨e, ⟨r, hr, he⟩, rfl⟩
  · simp [renP, hb] at hb'

end

end Millipede.Mod
