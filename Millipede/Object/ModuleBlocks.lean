module

public import Millipede.Top.Modules
public import Millipede.RegAlloc.ModCongr
public import Millipede.Object.LinkProof

@[expose] public section

/-!
# The program the modules make together, as blocks

`Mod.renumber` puts the functions of each module, renamed, one block after another. The block of
module number `m` starts at the sum of the lengths of the blocks before it, which `offAt` names.
`all2_flatMap` splits a check of two lists of blocks into a check of each pair of blocks at its
offset, and `getElem?_flatMap` looks a function of the program up in its block.
-/

namespace Millipede.Mod

open Lin (Instr)

/-- The offset of block number `m` of `l`, whose blocks have the lengths `len`. -/
def offAt {ι : Type} (len : ι → Nat) (l : List ι) (m : Nat) : Nat := ((l.take m).map len).sum

theorem offAt_zero {ι : Type} (len : ι → Nat) (l : List ι) : offAt len l 0 = 0 := by
  simp [offAt]

theorem offAt_cons_succ {ι : Type} (len : ι → Nat) (x : ι) (l : List ι) (m : Nat) :
    offAt len (x :: l) (m + 1) = len x + offAt len l m := by
  simp [offAt]

/-- A lookup in a list of blocks at the offset of block `m` plus `j` is a lookup in block `m`. -/
theorem getElem?_flatMap {ι α : Type} (f : ι → List α) (len : ι → Nat) :
    ∀ (l : List ι), (∀ x ∈ l, (f x).length = len x) → ∀ (m : Nat) (x : ι) (j : Nat),
      l[m]? = some x → j < len x → (l.flatMap f)[offAt len l m + j]? = (f x)[j]?
  | [], _, _, _, _, h, _ => by simp at h
  | y :: l, hl, 0, x, j, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [offAt_zero, Nat.zero_add, List.flatMap_cons,
      List.getElem?_append_left (by rw [hl _ List.mem_cons_self]; exact hj)]
  | y :: l, hl, m + 1, x, j, h, hj => by
    simp only [List.getElem?_cons_succ] at h
    rw [offAt_cons_succ, List.flatMap_cons, Nat.add_assoc,
      List.getElem?_append_right (by rw [hl _ List.mem_cons_self]; omega), hl _ List.mem_cons_self,
      Nat.add_sub_cancel_left]
    exact getElem?_flatMap f len l (fun z hz => hl z (List.mem_cons_of_mem _ hz)) m x j h hj

/-- The offset of a block is at most the total length of the blocks. -/
theorem offAt_add_le {ι α : Type} (f : ι → List α) (len : ι → Nat) :
    ∀ (l : List ι), (∀ x ∈ l, (f x).length = len x) → ∀ (m : Nat) (x : ι),
      l[m]? = some x → offAt len l m + len x ≤ (l.flatMap f).length
  | [], _, _, _, h => by simp at h
  | y :: l, hl, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [offAt_zero, List.flatMap_cons, hl _ List.mem_cons_self]
  | y :: l, hl, m + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have := offAt_add_le f len l (fun z hz => hl z (List.mem_cons_of_mem _ hz)) m x h
    rw [offAt_cons_succ, List.flatMap_cons, List.length_append, hl _ List.mem_cons_self]
    omega

/-- A check of two lists position by position splits at a boundary of equal lengths. -/
theorem all2_append {α β : Type} (f : Nat → α → β → Bool) :
    ∀ (k : Nat) (a : List α) (b : List β) (a' : List α) (b' : List β), b.length = a.length →
      RegAlloc.all2 f k (a ++ a') (b ++ b') = (RegAlloc.all2 f k a b && RegAlloc.all2 f (k + a.length) a' b')
  | k, [], [], a', b', _ => by simp [RegAlloc.all2]
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h
  | k, x :: a, y :: b, a', b', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, RegAlloc.all2, all2_append f (k + 1) a b a' b' h, Bool.and_assoc,
      List.length_cons]
    rw [show k + 1 + a.length = k + (a.length + 1) by omega]

/-- A check of two lists of blocks holds when the check of each pair of blocks holds at the
block's offset and the paired blocks have equal lengths. -/
theorem all2_flatMap {ι α β : Type} (F : Nat → α → β → Bool) (f : ι → List α) (g : ι → List β)
    (len : ι → Nat) :
    ∀ (l : List ι) (k : Nat), (∀ x ∈ l, (f x).length = len x ∧ (g x).length = len x) →
      (∀ m x, l[m]? = some x → RegAlloc.all2 F (k + offAt len l m) (f x) (g x) = true) →
      RegAlloc.all2 F k (l.flatMap f) (l.flatMap g) = true
  | [], _, _, _ => rfl
  | y :: l, k, hl, h => by
    rw [List.flatMap_cons, List.flatMap_cons,
      all2_append F k (f y) (g y) _ _ (by rw [(hl y List.mem_cons_self).1, (hl y List.mem_cons_self).2])]
    have h0 := h 0 y rfl
    rw [offAt_zero, Nat.add_zero] at h0
    rw [h0, Bool.true_and]
    refine all2_flatMap F f g len l _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) fun m x hx => ?_
    have := h (m + 1) x (by simpa using hx)
    rwa [offAt_cons_succ, ← Nat.add_assoc, ← (hl y List.mem_cons_self).1] at this

end Millipede.Mod

namespace Millipede.Mod

/-! ## The layout and the signatures of the driver -/

/-- The numbers of the functions of `ns` from `off` inserted into `idx`. -/
def insNames (ns : List String) (off : Nat) (idx : Std.HashMap String Nat) : Std.HashMap String Nat :=
  (ns.zipIdx off).foldl (fun m (n, i) => m.insert n i) idx

/-- The signatures `sgs` inserted into `h` by name. -/
def insSigs (sgs : List Sig) (h : Std.HashMap String Sig) : Std.HashMap String Sig :=
  sgs.foldl (fun h sg => h.insert sg.name sg) h

/-- The number of functions of a module. -/
def Src.len (s : Src) : Nat := s.lin.length

theorem layout_get : ∀ (srcs : List Src) (off : Nat) (idx : Std.HashMap String Nat) (m : Nat),
    (layout srcs off idx).1[m]? = (srcs[m]?).map fun s =>
      (off + offAt Src.len srcs m,
        atOf (layout (srcs.take m) off idx).2 s.imports (off + offAt Src.len srcs m))
  | [], _, _, _ => rfl
  | s :: ss, off, idx, 0 => by simp [layout, offAt_zero]
  | s :: ss, off, idx, m + 1 => by
    simp only [layout, List.getElem?_cons_succ, List.take_succ_cons, offAt_cons_succ]
    rw [layout_get ss]
    simp only [Src.len, List.length_map, Nat.add_assoc]

theorem layout_length : ∀ (srcs : List Src) (off : Nat) (idx : Std.HashMap String Nat),
    (layout srcs off idx).1.length = srcs.length
  | [], _, _ => rfl
  | s :: ss, off, idx => by simp [layout, layout_length ss]

/-- What a successful `compileAll.go` gives: the outputs `rest` after `acc`, one for each module,
each compiled against the signatures that `h` and the outputs before it export. -/
theorem compileAll_go {T : Tgt} {o : Compile.Options} :
    ∀ (srcs : List Src) (acc : List Out) (h : Std.HashMap String Sig) (outs : List Out),
      compileAll.go T o srcs acc h = .ok outs → ∃ rest, outs = acc.reverse ++ rest ∧
        rest.length = srcs.length ∧ ∀ m s, srcs[m]? = some s → ∃ out, rest[m]? = some out ∧
          compile T o s (((rest.take m).foldl (fun h out => insSigs out.exports h) h)[·]?) = .ok out
  | [], acc, h, outs, hg => by
    simp only [compileAll.go, Except.ok.injEq] at hg
    exact ⟨[], by simp [hg], rfl, fun m s hs => by simp at hs⟩
  | s :: ss, acc, h, outs, hg => by
    simp only [compileAll.go] at hg
    obtain ⟨out, ho, hg⟩ := Link.bind_ok hg
    obtain ⟨rest, rfl, hl, hr⟩ := compileAll_go ss (out :: acc) _ outs hg
    refine ⟨out :: rest, by simp, by simp [hl], fun m s' hs' => ?_⟩
    cases m with
    | zero => simp at hs'; subst hs'; exact ⟨out, rfl, by simpa using ho⟩
    | succ m =>
      obtain ⟨out', h1, h2⟩ := hr m s' (by simpa using hs')
      exact ⟨out', by simpa using h1, by simpa [insSigs] using h2⟩

theorem compileAll_ok {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    (hg : compileAll T o srcs = .ok outs) : outs.length = srcs.length ∧
      ∀ m s, srcs[m]? = some s → ∃ out, outs[m]? = some out ∧
        compile T o s (((outs.take m).foldl (fun h out => insSigs out.exports h) {})[·]?) = .ok out := by
  obtain ⟨rest, rfl, hl, hr⟩ := compileAll_go srcs [] {} outs hg
  simpa using ⟨hl, hr⟩

end Millipede.Mod

namespace Millipede.Mod

/-- What a successful compile of a module that accepts the C calls `cOk` accepts did, up to the
passes and its exports. -/
theorem compileCalls_ok {T : Tgt} {o : Compile.Options} {cOk : List Lin.Fn → Bool} {s : Src}
    {sigs : String → Option Sig} {out : Out} (h : compileCalls T o cOk s sigs = .ok out) :
    ∃ imps ps, importSigs s sigs = .ok imps ∧
      passes T o (imps.toArray[·]?) imps.length (argWordsAt s.words imps.length) s.lin = .ok ps ∧
      out.imports = imps ∧
      out.exports = expsOf imps.length s.lin ps ps.pot.get
        (stacksOf (T.target.frameModel.words T.k T.c) imps ps.p) s.convOf ∧
      (∀ sg ∈ out.exports, sg.stack ≤ maxStack) ∧
      (∀ j sg, out.exports[j]? = some sg → T.entryPinsOk (s.words.getD j 0 - Flat.FR) sg = true) ∧
      emit T s imps ps out.exports = .ok ((out.fobjs, out.dobj), out.calls) ∧ T.guard = true ∧
      out.hasMain = s.top.isSome ∧ cOk ps.p = true ∧
      out.opts = T.opts := by
  simp only [compileCalls] at h
  cases hg : T.guard
  case false => simp [hg] at h; cases h
  simp only [hg, ↓reduceIte] at h
  obtain ⟨imps, hi, h⟩ := Link.bind_ok h
  cases he : s.lin.isEmpty
  case true => simp only [he, ↓reduceIte] at h; obtain ⟨_, h', _⟩ := Link.bind_ok h; cases h'
  simp only [he, Bool.false_eq_true, ↓reduceIte] at h
  cases hwf : s.words.all (Flat.FR ≤ ·)
  case false => simp [hwf] at h; cases h
  simp only [hwf] at h
  obtain ⟨ps, hp, h⟩ := Link.bind_ok h
  cases hc : cOk ps.p
  case false => simp [hc] at h; cases h
  simp only [hc] at h
  generalize hx : expsOf imps.length s.lin ps ps.pot.get
    (stacksOf (T.target.frameModel.words T.k T.c) imps ps.p) s.convOf = exps at h
  cases hs : exps.all (fun sg => decide (sg.stack ≤ maxStack))
  case false => simp [hs] at h; cases h
  simp only [hs] at h
  cases hb : (exps.zipIdx.filter fun x => !T.entryPinsOk (s.words.getD x.2 0 - Flat.FR) x.1).isEmpty
  case false => simp only [hb] at h; cases h
  simp only [hb] at h
  obtain ⟨r, hr, h⟩ := Link.bind_ok h
  cases h
  refine ⟨imps, ps, hi, hp, rfl, hx.symm, fun sg hsg => ?_, fun j sg hj => ?_, hr, rfl, rfl, hc, rfl⟩
  · simpa using List.all_eq_true.1 hs sg hsg
  · -- the export `j` is the pair `(sg, j)` of `exps.zipIdx`, which the check leaves out
    have hm : (sg, j) ∈ exps.zipIdx := List.mem_iff_getElem?.2 ⟨j, by simp [List.getElem?_zipIdx, hj]⟩
    have hf := fun hbad => List.isEmpty_iff.1 hb ▸ List.mem_filter.2 ⟨hm, hbad⟩
    cases hok : T.entryPinsOk (s.words.getD j 0 - Flat.FR) sg
    · exact absurd (hf (show (!T.entryPinsOk (s.words.getD j 0 - Flat.FR) sg) = true by
        rw [hok]; rfl)) List.not_mem_nil
    · rfl

/-- What a successful compile of a module did, up to the passes and its exports. -/
theorem compile_ok {T : Tgt} {o : Compile.Options} {s : Src} {sigs : String → Option Sig}
    {out : Out} (h : compile T o s sigs = .ok out) :
    ∃ imps ps, importSigs s sigs = .ok imps ∧
      passes T o (imps.toArray[·]?) imps.length (argWordsAt s.words imps.length) s.lin = .ok ps ∧
      out.imports = imps ∧
      out.exports = expsOf imps.length s.lin ps ps.pot.get
        (stacksOf (T.target.frameModel.words T.k T.c) imps ps.p) s.convOf ∧
      (∀ sg ∈ out.exports, sg.stack ≤ maxStack) ∧
      (∀ j sg, out.exports[j]? = some sg → T.entryPinsOk (s.words.getD j 0 - Flat.FR) sg = true) ∧
      emit T s imps ps out.exports = .ok ((out.fobjs, out.dobj), out.calls) ∧ T.guard = true ∧
      out.hasMain = s.top.isSome ∧ noCCalls ps.p = true ∧
      out.opts = T.opts :=
  compileCalls_ok h

end Millipede.Mod

namespace Millipede.Mod

/-- What a successful run of the passes on a module did. -/
theorem passes_ok {T : Tgt} {o : Compile.Options} {sigs : Nat → Option Sig} {base : Nat}
    {ws : Nat → Nat} {own : List Lin.Fn} {ps : Passes}
    (h : passes T o sigs base ws own = .ok ps) :
    ∃ cl, ps.f1 = (if o.idOps then own.map RegAlloc.idOpsFn else own) ∧
      (ps.qb, ps.fs) = branchStep o base ps.f1 ∧ frontOk o sigs base ps.f1 ps.qb ps.fs = true ∧
      ps.cs = copiesOwn T.cls ws sigs base ps.qb ∧ ps.zs = zerosOwn sigs base ws ps.qb ∧
      callsPassZeros (zerosAtView sigs base ps.zs) ps.qb = true ∧
      ps.q = withCopies base ps.cs ps.zs ps.qb ∧
      attempt T o sigs base ps.q cl = (ps.p, ps.maps, ps.lv, true) ∧
      ps.pot = potOf T sigs base ps.p ps.lv := by
  simp only [passes] at h
  generalize hq : branchStep o base _ = qf at h
  cases hf : frontOk o sigs base (if o.idOps then own.map RegAlloc.idOpsFn else own) qf.1 qf.2
  case false => simp [hf] at h; cases h
  simp only [hf] at h
  cases hz : callsPassZeros (zerosAtView sigs base (zerosOwn sigs base ws qf.1)) qf.1
  case false => simp [hz] at h; cases h
  simp only [hz] at h
  generalize ha : attempt T o sigs base (withCopies base (copiesOwn T.cls ws sigs base qf.1)
    (zerosOwn sigs base ws qf.1) qf.1)
    { T.cls with words := some ws } = a at h
  obtain ⟨p, maps, lv, ok⟩ := a
  cases ok
  case true =>
    simp only [↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
    subst h
    exact ⟨_, rfl, hq.symm, hf, rfl, rfl, hz, rfl, ha, rfl⟩
  case false =>
    generalize ha' : attempt T o sigs base (withCopies base (copiesOwn T.cls ws sigs base qf.1)
    (zerosOwn sigs base ws qf.1) qf.1)
      T.cls0 = a at h
    obtain ⟨p', maps', lv', ok'⟩ := a
    cases ok'
    · simp at h; cases h
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind,
        Except.ok.injEq] at h
      subst h
      exact ⟨T.cls0, rfl, hq.symm, hf, rfl, rfl, hz, rfl, ha', rfl⟩

theorem branchStep_len (o : Compile.Options) (base : Nat) (f1 : List Lin.Fn) :
    (branchStep o base f1).1.length = f1.length ∧
      (branchStep o base f1).2.size = base + f1.length := by
  unfold branchStep branchOwn
  split
  · dsimp only; split <;> simp
  · simp

/-- A lookup in a list of blocks falls in one block. -/
theorem getElem?_flatMap_inv {ι α : Type} (f : ι → List α) (len : ι → Nat) :
    ∀ (l : List ι), (∀ x ∈ l, (f x).length = len x) → ∀ (G : Nat) (y : α),
      (l.flatMap f)[G]? = some y → ∃ m x j, l[m]? = some x ∧ j < len x ∧
        G = offAt len l m + j ∧ (f x)[j]? = some y
  | [], _, _, _, h => by simp at h
  | z :: l, hl, G, y, h => by
    rw [List.flatMap_cons] at h
    by_cases hG : G < (f z).length
    · rw [List.getElem?_append_left hG] at h
      exact ⟨0, z, G, rfl, by rw [← hl z List.mem_cons_self]; exact hG,
        by rw [offAt_zero, Nat.zero_add], h⟩
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨m, x, j, h1, h2, h3, h4⟩ := getElem?_flatMap_inv f len l
        (fun w hw => hl w (List.mem_cons_of_mem _ hw)) _ y h
      refine ⟨m + 1, x, j, by simpa using h1, h2, ?_, h4⟩
      rw [offAt_cons_succ, ← hl z List.mem_cons_self]
      omega

theorem length_mapM_ok {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → r.length = l.length
  | [], r, h => by simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | x :: xs, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, -, h⟩ := Link.bind_ok h
    obtain ⟨ys, hys, h⟩ := Link.bind_ok h
    cases h
    simp [length_mapM_ok hys]

theorem importSigs_length {s : Src} {sigs : String → Option Sig} {imps : List Sig}
    (h : importSigs s sigs = .ok imps) : imps.length = s.imports.length := by
  unfold importSigs at h
  exact length_mapM_ok h

end Millipede.Mod

namespace Millipede.Mod

theorem mapM_ok_get {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → ∀ (i : Nat) (y : β), r[i]? = some y →
      ∃ x, l[i]? = some x ∧ f x = .ok y
  | [], r, h, i, y, hy => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp at hy
  | x :: xs, r, h, i, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨y0, hy0, h⟩ := Link.bind_ok h
    obtain ⟨ys, hys, h⟩ := Link.bind_ok h
    cases h
    cases i with
    | zero => simp at hy; subst hy; exact ⟨x, rfl, hy0⟩
    | succ i => simpa using mapM_ok_get hys i y (by simpa using hy)

/-- The lookup of one import name `n` that `importSigs` makes, when it finds `sg`: `n` is not the
entry function, and `sigs` gives `sg` under `n`, which is `sg`'s name. -/
theorem importSigs_one {s : Src} {sigs : String → Option Sig} {n : String} {sg : Sig}
    (hf : (if n == entrySym then throw s!"module {s.name}: imports the entry function" else
      match sigs n with
      | some sg => if sg.name == n then pure sg
        else throw s!"module {s.name}: the signature of {n} does not match"
      | none => throw s!"module {s.name}: no signature for {n}" : Except String Sig) = .ok sg) :
    n ≠ entrySym ∧ sigs n = some sg ∧ sg.name = n := by
  by_cases he : n = entrySym
  · simp [he] at hf
  simp only [he, beq_iff_eq, ite_false] at hf
  revert hf
  cases sigs n with
  | none => intro hf; cases hf
  | some sg' =>
    dsimp only
    split
    · rename_i heq; intro hf; cases hf; exact ⟨he, rfl, by simpa using heq⟩
    · intro hf; cases hf

/-- An import of a module found among the signatures `sigs`. -/
theorem importSigs_get {s : Src} {sigs : String → Option Sig} {imps : List Sig}
    (h : importSigs s sigs = .ok imps) {g : Nat} {sg : Sig} (hg : imps[g]? = some sg) :
    ∃ n, s.imports[g]? = some n ∧ sigs n = some sg := by
  obtain ⟨n, hn, hf⟩ := mapM_ok_get h g sg hg
  exact ⟨n, hn, (importSigs_one hf).2.1⟩

/-- Each import of a module is the signature that `sigs` gives under its name. -/
theorem importSigs_name {s : Src} {sigs : String → Option Sig} {imps : List Sig}
    (h : importSigs s sigs = .ok imps) {sg : Sig} (hs : sg ∈ imps) : sigs sg.name = some sg := by
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hs
  obtain ⟨n, -, hf⟩ := mapM_ok_get h g sg hg
  obtain ⟨-, h1, h2⟩ := importSigs_one hf
  rw [h2]; exact h1

/-- The signatures that `importSigs` finds carry the names the module imports. -/
theorem importSigs_names {s : Src} {sigs : String → Option Sig} {imps : List Sig}
    (h : importSigs s sigs = .ok imps) : imps.map (·.name) = s.imports := by
  apply List.ext_getElem?
  intro g
  rw [List.getElem?_map]
  cases hg : imps[g]? with
  | none =>
    have := importSigs_length h
    simp only [Option.map_none]
    exact (List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.1 hg; omega)).symm
  | some sg =>
    obtain ⟨n, hn, hf⟩ := mapM_ok_get h g sg hg
    rw [hn, Option.map_some, (importSigs_one hf).2.2]

/-- No module imports the entry function, which `importSigs` checks. -/
theorem importSigs_noEntry {s : Src} {sigs : String → Option Sig} {imps : List Sig}
    (h : importSigs s sigs = .ok imps) : ∀ n ∈ s.imports, n ≠ entrySym := by
  intro n hn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hn
  obtain ⟨sg, hsg⟩ : ∃ sg, imps[g]? = some sg := by
    have := importSigs_length h
    exact ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hg).1; omega)⟩
  obtain ⟨n', hn', hf⟩ := mapM_ok_get h g sg hsg
  rw [hg] at hn'; cases hn'
  exact (importSigs_one hf).1

theorem layout_append_snd (l' : List Src) : ∀ (l : List Src) (off : Nat) (idx : Std.HashMap String Nat),
    (layout (l ++ l') off idx).2 = (layout l' (off + (l.map Src.len).sum) (layout l off idx).2).2
  | [], off, idx => by simp [layout]
  | s :: l, off, idx => by
    simp only [List.cons_append, layout, List.map_cons, List.sum_cons]
    rw [layout_append_snd l' l]
    simp only [Src.len, List.length_map, Nat.add_assoc]

/-- The numbers of the functions by name and the signatures by name agree: a name has a number in
neither or a number `G` below `bound` whose signature `sig G` is the name's signature. -/
def Agree (sig : Nat → Option Sig) (idx : Std.HashMap String Nat) (h : Std.HashMap String Sig)
    (bound : Nat) : Prop :=
  ∀ n : String, (idx[n]? = none ∧ h[n]? = none) ∨ ∃ G, idx[n]? = some G ∧ G < bound ∧ h[n]? = sig G

theorem Agree.ins {sig : Nat → Option Sig} : ∀ (sgs : List Sig) {idx : Std.HashMap String Nat}
    {h : Std.HashMap String Sig} {off : Nat}, Agree sig idx h off →
    (∀ j sg, sgs[j]? = some sg → sig (off + j) = some sg) →
    Agree sig (insNames (sgs.map (·.name)) off idx) (insSigs sgs h) (off + sgs.length)
  | [], _, _, _, hA, _ => by simpa [insNames, insSigs] using hA
  | sg :: sgs, idx, h, off, hA, hs => by
    have hA' : Agree sig (idx.insert sg.name off) (h.insert sg.name sg) (off + 1) := by
      unfold Agree; intro n
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq]
      by_cases hn : sg.name = n
      · simp only [hn, ↓reduceIte, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and,
          false_or]
        exact ⟨by omega, by simpa using (hs 0 sg rfl).symm⟩
      · simp only [hn, ↓reduceIte]
        rcases hA n with h0 | ⟨G, h1, h2, h3⟩
        · exact .inl h0
        · exact .inr ⟨G, h1, by omega, h3⟩
    have := Agree.ins sgs hA' fun j sg' hj => by
      have := hs (j + 1) sg' (by simpa using hj)
      rwa [show off + (j + 1) = off + 1 + j by omega] at this
    simpa [insNames, insSigs, List.zipIdx_cons, Nat.add_assoc, Nat.add_comm 1] using this

end Millipede.Mod

namespace Millipede.Mod

theorem offAt_congr {ι κ : Type} (f : ι → Nat) (g : κ → Nat) :
    ∀ (l1 : List ι) (l2 : List κ), l1.length = l2.length →
      (∀ (i : Nat) (x : ι) (y : κ), l1[i]? = some x → l2[i]? = some y → f x = g y) → ∀ m, offAt f l1 m = offAt g l2 m
  | [], [], _, _, m => by simp [offAt]
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h
  | x :: l1, y :: l2, hl, h, 0 => by simp [offAt_zero]
  | x :: l1, y :: l2, hl, h, m + 1 => by
    rw [offAt_cons_succ, offAt_cons_succ, h 0 x y rfl rfl,
      offAt_congr f g l1 l2 (by simpa using hl) (fun i a b ha hb => h (i + 1) a b ha hb) m]

/-- The facts of the driver's modules that the proofs below read: `outs` has one output for each
module of `srcs`, whose exports have the module's names, one for each of its functions. -/
structure Outs (srcs : List Src) (outs : List Out) : Prop where
  length : outs.length = srcs.length
  names : ∀ (m : Nat) (s : Src) (out : Out), srcs[m]? = some s → outs[m]? = some out →
    out.exports.map (·.name) = s.lin.map (·.name)

theorem Outs.len {srcs : List Src} {outs : List Out} (H : Outs srcs outs) {m : Nat} {s : Src}
    {out : Out} (hs : srcs[m]? = some s) (ho : outs[m]? = some out) :
    out.exports.length = s.len := by
  have := congrArg List.length (H.names m s out hs ho)
  simpa [Src.len] using this

theorem Outs.off_eq {srcs : List Src} {outs : List Out} (H : Outs srcs outs) (m : Nat) :
    offAt Src.len srcs m = offAt (·.exports.length) outs m :=
  offAt_congr _ _ srcs outs H.length.symm (fun _ _ _ hs ho => (H.len hs ho).symm) m

theorem Outs.sig {srcs : List Src} {outs : List Out} (H : Outs srcs outs) {m : Nat} {out : Out}
    (ho : outs[m]? = some out) {j : Nat} {sg : Sig} (hj : out.exports[j]? = some sg) :
    (outs.flatMap (·.exports))[offAt Src.len srcs m + j]? = some sg := by
  rw [H.off_eq, getElem?_flatMap _ (·.exports.length) outs (fun _ _ => rfl) m out j ho
    (List.getElem?_eq_some_iff.1 hj).1, hj]

/-- Before module `m`, the numbers of the functions by name and the signatures of the outputs
by name agree, below the offset of module `m`. -/
theorem Outs.agree {srcs : List Src} {outs : List Out} (H : Outs srcs outs) :
    ∀ m, m ≤ srcs.length → Agree (fun G => (outs.flatMap (·.exports))[G]?) (layout (srcs.take m) 0 {}).2
      ((outs.take m).foldl (fun h out => insSigs out.exports h) {}) (offAt Src.len srcs m)
  | 0, _ => by
    intro n; left; simp [layout]
  | m + 1, hm => by
    obtain ⟨s, hs⟩ : ∃ s, srcs[m]? = some s := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨out, ho⟩ : ∃ out, outs[m]? = some out :=
      ⟨_, List.getElem?_eq_getElem (by rw [H.length]; omega)⟩
    have hA := H.agree m (by omega)
    rw [List.take_add_one, hs, List.take_add_one, ho]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [layout_append_snd]
    simp only [layout]
    have hoff : offAt Src.len srcs (m + 1) = offAt Src.len srcs m + out.exports.length := by
      rw [H.len hs ho]; simp [offAt, List.take_add_one, hs]
    rw [hoff, show 0 + (List.map Src.len (List.take m srcs)).sum = offAt Src.len srcs m by
      simp [offAt], ← H.names m s out hs ho]
    exact Agree.ins out.exports hA fun j sg hj => H.sig ho hj

end Millipede.Mod
