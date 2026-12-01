module

public import Millipede.Link.LinkSource

@[expose] public section

/-!
# The link theorem for the image the linker returns

`link_sound_source` takes the linked program `A` and two facts about it as hypotheses: every
module function whose symbol the link defines is a function of `A`, and `A` holds a function
named by the entry symbol. This module fixes `A` to the modules' functions whose symbol one of the
linked objects defines (`linkedProg`), which gives the first fact by construction, and derives the
second from what `Mod.linkImage` ran (`LinkRun`): the entry function is reached from itself, so the
link keeps its object, which defines the entry symbol.

Theorem map.
- `Part.fobj_symbols`: a compiled module's object of function `j` defines exactly that function's
  name.
- `linkRun_of_linkImage`: a successful `Mod.linkImage` on modules in order ran a `LinkRun`.
- `LinkRun.entry_defined`: the objects of a `LinkRun` define the entry function's name, from
  `Part.fobj_symbols` and `keepFcOk`.
- `imports_avail`: the link's import check and the modules' order place each import's export in a
  module before it, among the contracts that module offers; it gives `Resolves`.
- `sigsAgree_of_link`: the import check and distinct exported names make the signatures agree.
- `Part.entry_name`: the entry symbol names the entry module's entry function.
- `LinkRun.stack_eq`: the stack a `LinkRun` reserves is the linked program's stack bound, from
  `Run.fc_eq` and `stackOf_eq`.
- `LinkRun.regionAt`: a `LinkRun` places the data region's symbol (`defAddr_of_link`), which fixes
  the region's address.
- `link_sound_image`: the corollary of `link_sound_source` for the image `Mod.linkImage` returns.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- What a successful `Mod.linkImage` on the modules `ms`, taken in the given order, ran: the
entry function is function `main` of the modules, the link keeps every function `main` reaches,
it links the objects `objs` of the kept functions, the modules' buffers and the data region of the
size the modules' form `form` gives, with a stack of `sz` bytes, no two objects define one name, no
left-out function has the name of a linked object, and the linker returns the image `img`. -/
def LinkRun (T : Tgt) (ms : List Mod.Out) (objs : List Obj) (sz : Nat) (img : Image) : Prop :=
  ∃ main region form, (idxOf (fnsOf ms))[entrySym]? = some main ∧
    keepFcOk (fcOf (fnsOf ms)) (reachFc (fcOf (fnsOf ms)) main) main = true ∧
    formOf ms = some form ∧
    Asm.assembleObj T.asm [Sel.memSym] (regionPart (regionOf (memsOf ms) form)) = .ok region ∧
    objs = keptObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms ++ [region] ∧
    (objs.flatMap fun o => o.symbols.map (·.name)).Nodup ∧
    (∀ ob ∈ droppedObjs (keptName (fnsOf ms) (reachFc (fcOf (fnsOf ms)) main)) ms, ∀ sy ∈ ob.symbols,
      sy.name ∉ objs.flatMap fun o => o.symbols.map (·.name)) ∧
    sz = stackOf (T.target.frameModel.words T.k T.c) (fcOf (fnsOf ms)) main ∧
    Link.link (T.linkCfg entrySym sz) objs = .ok img

/-- A successful `Mod.linkImage` on modules that come in order ran a `LinkRun`. -/
theorem linkRun_of_linkImage {T : Tgt} {ms : List Mod.Out} {img : Image} (h : linkImage T ms = .ok img)
    (hord : inOrder ms (fun n => ((mapOfList (expList ms))[n]?).map (·.1)) = true) :
    ∃ objs sz, LinkRun T ms objs sz img := by
  obtain ⟨-, -, -, hio⟩ := linkImage_ok h
  obtain ⟨main, hm, hk, form, region, hf, hr, hn, hd, hl⟩ := hio hord
  exact ⟨_, _, main, region, form, hm, hk, hf, hr, rfl, hn, hd, rfl, hl⟩

/-- The object of a compiled module's function `j` defines exactly the name of that function of
the module's code. The emit assembles each selected function on its own and renames the object's
names as it renames the code. -/
theorem Part.fobj_symbols {P : Part} (C : P.Compiled) {j : Nat} {f : Asm.Fn Millipede.X64.arch}
    (hf : P.asm.funs[j]? = some f) :
    ∃ ob, P.out.fobjs[j]? = some ob ∧ ob.symbols.map (·.name) = [f.name] := by
  obtain ⟨sel, hsel, hfo, -, -, -⟩ := C.run.emit_inv
  have hsel' : sel = P.sel := by
    have := hsel.symm.trans C.sel; cases this; rfl
  subst hsel'
  simp only [Part.asm, renP, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hf
  obtain ⟨r, hr, rfl⟩ := hf
  have hl : P.out.fobjs.length = P.sel.length := length_mapM_ok hfo
  obtain ⟨ob, hob⟩ : ∃ ob, P.out.fobjs[j]? = some ob :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hr).1; omega)⟩
  obtain ⟨r', hr', hro⟩ := mapM_ok_get hfo j ob hob
  cases hr.symm.trans hr'
  obtain ⟨-, hsym⟩ := asmPart_ren x64_renLaws hro
  refine ⟨ob, hob, ?_⟩
  rw [hsym]; simp [Asm.Prog.defNames, renFn]

/-- The linked program of the modules `parts` under the objects `objs`, with a data region of
`mem` bytes (data the theorems read): the modules' functions whose name one of the objects
defines, every module's buffers, and the data region. -/
def linkedProg (parts : List Part) (objs : List Obj) (mem : Nat) : Asm.Prog Millipede.X64.arch :=
  { funs := (parts.flatMap (·.asm.funs)).filter
      (fun f => decide (f.name ∈ objs.flatMap fun o => o.symbols.map (·.name))),
    data := parts.flatMap (·.asm.data), main := 0, bss := [(Sel.memSym, mem)] }

/-- Every module of `modulesOf` has the code of one of the parts. -/
theorem asm_of_mem_modulesOf {D : UInt64} {M : Nat} :
    ∀ {avail : List Export} {ps : List Part} {Mo : Module}, Mo ∈ modulesOf D M avail ps →
      ∃ P ∈ ps, Mo.asm = P.asm
  | _, [], _, h => by simp [modulesOf] at h
  | avail, P :: ps, Mo, h => by
    simp only [modulesOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨P, List.mem_cons_self, rfl⟩
    · obtain ⟨P', hP', he⟩ := asm_of_mem_modulesOf h
      exact ⟨P', List.mem_cons_of_mem _ hP', he⟩

/-- The objects of a `LinkRun` of the compiled modules `ps` followed by `T`, whose entry function
`T` holds and names by the entry symbol, define the entry symbol, and `linkedProg` holds a function
of that name. The entry function reaches itself, so the link keeps its object, which defines the
function's name. -/
theorem LinkRun.entry_defined {T : Part} {ps : List Part} {Tg : Tgt} {objs : List Obj} {sz : Nat}
    {img : Image} (hrun : LinkRun Tg (outsOf (ps ++ [T])) objs sz img) (C : T.Compiled)
    (htop : T.s.top.isSome = true) (hname : T.name T.s.fns.length = entrySym) (mem : Nat) :
    ∃ f ∈ (linkedProg (ps ++ [T]) objs mem).funs, f.name = entrySym := by
  obtain ⟨main, region, -, hm, hk, -, -, rfl, -, -, -, -⟩ := hrun
  -- the entry function is function `T.s.fns.length` of `T`'s code
  have hl : T.s.fns.length < T.passes.p.length := by
    obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 htop
    rw [(PassFacts.of C.run.passes).lengths.2.2.1]; simp [Src.lin, htp]
  have hsl : T.sel.length = T.passes.p.length := (length_mapM_ok C.sel).trans List.length_zipIdx
  obtain ⟨r, hr⟩ : ∃ r, T.sel[T.s.fns.length]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hf : T.asm.funs[T.s.fns.length]? = some (renFn Millipede.X64.SI.ren (fwdOf T.s T.out) r.1) := by
    simp [Part.asm, renP, hr]
  have hfn : (renFn Millipede.X64.SI.ren (fwdOf T.s T.out) r.1).name = entrySym := by
    rw [← hname]; simp [renFn, Part.name, Part.sel_name C.sel hr]
  obtain ⟨ob, hob, hsym⟩ := Part.fobj_symbols C hf
  rw [hfn] at hsym
  -- the link keeps the entry function's object, because `keepFcOk` keeps `main`
  have hkm : reachFc (fcOf (fnsOf (outsOf (ps ++ [T])))) main main = true := by
    simp only [keepFcOk, Bool.and_eq_true] at hk; exact hk.1.1
  have hmem : ob ∈ keptObjs (keptName (fnsOf (outsOf (ps ++ [T])))
      (reachFc (fcOf (fnsOf (outsOf (ps ++ [T])))) main)) (outsOf (ps ++ [T])) ++ [region] := by
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨T.out, by simp [outsOf], ?_⟩)
    refine List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_of_getElem? hob, ?_⟩)
    have : entrySym ∈ ob.symbols.map (·.name) := by rw [hsym]; simp
    obtain ⟨sy, hsy, hsn⟩ := List.mem_map.1 this
    exact List.any_eq_true.2 ⟨sy, hsy, by rw [hsn]; unfold keptName; rw [hm]; exact hkm⟩
  refine ⟨_, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨T, by simp, List.mem_of_getElem? hf⟩, ?_⟩, hfn⟩
  rw [hfn, decide_eq_true_iff]
  exact List.mem_flatMap.2 ⟨ob, hmem, by rw [hsym]; simp⟩

/-- The objects of a `LinkRun` of compiled modules are the assembly of `linkedProg`, the modules'
functions whose name one of the objects defines. A function whose name an object defines is kept,
because the link refuses a left-out function whose name a linked object defines and the object
of a function defines exactly its name, so `Run.objectsKept` applies with no renaming. -/
theorem LinkRun.objects {parts : List Part} {o : Compile.Options} {objs : List Obj} {sz : Nat}
    {img : Image} (hrun : LinkRun (x64Tgt o) (outsOf parts) objs sz img)
    (C : ∀ P ∈ parts, P.Compiled) (ho : ∀ P ∈ parts, P.o = o)
    (R : Run (x64Tgt o) o (srcsOf parts) (outsOf parts) (pssOf parts)) :
    Asm.ObjectsOf Millipede.X64.asm
      (linkedProg parts objs (linkProg (srcsOf parts) (pssOf parts)).mem) objs := by
  obtain ⟨main, region, form, -, -, hform, hr, rfl, hn, hdrop, -, -⟩ := hrun
  rw [← R.combined_mem hform] at hr
  have hid : ∀ g : Asm.Fn Millipede.X64.arch, renFn Millipede.X64.SI.ren id g = g := by
    have h' : Millipede.X64.SI.ren id = id := funext x64_ren_id
    intro g; simp [renFn, h']
  -- a module of `parts` is selected as `ModSel` states
  have hsel : ∀ m P, parts[m]? = some P → ModSel (x64Tgt o) (srcsOf parts) (outsOf parts)
      (pssOf parts) m P.s P.out P.passes P.sel := fun m P hP =>
    ⟨by simp [hP], by simp [outsOf, hP], by simp [pssOf, hP],
      ho P (List.mem_of_getElem? hP) ▸ (C P (List.mem_of_getElem? hP)).sel⟩
  have := R.objectsKept x64_renLaws (A := linkedProg parts (keptObjs (keptName (fnsOf (outsOf parts))
      (reachFc (fcOf (fnsOf (outsOf parts))) main)) (outsOf parts) ++ [region]) (linkProg (srcsOf parts) (pssOf parts)).mem)
    (symRen := id) ?_ ?_ rfl rfl hr hn
  · have e := renP_id (A := Millipede.X64.arch) (ren := Millipede.X64.SI.ren) x64_ren_id
      (linkedProg parts (keptObjs (keptName (fnsOf (outsOf parts))
        (reachFc (fcOf (fnsOf (outsOf parts))) main)) (outsOf parts) ++ [region])
        (linkProg (srcsOf parts) (pssOf parts)).mem)
    exact e ▸ this
  · -- a function of `linkedProg` is a selected function, kept because the link refuses its
    -- name otherwise
    intro f hfA
    obtain ⟨hfl, hname⟩ := List.mem_filter.1 hfA
    obtain ⟨P, hP, hfP⟩ := List.mem_flatMap.1 hfl
    obtain ⟨m, hPm⟩ := List.mem_iff_getElem?.1 hP
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hfP
    have hfP' := hfP
    simp only [Part.asm, renP, List.map_map] at hfP'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hfP'
    refine ⟨m, P.s, P.out, P.passes, P.sel, hsel m P hPm, r, hr, hid _, ?_⟩
    refine Classical.byContradiction fun hk => ?_
    obtain ⟨ob, hob, hsym⟩ := Part.fobj_symbols (C P hP) hj
    have hd : ob ∈ droppedObjs (keptName (fnsOf (outsOf parts))
        (reachFc (fcOf (fnsOf (outsOf parts))) main)) (outsOf parts) := by
      refine List.mem_flatMap.2 ⟨P.out, by simp [outsOf]; exact ⟨P, hP, rfl⟩, List.mem_filter.2
        ⟨List.mem_of_getElem? hob, ?_⟩⟩
      have : (ob.symbols.map (·.name)).any (keptName (fnsOf (outsOf parts))
          (reachFc (fcOf (fnsOf (outsOf parts))) main)) = false := by
        rw [hsym]; simpa using hk
      simpa [List.any_map, Function.comp_def] using this
    obtain ⟨sy, hsy, hsn⟩ := List.mem_map.1 (hsym ▸ List.mem_singleton_self _)
    exact hdrop ob hd sy hsy (by rw [hsn]; simpa using hname)
  · -- a buffer of `linkedProg` is a buffer of a selected function
    intro d hdA
    obtain ⟨P, hP, hdP⟩ := List.mem_flatMap.1 hdA
    obtain ⟨m, hPm⟩ := List.mem_iff_getElem?.1 hP
    simp only [Part.asm, renP, List.mem_map, List.mem_flatMap] at hdP
    obtain ⟨e, ⟨r, hr, he⟩, rfl⟩ := hdP
    exact ⟨m, P.s, P.out, P.passes, P.sel, hsel m P hPm, r, hr, e, he, rfl⟩

/-- What the link's import check gives: each import of a module among `parts` names an export of
the same signature, which returns at most two words and has an instruction bound (proof-only). -/
def ImportsChecked (parts : List Part) : Prop :=
  ∀ m ∈ outsOf parts, ∀ s ∈ m.imports, ∃ i, (mapOfList (expList (outsOf parts)))[s.name]? = some (i, s) ∧
    s.rets ≤ 2 ∧ s.pot.isSome = true

/-- A name the map of a list of pairs maps to a value is paired with that value in the list. -/
theorem mem_of_mapOfList {β : Type} {l : List (String × β)} {k : String} {v : β}
    (h : (mapOfList l)[k]? = some v) : (k, v) ∈ l := by
  -- the fold either inserted the pair or kept it from the map it started with
  have key : ∀ (l : List (String × β)) (m : Std.HashMap String β),
      (l.foldl (fun m (p : String × β) => m.insert p.1 p.2) m)[k]? = some v → (k, v) ∈ l ∨ m[k]? = some v := by
    intro l
    induction l with
    | nil => intro m h; exact .inr h
    | cons p l ih =>
      intro m h
      rcases ih _ h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i he; simp only [beq_iff_eq] at he; cases h; subst he; exact .inl List.mem_cons_self
        · exact .inr h
  rcases key l {} h with h | h
  · exact h
  · simp at h

/-- The modules' signatures agree when the link's import check passed and the exported names are
distinct: an export with an import's name is the one the check found, which equals the import. -/
theorem sigsAgree_of_link {parts : List Part} (himp : ImportsChecked parts)
    (hnd : ((expList (outsOf parts)).map (·.1)).Nodup) : SigsAgree parts := by
  intro P hP P' hP' sg hsg sg' hsg' hn
  obtain ⟨i, hi, -⟩ := himp P.out (List.mem_map_of_mem hP) sg hsg
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hP'
  have hk' : (outsOf parts)[k]? = some P'.out := by simp [outsOf, hk]
  have h := mapOfList_get hnd (mem_expList hk' hsg')
  rw [hn, hi] at h
  cases h; rfl

/-- Resolving modules after `ps` keeps every contract available after `ps`. -/
theorem availOf_append {D : UInt64} {M : Nat} : ∀ (avail : List Export) (ps qs : List Part),
    ∀ e ∈ availOf D M avail ps, e ∈ availOf D M avail (ps ++ qs)
  | avail, ps, [], e, he => by simpa using he
  | avail, ps, q :: qs, e, he => by
    rw [show ps ++ q :: qs = (ps ++ [q]) ++ qs by simp]
    exact availOf_append avail (ps ++ [q]) qs e (by rw [availOf_append_one]; exact List.mem_append_left _ he)

/-- Each import of module `m` of a link of compiled modules `ps` followed by `T` names a contract
available after the modules before `m`, when the link's import check passed and the modules come
in order. The check finds the export of the import's name in a module before `m`, which is not the
entry module, so the export returns at most two words, has an instruction bound and is not the
entry function, and is therefore one of that module's contracts. -/
theorem imports_avail {ps : List Part} {T : Part} (C : ∀ P ∈ T :: ps, P.Compiled)
    (ht : ∀ P ∈ ps, P.s.top = none) (himp : ImportsChecked (ps ++ [T]))
    (hord : inOrder (outsOf (ps ++ [T]))
      (fun n => ((mapOfList (expList (outsOf (ps ++ [T]))))[n]?).map (·.1)) = true)
    (D : UInt64) (M : Nat) :
    ∀ (m : Nat) (P : Part), (ps ++ [T])[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf D M [] ((ps ++ [T]).take m), e.name = sg.name := by
  intro m P hP sg hsg
  -- the check's lookup, and the order, place the export in module `i < m`
  obtain ⟨i, hi, hrets, hpot⟩ := himp P.out (List.mem_map_of_mem (List.mem_of_getElem? hP)) sg hsg
  have him : i < m := by
    have ho : (outsOf (ps ++ [T]))[m]? = some P.out := by
      simp only [outsOf, List.getElem?_map, hP, Option.map_some]
    have := List.all_eq_true.1 hord (P.out, m) (List.mem_zipIdx_iff_getElem?.2 ho)
    have := List.all_eq_true.1 this sg hsg
    simp only [hi, Option.map_some, Option.any_some, decide_eq_true_eq] at this
    exact this
  have hmem := mem_of_mapOfList hi
  simp only [expList, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨⟨out, i'⟩, hzi, sg', hsg', he⟩ := hmem
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, h1, h2⟩ := he
  rw [h1] at hzi; rw [h2] at hsg'
  have hoi := List.mem_zipIdx_iff_getElem?.1 hzi
  simp only [outsOf, List.getElem?_map, Option.map_eq_some_iff] at hoi
  obtain ⟨P', hP', rfl⟩ := hoi
  have hm : m < ps.length + 1 := by have := (List.getElem?_eq_some_iff.1 hP).1; simpa using this
  have hP'ps : ps[i]? = some P' := by rwa [List.getElem?_append_left (by omega)] at hP'
  have hP'm : P' ∈ ps := List.mem_of_getElem? hP'ps
  have C' := C P' (List.mem_cons_of_mem _ hP'm)
  -- the export is the contract of P's own function `j`, which `exported` keeps
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hsg'
  have hj' := hj
  rw [C'.run.exports] at hj'
  obtain ⟨-, -, fp, -, -, hfp, -, -, hr, -⟩ := expsOf_get hj'
  have hpot' : (P'.passes.pot.get (P'.base + j) 0).isSome = true := by
    simp only [expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map,
      Option.map_eq_some_iff] at hj'
    obtain ⟨_, -, rfl⟩ := hj'
    simpa using hpot
  have hex : P'.exported j fp = true := by
    simp [Part.exported, ht P' hP'm, hpot', ← hr, hrets]
  let imps := P'.out.imports.map (resolve (availOf D M [] ((ps ++ [T]).take i)))
  refine ⟨P'.exp D M imps j fp, ?_, by simp [Part.exp, Part.name_eq hj]⟩
  have hin : P'.exp D M imps j fp ∈ availOf D M [] ((ps ++ [T]).take (i + 1)) := by
    rw [List.take_add_one, hP', Option.toList_some, availOf_append_one]
    refine List.mem_append_right _ ?_
    simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter]
    exact ⟨(fp, j), ⟨List.mem_zipIdx_iff_getElem?.2 (by simpa using hfp), hex⟩, rfl⟩
  have htk : (ps ++ [T]).take m = (ps ++ [T]).take (i + 1) ++ ((ps ++ [T]).take m).drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop (i + 1) ((ps ++ [T]).take m)]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [htk]
  exact availOf_append _ _ _ _ hin

/-- The entry symbol names the entry function of a compiled module that holds it. -/
theorem Part.entry_name {T : Part} (C : T.Compiled) (htop : T.s.top.isSome = true) :
    T.name T.s.fns.length = entrySym := by
  obtain ⟨⟨mn, fr, M⟩, h⟩ := Option.isSome_iff_exists.1 htop
  have hn : (T.out.exports.map (·.name))[T.s.fns.length]? = some entrySym := by
    rw [Part.outs_names C]; simp [Src.lin, h]
  rw [List.getElem?_map] at hn
  obtain ⟨sg, hsg, he⟩ := Option.map_eq_some_iff.1 hn
  rw [Part.name_eq hsg, he]

/-- The stack a `LinkRun` reserves is the stack bound of the program the modules make together,
when the module that holds the entry comes last. The link's callee lists are those of the
program's functions (`Run.fc_eq`), the entry symbol names the program's entry, and `stackOf` on a
program without C calls is its stack bound (`stackOf_eq`). -/
theorem LinkRun.stack_eq {o : Compile.Options} {srcs : List Src} {outs : List Mod.Out}
    {pss : List Passes} {objs : List Obj} {sz : Nat} {img : Image}
    (hrun : LinkRun (x64Tgt o) outs objs sz img) (R : Run (x64Tgt o) o srcs outs pss)
    (hcl : ∀ m ∈ outs, m.exports.length = m.calls.length) (hnd : ((expList outs).map (·.1)).Nodup)
    {s : Src} (hlast : srcs.getLast? = some s) (ht : s.top.isSome = true) :
    sz = (linkProg srcs pss).stackBytes
      ((x64Tgt o).target.frameModel.words (x64Tgt o).k (x64Tgt o).c) := by
  obtain ⟨main, -, -, hmn, -, -, -, -, -, -, rfl, -⟩ := hrun
  rw [expList_names] at hnd
  -- the entry symbol is the program's entry function
  have he := R.entry_name hlast ht
  have hmain : main = (combined srcs).1.main := by
    rw [idxOf_get (by rw [fnsOf_names hcl]; exact hnd) (by rw [fnsOf_names hcl]; exact he)] at hmn
    exact (Option.some.inj hmn).symm
  subst hmain
  rw [R.fc_eq hcl hnd, stackOf_eq _ { (combined srcs).1 with funs := funsP srcs pss } R.noCCalls]
  rfl

/-- A successful link places every symbol of its objects, when no name is defined twice. -/
theorem defAddr_of_link {cfg : Link.Config} {objs : List Obj} {img : Image}
    (h : Link.link cfg objs = .ok img) (hn : (objs.flatMap fun o => o.symbols.map (·.name)).Nodup)
    {k : Nat} {ob : Obj} {sym : Symbol} (ho : objs[k]? = some ob) (hs : sym ∈ ob.symbols) :
    ∃ a, Link.defAddr (Link.layout cfg objs) objs sym.name = some a := by
  rw [Link.defAddr_sym hn ho hs]
  have hsec := (Link.link_ok h).symSec ob (List.mem_of_getElem? ho) sym hs
  obtain ⟨A, hA, -⟩ := Link.secAddr_spec (cfg := cfg) ho (List.getElem?_eq_getElem hsec)
  simp [Link.symAddr, hA]

/-- A `LinkRun` places the data region's symbol: the region object defines it, and the link
succeeded. -/
theorem LinkRun.regionAt {T : Tgt} {ms : List Mod.Out} {objs : List Obj} {sz : Nat} {img : Image}
    (hrun : LinkRun T ms objs sz img) :
    ∃ D, Link.defAddr (Link.layout (T.linkCfg entrySym sz) objs) objs Sel.memSym = some D := by
  obtain ⟨_, region, _, _, _, _, hreg, rfl, hn, _, _, hl⟩ := hrun
  have hnames := Mod.assembleObj_symNames hreg
  have : Sel.memSym ∈ region.symbols.map (·.name) := by
    rw [hnames]; simp [regionPart, Asm.Prog.defNames]
  obtain ⟨sym, hs, hsn⟩ := List.mem_map.1 this
  rw [← hsn]
  exact defAddr_of_link hl hn (k := (keptObjs _ ms).length) (ob := region)
    (by rw [List.getElem?_append_right (Nat.le_refl _)]; simp) hs

/-- Every compiled module that `Mod.linkImage` links under the options `o` was compiled under `o`:
the link compares each module's recorded target and options with its own, and a compiled module
records the options of its compile. -/
theorem opts_of_linkImage {parts : List Part} {o : Compile.Options} {img : Image}
    (hli : linkImage (x64Tgt o) (outsOf parts) = .ok img) (C : ∀ P ∈ parts, P.Compiled) :
    ∀ P ∈ parts, P.o = o := by
  intro P hP
  have h := linkImage_opts hli P.out (List.mem_map_of_mem hP)
  rw [(C P hP).run.opts] at h
  simpa [x64Tgt] using h

/-- The link theorem from source to the image that `Mod.linkImage` returns. Let `p` be a safe
source program, split by `Mod.driverSplit` into the modules `ps` followed by the module `T` that
holds the entry function, each compiled on its own, and let `Mod.linkImage` link their outputs, in
the order given, into the image `img` that the ELF writer writes as the bytes `bs`. Then the
file has the conclusion of `compile_sound` for `p`.

The proof is `link_sound_source` with `linkedProg` as the linked program: a module function whose
symbol the link defines is in `linkedProg` by its definition, `LinkRun.entry_defined` gives
the entry function, and the link's checks give the facts on imports and signatures
(`imports_avail`, `sigsAgree_of_link`) and the modules' options (`opts_of_linkImage`). -/
theorem link_sound_image {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {ps : List Part} {T : Part} {img : Image}
    {bs : List UInt8}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf (ps ++ [T])))
    (hs : p.Safe)
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (hli : linkImage (x64Tgt o) (outsOf (ps ++ [T])) = .ok img)
    (hord : inOrder (outsOf (ps ++ [T]))
      (fun n => ((mapOfList (expList (outsOf (ps ++ [T]))))[n]?).map (·.1)) = true)
    (hw : x64Linux.fmt.write img = .ok bs) :
    SoundFor x64Linux p bs := by
  -- the link's options check gives every module's options
  have ho : ∀ P ∈ T :: ps, P.o = o := fun P hP =>
    opts_of_linkImage hli (fun P hP => C P (mem_snoc.1 hP)) P (mem_snoc.2 hP)
  obtain ⟨objs, sz, hrun⟩ := linkRun_of_linkImage hli hord
  -- the data region's address `D` is where the link placed it
  obtain ⟨D, hD⟩ := hrun.regionAt
  -- the link's checks give the import and export facts
  obtain ⟨hcl, hnd, himp, -⟩ := linkImage_ok hli
  have hnd' : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup := by
    rw [← expList_names]; exact hnd
  have hag : SigsAgree (T :: ps) := fun P hP P' hP' =>
    sigsAgree_of_link himp hnd P (mem_snoc.2 hP) P' (mem_snoc.2 hP')
  have hav := imports_avail C ht himp hord D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem
  have hres : Resolves D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps :=
    resolves_of_get [] ps fun m P hP => by
      have hm := (List.getElem?_eq_some_iff.1 hP).1
      have := hav m P (by rw [List.getElem?_append_left hm]; exact hP)
      rwa [List.take_append_of_le_length (Nat.le_of_lt hm)] at this
  have htres : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf D
      (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps, e.name = sg.name := by
    intro sg hsg; simpa using hav ps.length T (by simp) sg hsg
  have hen := Part.entry_name (C T (by simp)) htop
  have hlink : Link.link (Link.Config.x64Linux entrySym sz) objs = .ok img := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hl⟩ := hrun; exact hl
  have R := (SnocLink.of (D := D) (M := (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem) C
    ho hres htres hag hnd').run
  -- the stack the link reserves is the linked program's bound
  have hst : (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).stackBytes T.frameModel ≤ sz := by
    rw [hrun.stack_eq R hcl hnd (s := T.s) (by simp [srcsOf]) htop]
    rw [Part.frameModel, ho T (by simp)]; exact Nat.le_refl _
  refine link_sound_source hsplit hs C ht htop
    { options := ho, resolves := hres, topResolves := htres,
      sigsAgree := hag, exportsNodup := hnd', funs := ?_, data := ?_,
      region := by simp [linkedProg], entryName := hen,
      entryFn := hrun.entry_defined (C T (by simp)) htop hen _, stack := hst,
      objects := hrun.objects (fun P hP => C P (mem_snoc.1 hP))
        (fun P hP => ho P (mem_snoc.1 hP)) R, link := hlink, write := hw, regionAt := hD }
  · -- a function whose symbol the link defines is in `linkedProg` by its definition
    intro Mo hMo f hf a ha
    have hP : ∃ P ∈ ps ++ [T], f ∈ P.asm.funs := by
      rcases List.mem_append.1 hMo with h | h
      · obtain ⟨P, hP, he⟩ := asm_of_mem_modulesOf h
        exact ⟨P, by simp [hP], he ▸ hf⟩
      · simp only [List.mem_singleton] at h; subst h
        exact ⟨T, by simp, by simpa [topModule, entryModule] using hf⟩
    obtain ⟨P, hP, hfP⟩ := hP
    simp only [Link.defAddr] at ha
    split at ha
    · rename_i j sy hfs
      obtain ⟨-, ob, hob, hsy, hsn⟩ := Link.findSym_mem hfs
      simp only [beq_iff_eq] at hsn
      refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨P, hP, hfP⟩, decide_eq_true ?_⟩
      exact List.mem_flatMap.2 ⟨ob, List.mem_of_getElem? hob, List.mem_map.2 ⟨sy, hsy, hsn⟩⟩
    · cases ha
  · -- every module's buffers are in `linkedProg`
    intro Mo hMo d hd
    rcases List.mem_append.1 hMo with h | h
    · obtain ⟨P, hP, he⟩ := asm_of_mem_modulesOf h
      exact List.mem_flatMap.2 ⟨P, by simp [hP], he ▸ hd⟩
    · simp only [List.mem_singleton] at h; subst h
      exact List.mem_flatMap.2 ⟨T, by simp, by simpa [topModule, entryModule] using hd⟩

end Millipede.Comp.X64
