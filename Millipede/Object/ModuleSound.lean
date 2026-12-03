module

public import Millipede.Top.Sound
public import Millipede.Object.ModuleLink
public import Millipede.Object.PruneSel

@[expose] public section

/-!
# Soundness of the compiler that compiles module by module

`compileModular` lowers a program, splits it into modules, checks that the program the modules
make together renumbers the linearized program, compiles each module and links the objects.
`compileModular_spec` says what a successful run did. The modules' passes give a refinement of the
program the modules make together by the allocated program they make together, which the
backend's selector selects and whose budget check passes with the modules' potentials. The linked
objects are the objects of that selected program, renamed into the names of the linked program,
and the link reserves the program's stack bound and enters at its entry function, so the loader's
start of the image is the starting condition that the backend's theorems assume. The lowering's
soundness and the refinement `Lin.Renum.lockBack`, by which the program the modules make together
with its private copies follows the linearized program, then give every clause of
`compile_sound` for the linked bytes, which is `compileModular_sound`.
-/

namespace Millipede

open Millipede.Mod

/-! ## The checks of the driver -/

/-- When the check of the modules' numbering passes, the linearized program renumbers into the
program the modules make together read backwards, under a numbering whose covered functions exist,
and that program is well formed. -/
theorem Mod.foldCheck_spec {l : Compile.Lowered} {Q : Lin.Prog} {origOf : String → String}
    (h : Mod.foldCheck l Q origOf = true) :
    ∃ renumbering cov, Lin.Renum Q (Lin.linearizeTab l.tab l.mainData) renumbering cov ∧
      (∀ j, cov j = true → j < Q.funs.length) ∧ Q.Wf := by
  simp only [Mod.foldCheck, Bool.and_eq_true] at h
  exact ⟨_, _, Lin.Renum.of_check h.1,
    fun j hj => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1,
    RegAlloc.wfCheck_sound h.2⟩

/-! ## The entry function of the modules -/

/-- A successful split ends with the program's module, which holds the entry function with the
lowered program's frame and data block. -/
theorem Mod.split_last {modOf : String → String} {top prog : String} {info : Info}
    {l : Compile.Lowered} {T : FnTable} {srcs : List Src}
    (h : Mod.split modOf top prog info l T = .ok srcs) :
    ∃ s main, srcs.getLast? = some s ∧ s.top = some ⟨main, l.tab.frame, l.mainData⟩ := by
  replace h := Mod.split_units h
  simp only [Mod.splitUnits, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals first | (rename_i hl; simp only [beq_iff_eq] at hl; simp [List.getLast?_map, hl]) | simp_all [throw, throwThe, MonadExceptOf.throw]

/-- The last function that modules `srcs` renumber is the entry function of the last module,
renamed, when that module holds it. -/
theorem Mod.renumber_last {s : Src} {t : Top} (ht : s.top = some t) :
    ∀ (srcs : List Src) (L : List (Nat × (Nat → Nat))), L.length = srcs.length →
      srcs.getLast? = some s → ∃ fn,
        (((srcs.zip (srcs.map (·.lin))).zip L).flatMap fun ((s, own), (_, at_)) =>
          (own.zip (s.lin.map (·.name))).map fun (f, n) => f.renN at_ n).getLast? = some fn ∧
        fn.name = entrySym ∧ fn.frame = t.frame ∧ fn.data = t.data ∧ fn.ret = []
  | [], _, _, h => by cases h
  | [a], [x], _, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h
    refine ⟨(⟨entrySym, t.frame, Lin.linT t.main 0 ++ [.jmp t.main.len], [], t.data⟩ : Lin.Fn).renN
      x.2 entrySym, ?_, rfl, rfl, rfl, rfl⟩
    simp [Src.lin, ht, List.zip_append, List.getLast?_append]
  | a :: b :: rest, _ :: L, hL, h => by
    obtain ⟨fn, h1, h2⟩ := Mod.renumber_last ht (b :: rest) L (by simpa using hL) (by simpa using h)
    refine ⟨fn, ?_, h2⟩
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons] at h1 ⊢
    rw [List.getLast?_append, h1]; rfl
  | [_], [], hL, _ | [_], _ :: _ :: _, hL, _ | _ :: _ :: _, [], hL, _ => by simp at hL

/-- The last function of the program that modules `srcs` make together, which is its entry, is
the entry function of the last module, when that module holds it. -/
theorem Mod.combined_entry {srcs : List Src} {s : Src} {t : Top}
    (hl : srcs.getLast? = some s) (ht : s.top = some t) :
    ∃ fn, (Mod.combined srcs).1.funs[(Mod.combined srcs).1.main]? = some fn ∧
      fn.name = entrySym ∧ fn.frame = t.frame ∧ fn.data = t.data ∧ fn.ret = [] := by
  obtain ⟨fn, h1, h2⟩ := Mod.renumber_last ht srcs _ (Mod.layout_length srcs 0 {}) hl
  refine ⟨fn, ?_, h2⟩
  simp only [Mod.combined, Mod.renumber]
  rw [← List.getLast?_eq_getElem?]
  exact h1

/-- The check's numbering sends a function of `Q` named as the entry function to the entry of
`P`, and covers it. -/
theorem Mod.foldOf_entry {P Q : Lin.Prog} {n : Nat} {origOf : String → String} {j : Nat}
    {fn : Lin.Fn} (hj : Q.funs[j]? = some fn) (hn : fn.name = entrySym) :
    (Mod.foldOf P Q n origOf).covered j = true ∧ (Mod.foldOf P Q n origOf).num j = P.main := by
  simp [Mod.foldOf, hj, hn]

/-- Private copies keep the lowered program's entry frame and data block. -/
theorem Mod.privatize_entry (modOf : String → String) (top : String) (noInline : List String)
    (l : Compile.Lowered) :
    (Mod.privatize modOf top noInline l).lowered.tab.frame = l.tab.frame ∧
      (Mod.privatize modOf top noInline l).lowered.mainData = l.mainData := ⟨rfl, rfl⟩

/-- The entry function of the program that the driver's modules make together passes the parts
of `Mod.foldCheck` that read only the entry: it exists, the check numbers it as the linearized
program's entry and covers it, and it has the frame, the results and the data block of the
linearized entry, which is `l.mainData` bytes. The rest of the check, which compares the code of
every function, is the open `Mod.foldCheck_complete.Statement`. The split ends with the program's module, whose entry function the
combined program puts last and the copies and added functions leave alone. -/
theorem Mod.foldCheck_entry {modOf : String → String} {top : String} {noInline : List String}
    {extras : FnTable} {info : Info} {T : FnTable} {l : Compile.Lowered} {srcs : List Src}
    (h : Mod.split ((Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).modOf modOf)
      top "program" info (Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).lowered T
      = .ok srcs) :
    let Q := (Mod.combined srcs).1
    let P := Lin.linearizeTab l.tab l.mainData
    let fold := Mod.foldOf P Q l.tab.funs.length
      (Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).origOf
    Q.main < Q.funs.length ∧ fold.covered Q.main = true ∧ fold.num Q.main = P.main ∧
      ∃ fn fn', Q.funs[Q.main]? = some fn ∧ P.funs[P.main]? = some fn' ∧
        fn.frame = fn'.frame ∧ fn.data = fn'.data ∧ fn.ret = fn'.ret ∧ fn.data = l.mainData := by
  obtain ⟨s, main, hl, ht⟩ := Mod.split_last h
  obtain ⟨fn, hq, hn, hf, hd, hr⟩ := Mod.combined_entry hl ht
  obtain ⟨hc, hnum⟩ := Mod.foldOf_entry (P := Lin.linearizeTab l.tab l.mainData)
    (n := l.tab.funs.length)
    (origOf := (Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).origOf) hq hn
  refine ⟨(List.getElem?_eq_some_iff.1 hq).1, hc, hnum, fn,
    ⟨"main", l.tab.frame, Lin.linT l.tab.main 0 ++ [.jmp l.tab.main.len], [], l.mainData⟩, hq,
    by simp [Lin.linearizeTab], hf.trans rfl, hd.trans rfl, hr, hd.trans rfl⟩

/-- Statement: the check of the modules' numbering accepts every split of a lowered program `l`
that the driver makes, when the driver accepts the added functions `extras`, they leave the
program's functions at their numbers, and no function of the program has the entry function's
name. The split's own checks refuse modules that call one another in a cycle, so a program whose
whole-program compile succeeds may still have no modular compile. -/
def Mod.foldCheck_complete.Statement : Prop :=
  ∀ (q : Program) (l : Compile.Lowered) (noInline : List String) (modOf : String → String)
    (top : String) (extras T : FnTable) (srcs : List Src),
    Compile.lowerAt q = .ok l → Mod.checkExtras extras = .ok () →
    Mod.keepsTab l (Mod.withExtras [] extras l).tab = true →
    (∀ f ∈ l.tab.funs, f.name ≠ entrySym) →
    Mod.split ((Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).modOf modOf) top
      "program" ⟨"", "", [], []⟩ (Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).lowered
      T = .ok srcs →
    Mod.foldCheck l (Mod.combined srcs).1
      (Mod.privatize modOf top noInline (Mod.withExtras [] extras l)).origOf = true

/-- What a successful `compileModular` did: the linearized program of the optimised program
renumbers into the program the modules make together read backwards, under a numbering that sends
each private copy to the function it copies and covers only functions that exist. -/
theorem compileModular_spec {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {b : ByteArray}
    (h : compileModular o modOf top extras p t = .ok b) :
    ∃ T srcs Q renumbering cov outs bs fp q, Tgt.of? t o = some T ∧ q.Sim t.costModel t.frameModel p ∧
      Compile.checks q = true ∧ Flat.lower q = .ok fp ∧
      Lin.Renum Q (Lin.linearize fp q.mainData) renumbering cov ∧ (∀ j, cov j = true → j < Q.funs.length) ∧
      Q.Wf ∧ srcs.getLast?.any (·.top.isSome) = true ∧ Mod.compileAll T o srcs = .ok outs ∧
      Mod.link T outs = .ok bs ∧ Q = (Mod.combined srcs).1 ∧ b = ⟨bs.toArray⟩ := by
  unfold compileModular at h
  cases hT : Tgt.of? t o with
  | none => rw [hT] at h; cases h
  | some T =>
    rw [hT] at h
    simp only at h
    have hsim := Mod.optimized_sim o t p (extras.map (·.name))
    obtain ⟨srcs, hd, h⟩ := Link.bind_ok h
    obtain ⟨-, -, h⟩ := Link.bind_ok h
    obtain ⟨outs, ho, h⟩ := Link.bind_ok h
    obtain ⟨-, -, h⟩ := Link.bind_ok h
    obtain ⟨bs, hb, h⟩ := Link.bind_ok h
    cases h
    unfold Mod.driverSplit at hd
    generalize Mod.optimized o t p (extras.map (·.name)) = q at hd hsim
    obtain ⟨l, hl, hd⟩ := Link.bind_ok hd
    unfold Compile.lowerAt at hl
    cases hm : Compile.checks q with
    | false => simp [hm] at hl; cases hl
    | true =>
      simp only [hm, Bool.true_eq_false, ↓reduceIte] at hl
      obtain ⟨fp, hfp, hl⟩ := Link.bind_ok hl
      cases hl
      obtain ⟨-, -, hd⟩ := Link.bind_ok hd
      obtain ⟨srcs', hs, hd⟩ := Link.bind_ok hd
      by_cases hck : Mod.foldCheck ⟨Flat.hoist fp, q.mainData⟩ (Mod.combined srcs').1
          (Mod.privatize modOf top o.opt.noInline
            (Mod.withExtras [] extras ⟨Flat.hoist fp, q.mainData⟩)).origOf = true
      · by_cases hlast : srcs'.getLast?.any (·.top.isSome) = true
        · simp only [hck, hlast, ↓reduceIte] at hd
          replace hd : srcs' = srcs := by
            revert hd; (repeat' split) <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
          subst hd
          obtain ⟨renumbering, cov, hR, hin, hQ⟩ := Mod.foldCheck_spec hck
          exact ⟨T, srcs', _, renumbering, cov, outs, bs, fp, _, rfl, hsim, hm, hfp, hR, hin, hQ, hlast, ho,
            hb, rfl, rfl⟩
        · simp [hck, hlast, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hd
      · simp [hck, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hd

/-! ## The image of a run of the backend's passes -/

/-- The conclusion of `compile_sound` for program `p`, target `t` and bytes `bs`. -/
def SoundFor (t : Target) (p : Program) (bs : List UInt8) : Prop :=
  ∃ s₀, t.fmt.load bs = some s₀ ∧ ∀ oracle : Oracle,
    let m := Machine.run t s₀ oracle
    m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (p.stackOwn t.frameModel) ∧
      m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle t.costModel)

/-- The conclusion of `compile_sound` for a program carries over to every program of which it is
an optimisation. -/
theorem SoundFor.of_sim {t : Target} {p q : Program} {bs : List UInt8} (hq : q.Sim t.costModel t.frameModel p)
    (h : SoundFor t q bs) : SoundFor t p bs := by
  obtain ⟨s₀, hl, h⟩ := h
  refine ⟨s₀, hl, fun oracle => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h oracle
  refine ⟨h1, Opt.Sim.events hq oracle ▸ h2, h3.mono (Opt.Sim.stackOwn_le _ _ _ _ hq), ?_⟩
  rw [← Opt.Sim.events hq oracle]
  exact h4.mono fun k => Opt.Sim.stepCost_le hq k oracle

/-- On x64, any refinement of the linearized program by an allocated program whose selection and
budget check are given, linked into an image whose start is the starting condition of the
selected program, has the conclusion of `compile_sound` for the file of the image. -/
theorem x64_sound_of_parts {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog X64.arch} {N : Sel.Cert} {img : Image}
    {bs : List UInt8} (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c)
    (hA : X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (X64.counts k c mb (RegAlloc.Live.of P')) X64.costModel P' N = true)
    (hI : ∃ symTab lo N0, X64.Init k c P' A symTab lo N0 (img.init X64.linux))
    (hw : x64Linux.fmt.write img = .ok bs) : SoundFor x64Linux p bs := by
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl hm.2 hL hs
  have hst := Lin.lower_linearize_stackOwn x64Linux.frameModel hl
  refine ⟨_, (Elf.x64Linux_laws X64.linux).load_write img _ hw, fun oracle => ?_⟩
  obtain ⟨symTab, lo, N0, hI⟩ := hI
  obtain ⟨h1, h2, h3, h4⟩ := X64.run_of_init hk hl hH L hA hb hI oracle
  exact ⟨h1, h2, h3.mono (Nat.le_trans (L.stackBytes _) hst),
    h4.mono fun k => p.stepSteps_le_stepCost oracle _ k⟩

/-! ## The statement -/

/-! ## The link of the modules -/

namespace Mod

variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- The check of the link's marks on the frames and callees of a program's functions is the check
of the marks on the program. -/
theorem keepOk_of_fc {P : Lin.Prog} {keep : Nat → Bool}
    (h : keepFcOk (P.funs.map fun f => (f.frame, callees f)) keep P.main = true) :
    Lin.keepOk P keep = true := by
  simp only [keepFcOk, Lin.keepOk, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
    List.all_eq_true] at h ⊢
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨fn, i⟩ := x
  have hf := List.mem_zipIdx_iff_getElem?.1 hx
  have := h.2 ((fn.frame, callees fn), i)
    (List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_map, hf]))
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  rcases this with hk | hc
  · exact Or.inl hk
  · refine Or.inr ?_
    simp only [Lin.callsKeptOk, List.all_eq_true]
    intro ins hins
    cases ins with
    | call g a d =>
      have := hc g (List.mem_filterMap.2 ⟨_, hins, rfl⟩)
      simpa using this
    | _ => rfl

/-- No function of the modules' allocated code calls a C function, since each module refuses
one. -/
theorem Run.noCCalls (R : Run T o srcs outs pss) : noCCalls (funsP srcs pss) = true := by
  simp only [funsP, renumber, Mod.noCCalls, List.all_eq_true, List.mem_flatMap, List.mem_map]
  rintro _ ⟨⟨⟨s, own⟩, ⟨_, at_⟩⟩, hmem, ⟨g, n⟩, hg, rfl⟩
  have hown : (s, own) ∈ srcs.zip (pss.map (·.p)) := (List.of_mem_zip hmem).1
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hown
  rw [List.getElem?_zip_eq_some] at hm
  obtain ⟨hs, hp⟩ := hm
  rw [List.getElem?_map] at hp
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨out, ho⟩ : ∃ out, outs[m]? = some out := by
    have : m < srcs.length := (List.getElem?_eq_some_iff.1 hs).1
    exact ⟨_, List.getElem?_eq_getElem (by rw [R.hOuts.length]; exact this)⟩
  have hc := (R.run m s out ps hs ho hps).noC
  simp only [Mod.noCCalls, List.all_eq_true] at hc
  have hgc := hc g (List.of_mem_zip hg).1
  simp only [Lin.Fn.renN] at hgc ⊢
  intro ins hins
  obtain ⟨ins₀, h₀, rfl⟩ := List.mem_map.1 hins
  have := hgc ins₀ h₀
  cases ins₀ <;> simp_all [Lin.Instr.ren, Lin.Instr.isCCall]

/-- What the link of the modules that `compileAll` compiled ran, when the module that holds the
entry comes last. It marks a set of functions `keep` that passes the check of `Lin.keepOk`, so
the program the modules make together pruned to `keep` refines it, and for every selection of
that pruned program whose functions and buffers are those of a selection of the program at the
kept numbers, the linked objects are objects of the pruned selection renamed into the names of the
linked program, and the link enters at the entry function and reserves the stack bound of the
pruned program. -/
theorem Run.link (R : Run T o srcs outs pss) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) {img : Image} (hli : linkImage T outs = .ok img)
    {ren : (String → String) → T.arch.SInstr → T.arch.SInstr} (RL : RenLaws T.asm ren)
    {A : Asm.Prog T.arch}
    (hf : ∀ f ∈ A.funs, ∃ m s out ps sel, ModSel T srcs outs pss m s out ps sel ∧
      ∃ r ∈ sel, renFn ren (globName srcs outs) f = renFn ren (fwdOf s out) r.1)
    (hd : ∀ d ∈ A.data, ∃ m s out ps sel, ModSel T srcs outs pss m s out ps sel ∧
      ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2))
    (hb : A.bss = []) :
    ∃ keep, Lin.keepOk { (combined srcs).1 with funs := funsP srcs pss } keep = true ∧
      ∃ objs, ∀ A' : Asm.Prog T.arch,
        KeptSel ren keep { (combined srcs).1 with funs := funsP srcs pss } A A' (globName srcs outs)
          (globName srcs outs ∘ unrankSym keep (funsP srcs pss).length) →
        Asm.ObjectsOf T.asm (renP ren (globName srcs outs ∘ unrankSym keep (funsP srcs pss).length) A')
          objs ∧
        (globName srcs outs ∘ unrankSym keep (funsP srcs pss).length)
          (Sel.fnSym ({ (combined srcs).1 with funs := funsP srcs pss }.keepOnly keep).main) =
          entrySym ∧
        Link.link (T.linkCfg entrySym (({ (combined srcs).1 with funs := funsP srcs pss }.keepOnly
          keep).stackBytes (T.target.frameModel.words T.k T.c))) objs = .ok img := by
  obtain ⟨hcl, hnd, -, hio⟩ := linkImage_ok hli
  obtain ⟨main, hmn, hkf, hnames, -, hlink⟩ := hio (R.in_order hnd)
  rw [expList_names] at hnd
  have he := R.entry_name hlast ht
  have hmain : main = (combined srcs).1.main := by
    rw [idxOf_get (by rw [fnsOf_names hcl]; exact hnd) (by rw [fnsOf_names hcl]; exact he)] at hmn
    exact (Option.some.inj hmn).symm
  subst hmain
  rw [R.data_eq hcl] at hlink
  rw [R.fc_eq hcl hnd] at hkf hnames hlink
  generalize hkeep : reachFc ((funsP srcs pss).map fun f => (f.frame, callees f))
    (combined srcs).1.main = keep at hkf hnames hlink
  have hk : Lin.keepOk { (combined srcs).1 with funs := funsP srcs pss } keep = true :=
    keepOk_of_fc hkf
  rw [stackOf_eq _ { (combined srcs).1 with funs := funsP srcs pss } R.noCCalls,
    ← (Lin.keepOnly_renum hk).stackBytes_eq] at hlink
  have hflat : (outs.flatMap (·.exports)).map (·.name) = (fnsOf outs).map (·.1.name) :=
    (fnsOf_names hcl).symm
  have hname : ∀ i, i < (funsP srcs pss).length → ∃ sg,
      (outs.flatMap (·.exports))[i]? = some sg ∧ globName srcs outs (Sel.fnSym i) = sg.name ∧
        keptName (fnsOf outs) keep sg.name = keep i := by
    intro i hi
    obtain ⟨sg, hsg⟩ : ∃ sg, (outs.flatMap (·.exports))[i]? = some sg :=
      ⟨_, List.getElem?_eq_getElem (by rw [R.flat_length]; exact hi)⟩
    refine ⟨sg, hsg, globName_fnSym hsg, ?_⟩
    have : ((fnsOf outs).map (·.1.name))[i]? = some sg.name := by
      rw [← hflat, List.getElem?_map, hsg]; rfl
    simp [keptName, idxOf_get (by rw [← hflat]; exact hnd) this]
  refine ⟨keep, hk, _, fun A' KS => ⟨R.objectsKept RL (fun f hf' => ?_) (fun d hd' => ?_)
    (by rw [KS.bss, hb]) hnames, ?_, hlink⟩⟩
  · obtain ⟨i, g, hki, hil, hg, hgn, hfe⟩ := KS.funs f hf'
    obtain ⟨m, s, out, ps, sel, H, r, hr, hre⟩ := hf g (List.mem_of_getElem? hg)
    refine ⟨m, s, out, ps, sel, H, r, hr, hfe.trans hre, ?_⟩
    have := congrArg Asm.Fn.name hfe
    simp only [renFn] at this
    rw [this, hgn]
    obtain ⟨sg, -, h1, h2⟩ := hname i hil
    rw [h1, h2]; exact hki
  · obtain ⟨e, he', hde⟩ := KS.data d hd'
    obtain ⟨m, s, out, ps, sel, H, r, hr, e', he'', hee⟩ := hd e he'
    exact ⟨m, s, out, ps, sel, H, r, hr, e', he'', hde.trans hee⟩
  · obtain ⟨hm, hml, -⟩ := Lin.keepOk_spec hk
    rw [List.getElem?_map] at he
    obtain ⟨sg, hsg, hsn⟩ := Option.map_eq_some_iff.1 he
    show globName srcs outs (unrankSym keep _ (Sel.fnSym (Lin.rank keep (combined srcs).1.main))) =
      entrySym
    rw [unrankSym_fn hm hml, globName_fnSym hsg, hsn]

end Mod

/-! ## The statement -/

/-- The compiler that compiles module by module is sound on x64 Linux, for every setting of the
options, every assignment of functions to modules and every set of further functions. -/
theorem compileModular_sound : Mod.compileModular_sound.Statement := by
  intro o modOf top extras p b hc hs
  obtain ⟨T, srcs, Q, renumbering, cov, outs, bs, fp, q, hT, hq, hm, hl, hR, hin, hQ, hlast, hca, hlk, rfl,
    rfl⟩ := compileModular_spec hc
  obtain rfl : T = x64Tgt o := by simpa [Tgt.of?] using hT.symm
  obtain ⟨s, hs', ht⟩ := (Option.any_eq_true _ _).1 hlast
  obtain ⟨pss, R⟩ := Run.of_compileAll hca
  have hmain := R.main_succ hs' ht
  obtain ⟨L⟩ := R.lock (R.main_lt hs' ht)
  obtain ⟨A, hA, hAm, hAb, hf, hd⟩ := R.x64_select (combined srcs).1 (by omega)
  obtain ⟨img, hli, hw⟩ := Link.bind_ok hlk
  obtain ⟨keep, hk, objs, H⟩ := R.link hs' ht hli x64_renLaws hf hd hAb
  have hlv := R.live_of (combined srcs).1 (by omega)
  have hlv' : RegAlloc.Live.of { (combined srcs).1 with funs := funsP srcs pss } =
      some (RegAlloc.Live.compute { (combined srcs).1 with funs := funsP srcs pss }) := by
    rw [hlv, compute_eq]; rfl
  obtain ⟨A', hA', KS⟩ := x64_select_keepOnly hk hlv' (symAgree_unrank _ _ _) hA
  obtain ⟨ho, hent, hlink⟩ := H A' KS
  -- the kept own functions' renamed names are distinct, because the modules export distinct names
  have hnd := x64_keepOnly_names_nodup (srcs := srcs) (outs := outs) hA'
    (by have := (linkImage_ok hli).2.1; rwa [expList_names] at this)
    (Nat.le_of_eq R.flat_length.symm)
  have hk' : X64.KC (Compile.x64K o) (Compile.x64C o) :=
    ⟨by unfold Compile.x64K; (try split) <;> omega,
      by unfold Compile.x64C; decide⟩
  exact SoundFor.of_sim hq (x64_sound_of_parts hm hl (Opt.Sim.safe hq hs) hk'
    (Lin.Renum.lockAfter ((hR.lockBack hin hQ).lock.trans L) (Lin.keepOnly_renum hk)
      fun hw => (Lin.keepOnly_renum hk).wf (fun _ _ hj => Lin.keepOnly_onto hj) hw) hA'
    (x64_budget_keepOnly hk hlv' (R.x64_budget _ hmain hs' ht))
    (x64_init hA' ho hlink rfl rfl hent rfl hnd) hw)

end Millipede
