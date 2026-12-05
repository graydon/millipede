module

public import Millipede.Object.ModuleBlocks

@[expose] public section

/-!
# The checks of the modules give the checks of the program they make together

A module checks each of its functions in its view, where an import is a stub with the frame and
the returned words of its signature. The program the modules make together holds the same
function renumbered. The lemmas below carry each check of one function from the view to that
program, given that every import's signature describes the function it names there.
-/

namespace Millipede.Mod

open Lin (Instr)

theorem all2_length {α β : Type} {F : Nat → α → β → Bool} {k : Nat} {as : List α} {bs : List β}
    (h : RegAlloc.all2 F k as bs = true) : bs.length = as.length :=
  (RegAlloc.all2_spec h).1

theorem all2_get {α β : Type} {F : Nat → α → β → Bool} {k : Nat} {as : List α} {bs : List β}
    (h : RegAlloc.all2 F k as bs = true) :
    ∀ j a b, as[j]? = some a → bs[j]? = some b → F (k + j) a b = true := fun j a b ha hb => by
  obtain ⟨b', hb', hF⟩ := (RegAlloc.all2_spec h).2 j a ha
  rw [hb] at hb'; cases hb'; exact hF

theorem all2_of_get {α β : Type} {F : Nat → α → β → Bool} :
    ∀ {k : Nat} {as : List α} {bs : List β}, bs.length = as.length →
      (∀ j a b, as[j]? = some a → bs[j]? = some b → F (k + j) a b = true) →
      RegAlloc.all2 F k as bs = true
  | _, [], [], _, _ => rfl
  | k, a :: as, b :: bs, hl, h => by
    simp only [RegAlloc.all2, Bool.and_eq_true]
    refine ⟨by simpa using h 0 a b rfl rfl, all2_of_get (by simpa using hl) fun j x y hx hy => ?_⟩
    have := h (j + 1) x y (by simpa using hx) (by simpa using hy)
    rwa [show k + (j + 1) = k + 1 + j by omega] at this
  | _, [], _ :: _, h, _ | _, _ :: _, [], h, _ => by simp at h

/-- The renamed block of a module: each function renamed by `at_` under its name in `ns`. -/
def renBlock (at_ : Nat → Nat) (fs : List Lin.Fn) (ns : List String) : List Lin.Fn :=
  (fs.zip ns).map fun (f, n) => f.renN at_ n

theorem renBlock_get {at_ : Nat → Nat} {fs : List Lin.Fn} {ns : List String} {j : Nat} :
    (renBlock at_ fs ns)[j]? = (fs[j]?).bind fun f => (ns[j]?).map fun n => f.renN at_ n := by
  simp only [renBlock, List.getElem?_map, List.zip, List.getElem?_zipWith]
  cases fs[j]? <;> cases ns[j]? <;> rfl

theorem renBlock_length {at_ : Nat → Nat} {fs : List Lin.Fn} {ns : List String}
    (h : fs.length = ns.length) : (renBlock at_ fs ns).length = fs.length := by
  simp [renBlock, h]

/-- The program the modules make together, from each module's functions `sel ps` after its
passes, as blocks over the modules, their passes and their layout. -/
theorem renumber_fst (srcs : List Src) {β : Type} (xs : List β) (sel : β → List Lin.Fn) :
    (renumber srcs (xs.map sel)).1 = ((srcs.zip xs).zip (layout srcs 0 {}).1).flatMap
      fun ((s, x), (_, at_)) => renBlock at_ (sel x) (s.lin.map (·.name)) := by
  simp only [renumber, renBlock]
  rw [List.zip_map_right, List.zip_map_left, List.flatMap_map]
  rfl

/-- A function of a view: a stub below `base`, and otherwise one of the module's own. -/
theorem view_get (base : Nat) (stub : Nat → Lin.Fn) (own : List Lin.Fn) (g : Nat) :
    (view base stub own).funs[g]? = if g < base then some (stub g) else own[g - base]? := by
  simp only [view, List.getElem?_append, List.length_map, List.length_range]
  split <;> simp_all

/-- The callees of a function that passes `wfFn` at number `i` are below `i`. -/
theorem wfFn_call {fa : Nat → Option Lin.Fn} {i : Nat} {fn : Lin.Fn} (h : wfFn fa i fn = true)
    {g : Nat} {a : List Flat.Operand} {d : Nat} (hc : Instr.call g a d ∈ fn.code) : g < i := by
  simp only [wfFn, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hc
  simp only [RegAlloc.instrWf, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

end Millipede.Mod

namespace Millipede.Mod

/-- What the compile of module `s` to `out`, accepting the C calls that `cOk` accepts, ran: the
passes `ps` against the imported signatures, the exports they give and whether it holds the entry
function (proof-only evidence). -/
structure ModRunC (T : Tgt) (o : Compile.Options) (cOk : List Lin.Fn → Bool) (s : Src) (out : Out)
    (ps : Passes) : Prop where
  /-- the passes ran on the module's functions against the imported signatures -/
  passes : passes T o (out.imports.toArray[·]?) out.imports.length (argWordsAt s.words out.imports.length)
    s.lin = .ok ps
  /-- the exports are the signatures the passes give, each with the calling convention the module
  records for its name -/
  exports : ∃ conv : String → SigConv, out.exports = expsOf T out.imports.length s.lin
    (stacksOf (T.target.frameModel.words T.k T.c) out.imports ps.p) conv
  /-- every function's stack is within `maxStack` -/
  stackLe : ∀ sg ∈ out.exports, sg.stack ≤ maxStack
  /-- every compiled function fits the signature its type gives (`fitsSig`) -/
  fits : ∀ j sg fp, out.exports[j]? = some sg → ps.p[j]? = some fp →
    fitsSig T.k T.c (s.top.isSome && j + 1 == ps.p.length) ps ps.pot.get (out.imports.length + j) (s.words.getD j 0) fp sg = true
  base : out.imports.length = s.imports.length
  /-- each imported signature carries the name the module imports it by, which `importSigs`
  checks -/
  names : out.imports.map (·.name) = s.imports
  /-- no import is the entry function, which `importSigs` checks -/
  noEntry : ∀ n ∈ s.imports, n ≠ entrySym
  emit : emit T s out.imports ps out.exports = .ok ((out.fobjs, out.dobj), out.calls)
  guard : T.guard = true
  hasMain : out.hasMain = s.top.isSome
  /-- the allocated functions pass the check of C calls -/
  calls : cOk ps.p = true
  /-- the module records the target and options it was compiled under -/
  opts : out.opts = T.opts
  /-- the module records each function's frame for the link -/
  frames : out.frames = ps.p.map (·.frame)
  /-- the module records each function's data block for the link -/
  datas : out.datas = ps.p.map (·.data)

/-- What the compile of module `s` to `out` for Millipede's linker ran, which calls no C
function. -/
abbrev ModRun (T : Tgt) (o : Compile.Options) (s : Src) (out : Out) (ps : Passes) : Prop :=
  ModRunC T o noCCalls s out ps

/-- A module compiled for Millipede's linker calls no C function. -/
theorem ModRun.noC {T : Tgt} {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun T o s out ps) : noCCalls ps.p = true :=
  M.calls

/-- A successful compile of a module that accepts the C calls `cOk` accepts gives the facts
`ModRunC` of its passes. -/
theorem ModRunC.of_compileCalls {T : Tgt} {o : Compile.Options} {cOk : List Lin.Fn → Bool} {s : Src}
    {sigs : String → Option Sig} {out : Out} (h : compileCalls T o cOk s sigs = .ok out) :
    ∃ ps, ModRunC T o cOk s out ps := by
  obtain ⟨imps, ps, hi, hp, rfl, he, hst, hfit, hm, hg, hmain, hc, hopts, hfr, hda⟩ := compileCalls_ok h
  exact ⟨ps, ⟨hp, ⟨_, he⟩, hst, hfit, importSigs_length hi, importSigs_names hi, importSigs_noEntry hi, hm, hg,
    hmain, hc, hopts, hfr, hda⟩⟩

theorem ModRun.of_compile {T : Tgt} {o : Compile.Options} {s : Src} {sigs : String → Option Sig}
    {out : Out} (h : compile T o s sigs = .ok out) : ∃ ps, ModRun T o s out ps :=
  ModRunC.of_compileCalls h


/-- The facts of a module's passes that the checks of the program read. -/
structure PassFacts (T : Tgt) (o : Compile.Options) (sigs : Nat → Option Sig) (base : Nat)
    (own : List Lin.Fn) (ps : Passes) : Prop where
  f1 : ps.f1 = if o.idOps then own.map RegAlloc.idOpsFn else own
  qf : (ps.qb, ps.fs) = branchStep o base ps.f1
  front : frontOk o sigs base ps.f1 ps.qb ps.fs = true
  cs : ps.cs.size = base + own.length
  /-- the slots zeroed at each function's entry, against some argument words -/
  zs : ∃ ws, ps.zs = zerosOwn sigs base ws ps.qb
  /-- every call passes zero in the slots that its callee zeroes at its entry -/
  zeroCalls : callsPassZeros (zerosAtView sigs base ps.zs) ps.qb = true
  qc : ps.q = withCopies base ps.cs ps.zs ps.qb
  alloc : allocOk T sigs base ps.q ps.p ps.maps ps.lv = true
  entry : entryMapped base ps.q.length ps.maps ps.lv = true
  maps : ∃ rs : Array RegAlloc.Alloc.FnRes, ps.maps = mapsOf sigs base rs ∧
    rs.size = ps.p.length
  live : ps.lv = liveOf sigs base (Lin.natAt (view base (stubAt sigs (·.frame)) ps.p).retLens) ps.p
  pot : ps.pot = potOf T sigs base ps.p ps.lv

theorem copiesOwn_size (cl : RegAlloc.Alloc.Classes) (ws : Nat → Nat) (sigs : Nat → Option Sig)
    (base : Nat) (qb : List Lin.Fn) : (copiesOwn cl ws sigs base qb).size = base + qb.length := by
  simp [copiesOwn]

theorem withCopies_length (base : Nat) (cs : Array (List Nat)) (zs : List (List Nat)) (qb : List Lin.Fn) :
    (withCopies base cs zs qb).length = qb.length := by
  simp [withCopies]

theorem withCopies_get {base : Nat} {cs : Array (List Nat)} {zs : List (List Nat)} {qb : List Lin.Fn} {j : Nat} :
    (withCopies base cs zs qb)[j]? = (qb[j]?).map fun fn =>
      RegAlloc.EntryCopy.fnWith (entryPre base cs zs j fn) fn := by
  simp [withCopies, List.getElem?_mapIdx]

theorem PassFacts.of {T : Tgt} {o : Compile.Options} {sigs : Nat → Option Sig} {base : Nat}
    {ws : Nat → Nat} {own : List Lin.Fn} {ps : Passes}
    (h : passes T o sigs base ws own = .ok ps) : PassFacts T o sigs base own ps := by
  obtain ⟨cl, h1, h2, h3, hc, hz, hzc, hq, h4, h5⟩ := passes_ok h
  have hp : (attempt T o sigs base ps.q cl).1 = ps.p := by rw [h4]
  have hm : (attempt T o sigs base ps.q cl).2.1 = ps.maps := by rw [h4]
  have hl : (attempt T o sigs base ps.q cl).2.2.1 = ps.lv := by rw [h4]
  have ha : (attempt T o sigs base ps.q cl).2.2.2 = true := by rw [h4]
  have hcs : ps.cs.size = base + own.length := by
    have hb := congrArg Prod.fst h2
    simp only at hb
    rw [hc, copiesOwn_size, hb, (branchStep_len o base ps.f1).1, h1]; split <;> simp
  dsimp only [attempt] at hp hm hl ha
  rw [hm, hl, hp, Bool.and_eq_true] at ha
  refine ⟨h1, h2, h3, hcs, ⟨ws, hz⟩, hzc, hq, ha.1, ha.2, ?_,
    by rw [← hp]; exact hl.symm, h5⟩
  rw [← hm, ← hp]; exact ⟨_, rfl, by simp⟩

/-- Every location live at the entry of a function checked by `entryMapped` is the location of a
pair of the function's entry map. -/
theorem entryMapped_spec {base n : Nat} {maps : Array (Array RegAlloc.LocMap)} {lv : RegAlloc.LiveSets}
    (h : entryMapped base n maps lv = true) {j x : Nat} (hj : j < n)
    (hx : x ∈ RegAlloc.liveAt lv (base + j) 0) : ∃ p ∈ RegAlloc.mapOf maps (base + j) 0, p.2 = x := by
  simp only [entryMapped, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at h
  exact h j hj x hx

theorem PassFacts.lengths {T : Tgt} {o : Compile.Options} {sigs : Nat → Option Sig} {base : Nat}
    {own : List Lin.Fn} {ps : Passes} (H : PassFacts T o sigs base own ps) :
    ps.f1.length = own.length ∧ ps.q.length = own.length ∧ ps.p.length = own.length ∧
      ps.fs.size = base + own.length ∧ ps.qb.length = own.length := by
  have hq := congrArg Prod.fst H.qf
  have hfs := congrArg Prod.snd H.qf
  simp only at hq hfs
  have h1 : ps.f1.length = own.length := by rw [H.f1]; split <;> simp
  have h2 : ps.qb.length = own.length := by rw [hq, (branchStep_len o base ps.f1).1, h1]
  have h2' : ps.q.length = own.length := by rw [H.qc, withCopies_length, h2]
  have h3 : ps.p.length = ps.q.length := all2_length H.alloc
  exact ⟨h1, h2', by omega, by rw [hfs, (branchStep_len o base ps.f1).2, h1], h2⟩

theorem PassFacts.noBranch {T : Tgt} {o : Compile.Options} {sigs : Nat → Option Sig}
    {base : Nat} {own : List Lin.Fn} {ps : Passes} (H : PassFacts T o sigs base own ps)
    (hb : branchesOn o = false) : ps.qb = ps.f1 := by
  have := congrArg Prod.fst H.qf
  simpa [branchStep, hb] using this

end Millipede.Mod

namespace Millipede.Mod

/-- Export `j` of a module is the signature that the type of its function `j` gives, with the
stack `stk` gives the function. -/
theorem expsOf_get {T : Tgt} {base : Nat} {own : List Lin.Fn} {stk : List Nat} {conv : String → SigConv}
    {j : Nat} {sg : Sig} (h : (expsOf T base own stk conv)[j]? = some sg) :
    ∃ fo, own[j]? = some fo ∧ sg = T.sigOf fo.name (conv fo.name) (stk.getD (base + j) 0) := by
  simp only [expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> simp [h1] at h
  subst h
  exact ⟨_, rfl, by simp [List.getD_eq_getElem?_getD]⟩

/-- The stack that an exported signature records is the stack `stk` gives its function. -/
theorem expsOf_stack {T : Tgt} {base : Nat} {own : List Lin.Fn} {stk : List Nat} {conv : String → SigConv}
    {j : Nat} {sg : Sig} (h : (expsOf T base own stk conv)[j]? = some sg) :
    sg.stack = stk.getD (base + j) 0 := by
  obtain ⟨_, -, rfl⟩ := expsOf_get h
  rfl

/-- Each pair of the x64 entry map of a function with `q` argument words maps slot `FR + i`, for an
`i` below `q`, to the location of C's argument register `i` past the `k` preserved locations. -/
theorem x64Entry_mem {k q : Nat} {p : Nat × Nat} (h : p ∈ x64Entry k q) :
    Flat.FR ≤ p.1 ∧ p.1 - Flat.FR < q ∧ p.2 = k + Compile.x64Args.getD (p.1 - Flat.FR) 0 := by
  simp only [x64Entry, Compile.abiPins, List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨⟨y, x⟩, ⟨⟨j, hj, he⟩, hc⟩, rfl⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  -- a word past C's argument registers has no pair, so `j` indexes one
  have h6 : j < Compile.x64Args.length := by
    false_or_by_contra
    simp_all [List.getD_eq_getElem?_getD]
  refine ⟨by omega, by omega, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h6]

/-- In an x64 module compile, the entry map of every compiled function pins each of its argument
words to its C argument register: each pair `(y, x)` has `y = FR + i` for an `i` below the number of
its argument words past the fixed ones and `x` the location of argument register `i`, with `k`
preserved register locations. The compile's check `fitsSig` gives it (`ModRunC.fits`): the map's
pairs are among those of the signature its type gives, which `x64Entry` builds. -/
theorem ModRun.entryPin {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun (x64Tgt o) o s out ps) {j : Nat} {sg : Sig} {fp : Lin.Fn}
    (hj : out.exports[j]? = some sg) (hfp : ps.p[j]? = some fp) :
    ∀ p ∈ RegAlloc.mapOf ps.maps (out.imports.length + j) 0, Flat.FR ≤ p.1 ∧
      p.1 - Flat.FR < s.words.getD j 0 - Flat.FR ∧
      p.2 = Compile.x64K o + Compile.x64Args.getD (p.1 - Flat.FR) 0 := by
  have h := M.fits j sg fp hj hfp
  obtain ⟨conv, he⟩ := M.exports
  rw [he] at hj
  obtain ⟨fo, -, rfl⟩ := expsOf_get hj
  intro p hp
  -- the entry function's map is empty, and any other function's pairs are the type's
  unfold fitsSig at h
  split at h
  · simp [List.isEmpty_iff.1 h] at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  simp only [Tgt.sigOf, Sig.conv] at h
  have hm := x64Entry_mem (h.1.1.2 p hp)
  have hw : s.words.getD j 0 = Flat.FR + (conv fo.name).argWords := h.1.1.1.1
  exact ⟨hm.1, by omega, hm.2.2⟩

/-- The renumbering of module `s`, number `m` of `srcs`, into the program they make together. -/
def atM (srcs : List Src) (m : Nat) (s : Src) : Nat → Nat :=
  atOf (layout (srcs.take m) 0 {}).2 s.imports (offAt Src.len srcs m)

theorem zip_get {α β : Type} {a : List α} {b : List β} {m : Nat} {x : α} {y : β}
    (ha : a[m]? = some x) (hb : b[m]? = some y) : (a.zip b)[m]? = some (x, y) :=
  List.getElem?_zip_eq_some.2 ⟨ha, hb⟩

theorem mem_zip_get {α β : Type} {a : List α} {b : List β} {z : α × β} (h : z ∈ a.zip b) :
    ∃ m : Nat, a[m]? = some z.1 ∧ b[m]? = some z.2 := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h
  exact ⟨m, List.getElem?_zip_eq_some.1 hm⟩

/-- The modules, their passes and their layout, which index the blocks of the program the modules
make together. -/
def modL (srcs : List Src) (pss : List Passes) : List ((Src × Passes) × (Nat × (Nat → Nat))) :=
  (srcs.zip pss).zip (layout srcs 0 {}).1

theorem modL_get {srcs : List Src} {pss : List Passes} {m : Nat} {s : Src} {ps : Passes}
    (hs : srcs[m]? = some s) (hp : pss[m]? = some ps) :
    (modL srcs pss)[m]? = some ((s, ps), (offAt Src.len srcs m, atM srcs m s)) :=
  zip_get (zip_get hs hp) (by rw [layout_get, hs]; simp [atM])

theorem modL_mem {srcs : List Src} {pss : List Passes} {x : (Src × Passes) × (Nat × (Nat → Nat))}
    (h : x ∈ modL srcs pss) : ∃ m : Nat, srcs[m]? = some x.1.1 ∧ pss[m]? = some x.1.2 := by
  obtain ⟨m, h1, -⟩ := mem_zip_get h
  exact ⟨m, (List.getElem?_zip_eq_some.1 h1)⟩

theorem modL_off {srcs : List Src} {pss : List Passes} (hps : pss.length = srcs.length) (m : Nat) :
    offAt (fun x => x.1.1.len) (modL srcs pss) m = offAt Src.len srcs m := by
  refine offAt_congr _ _ _ _ (by simp [modL, layout_length, hps]) (fun i x y hx hy => ?_) m
  obtain ⟨h1, -⟩ := List.getElem?_zip_eq_some.1 hx
  obtain ⟨h1, -⟩ := List.getElem?_zip_eq_some.1 h1
  rw [hy] at h1; cases h1; rfl

/-- The lengths of the functions after the passes of each module. -/
def Lens (srcs : List Src) (pss : List Passes) (sel : Passes → List Lin.Fn) : Prop :=
  ∀ (m : Nat) (s : Src) (ps : Passes), srcs[m]? = some s → pss[m]? = some ps → (sel ps).length = s.len

/-- A function of the program the modules make together, looked up in its module's block. -/
theorem glob_get {srcs : List Src} {pss : List Passes} {sel : Passes → List Lin.Fn}
    (hps : pss.length = srcs.length) (hlen : Lens srcs pss sel)
    {m : Nat} {s : Src} {ps : Passes} (hs : srcs[m]? = some s) (hp : pss[m]? = some ps)
    {j : Nat} (hj : j < s.len) :
    (renumber srcs (pss.map sel)).1[offAt Src.len srcs m + j]? =
      (renBlock (atM srcs m s) (sel ps) (s.lin.map (·.name)))[j]? := by
  rw [renumber_fst, ← modL_off hps]
  refine getElem?_flatMap (fun x : (Src × Passes) × (Nat × (Nat → Nat)) =>
    renBlock x.2.2 (sel x.1.2) (x.1.1.lin.map (·.name))) (fun x => x.1.1.len) (modL srcs pss)
    (fun x hx => ?_) m _ j (modL_get hs hp) hj
  obtain ⟨m', h1, h2⟩ := modL_mem hx
  have := hlen m' _ _ h1 h2
  rw [renBlock_length (by simpa [Src.len] using this), this]

end Millipede.Mod

namespace Millipede.Mod

/-- What `compileAll` ran, with the passes `pss` of each module: the passes and exports of each
module, and each import's signature exported by a function before the module. -/
structure Run (T : Tgt) (o : Compile.Options) (srcs : List Src) (outs : List Out)
    (pss : List Passes) : Prop where
  hOuts : Outs srcs outs
  pss_len : pss.length = srcs.length
  run : ∀ (m : Nat) (s : Src) (out : Out) (ps : Passes), srcs[m]? = some s → outs[m]? = some out →
    pss[m]? = some ps → ModRun T o s out ps
  imports : ∀ (m : Nat) (s : Src) (out : Out) (g : Nat) (sg : Sig), srcs[m]? = some s →
    outs[m]? = some out → out.imports[g]? = some sg →
    atM srcs m s g < offAt Src.len srcs m ∧
      ∃ sg', (outs.flatMap (·.exports))[atM srcs m s g]? = some sg' ∧ sg'.Agree sg

theorem expsOf_names {T : Tgt} {base : Nat} {own : List Lin.Fn} {stk : List Nat}
    {conv : String → SigConv} :
    (expsOf T base own stk conv).map (·.name) = own.map (·.name) := by
  simp only [expsOf, List.map_map]
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases own[j]? <;> rfl

end Millipede.Mod

namespace Millipede.Mod

end Millipede.Mod

namespace Millipede.Mod

theorem lens_block {srcs : List Src} {pss : List Passes} {sel : Passes → List Lin.Fn}
    (hlen : Lens srcs pss sel) {x : (Src × Passes) × (Nat × (Nat → Nat))} (hx : x ∈ modL srcs pss) :
    (renBlock x.2.2 (sel x.1.2) (x.1.1.lin.map (·.name))).length = x.1.1.len := by
  obtain ⟨m', h1, h2⟩ := modL_mem hx
  have := hlen m' _ _ h1 h2
  rw [renBlock_length (by simpa [Src.len] using this), this]

/-- A function of the program the modules make together is function `j` of a module, renamed. -/
theorem glob_inv {srcs : List Src} {pss : List Passes} {sel : Passes → List Lin.Fn}
    (hps : pss.length = srcs.length) (hlen : Lens srcs pss sel) {G : Nat} {f : Lin.Fn}
    (h : (renumber srcs (pss.map sel)).1[G]? = some f) :
    ∃ m s ps j, srcs[m]? = some s ∧ pss[m]? = some ps ∧ j < s.len ∧ G = offAt Src.len srcs m + j ∧
      (renBlock (atM srcs m s) (sel ps) (s.lin.map (·.name)))[j]? = some f := by
  rw [renumber_fst] at h
  obtain ⟨m, x, j, hx, hj, rfl, hf⟩ := getElem?_flatMap_inv (fun x : (Src × Passes) × (Nat × (Nat → Nat)) =>
    renBlock x.2.2 (sel x.1.2) (x.1.1.lin.map (·.name))) (fun x => x.1.1.len) (modL srcs pss)
    (fun x hx => lens_block hlen hx) G f h
  obtain ⟨⟨s, ps⟩, off, at_⟩ := x
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hx
  obtain ⟨hs, hp⟩ := List.getElem?_zip_eq_some.1 h1
  have h3 := modL_get hs hp
  rw [hx] at h3
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h3
  obtain ⟨-, rfl⟩ := h3
  exact ⟨m, s, ps, j, hs, hp, hj, by rw [modL_off hps m], hf⟩

theorem glob_length {srcs : List Src} {pss : List Passes} {sel1 sel2 : Passes → List Lin.Fn}
    (hl1 : Lens srcs pss sel1) (hl2 : Lens srcs pss sel2) :
    (renumber srcs (pss.map sel2)).1.length = (renumber srcs (pss.map sel1)).1.length := by
  rw [renumber_fst, renumber_fst, List.length_flatMap, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [lens_block hl1 hx, lens_block hl2 hx]

end Millipede.Mod

namespace Millipede.Mod

theorem atM_own (srcs : List Src) (m : Nat) (s : Src) (j : Nat) :
    atM srcs m s (s.imports.length + j) = offAt Src.len srcs m + j := by
  simp only [atM, atOf]; rw [ite_eq_right (by omega)]; simp

theorem atM_ge {srcs : List Src} {m : Nat} {s : Src} {g : Nat} (hg : s.imports.length ≤ g) :
    atM srcs m s g = offAt Src.len srcs m + (g - s.imports.length) := by
  simp [atM, atOf, Nat.not_lt.2 hg]

end Millipede.Mod

namespace Millipede.Mod

/-- The Lin program that the modules `srcs` make together, in their order: each module's functions
follow those of the modules before it, a call names its callee's number in this program, and the
entry function comes last. With it come the numbers of the functions by name. -/
def combined (srcs : List Src) : Lin.Prog × Std.HashMap String Nat :=
  let (funs, idx) := renumber srcs (srcs.map (·.lin))
  ({ funs, main := funs.length - 1 }, idx)

end Millipede.Mod
