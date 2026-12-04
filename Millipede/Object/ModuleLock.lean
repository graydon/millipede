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

/-- The well-formedness check of one instruction reads of a callee only its frame and its number of
returned words, so it holds of the instruction renamed by `renumbering` in a program whose function
`renumbering g` has the frame and returned words of each callee `g` below the caller, when
`renumbering` keeps the callee below the caller. -/
theorem instrWf_ren {renumbering : Nat → Nat} {fa fb : Nat → Option Lin.Fn} {i fr len : Nat} {ins : Instr}
    (hf : ∀ g f, g < i → fa g = some f →
      ∃ f', fb (renumbering g) = some f' ∧ f'.frame = f.frame ∧ f'.ret.length = f.ret.length)
    (hd : ∀ g, g < i → renumbering g < renumbering i)
    (h : RegAlloc.instrWf fa i fr len ins = true) :
    RegAlloc.instrWf fb (renumbering i) fr len (ins.ren renumbering) = true := by
  cases ins with
  | call g a d =>
    simp only [RegAlloc.instrWf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, ha⟩, hc⟩ := h
    simp only [Lin.Instr.ren, RegAlloc.instrWf, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hd g hg, ha⟩, ?_⟩
    cases hfa : fa g with
    | none => rw [hfa] at hc; cases hc
    | some f =>
      rw [hfa] at hc
      obtain ⟨f', hf', h1, h2⟩ := hf g f hg hfa
      rw [hf']
      simpa only [Bool.and_eq_true, decide_eq_true_eq, h1, h2] using hc
  | _ => exact h

/-- `wfFn` carries over to the renamed function, as `instrWf_ren` says. -/
theorem wfFn_ren {renumbering : Nat → Nat} {fa fb : Nat → Option Lin.Fn} {i : Nat} {fn : Lin.Fn} (n : String)
    (hf : ∀ g f, g < i → fa g = some f →
      ∃ f', fb (renumbering g) = some f' ∧ f'.frame = f.frame ∧ f'.ret.length = f.ret.length)
    (hd : ∀ g, g < i → renumbering g < renumbering i) (h : wfFn fa i fn = true) :
    wfFn fb (renumbering i) (fn.renN renumbering n) = true := by
  simp only [wfFn, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun x hx => ?_⟩
  simp only [Lin.Fn.renN, List.mem_map, List.length_map] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact instrWf_ren hf hd (h.2 y hy)

/-- The callees of a function that passes `wfFn` at number `i` are below `i`. -/
theorem wfFn_call {fa : Nat → Option Lin.Fn} {i : Nat} {fn : Lin.Fn} (h : wfFn fa i fn = true)
    {g : Nat} {a : List Flat.Operand} {d : Nat} (hc : Instr.call g a d ∈ fn.code) : g < i := by
  simp only [wfFn, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hc
  simp only [RegAlloc.instrWf, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

theorem wfFn_get_some {fa : Nat → Option Lin.Fn} {i : Nat} {fn : Lin.Fn} (h : wfFn fa i fn = true)
    {g : Nat} {a : List Flat.Operand} {d : Nat} (hc : Instr.call g a d ∈ fn.code) :
    ∃ f, fa g = some f := by
  simp only [wfFn, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hc
  simp only [RegAlloc.instrWf, Bool.and_eq_true] at this
  revert this
  cases fa g <;> simp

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
  exports : ∃ conv : String → SigConv, out.exports = expsOf out.imports.length s.lin ps ps.pot.get
    (stacksOf (T.target.frameModel.words T.k T.c) out.imports ps.p) conv
  /-- every function's stack is within `maxStack` -/
  stackLe : ∀ sg ∈ out.exports, sg.stack ≤ maxStack
  /-- every export's entry map passes the target's check `entryPinsOk` against its argument words
  past the fixed ones -/
  pins : ∀ j sg, out.exports[j]? = some sg → T.entryPinsOk (s.words.getD j 0 - Flat.FR) sg = true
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
  obtain ⟨imps, ps, hi, hp, rfl, he, hst, hpin, hm, hg, hmain, hc, hopts⟩ := compileCalls_ok h
  exact ⟨ps, ⟨hp, ⟨_, he⟩, hst, hpin, importSigs_length hi, importSigs_names hi, importSigs_noEntry hi, hm, hg,
    hmain, hc, hopts⟩⟩

theorem ModRun.of_compile {T : Tgt} {o : Compile.Options} {s : Src} {sigs : String → Option Sig}
    {out : Out} (h : compile T o s sigs = .ok out) : ∃ ps, ModRun T o s out ps :=
  ModRunC.of_compileCalls h

/-- The facts of a compile do not read the conventions that the module records in its unit, so
they hold of the unit with any other conventions. -/
theorem ModRunC.withConvs {T : Tgt} {o : Compile.Options} {cOk : List Lin.Fn → Bool} {s : Src}
    {out : Out} {ps : Passes} (M : ModRunC T o cOk s out ps) (c : List (String × SigConv)) :
    ModRunC T o cOk { s with convs := c } out ps :=
  ⟨M.passes, M.exports, M.stackLe, M.pins, M.base, M.names, M.noEntry, M.emit, M.guard, M.hasMain, M.calls,
    M.opts⟩

/-- In an x64 module compile, the entry map of every export with at most six argument words past the
fixed ones pins each of them to its C argument register: each pair `(y, x)` has `y = FR + i` for an
`i` below the number of those words and `x` the location of argument register `i`, with `k`
preserved register locations. The compile's check `entryPinsOk` of the export's signature gives it
(`ModRun.pins`), read at any number `base` of imports. -/
theorem ModRun.entryPin {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun (x64Tgt o) o s out ps) {j : Nat} {sg : Sig} (hj : out.exports[j]? = some sg)
    (base : Nat) (hq : argWordsAt s.words base (base + j) - Flat.FR ≤ 6) :
    ∀ p ∈ sg.entry, Flat.FR ≤ p.1 ∧ p.1 - Flat.FR < argWordsAt s.words base (base + j) - Flat.FR ∧
      p.2 = Compile.x64K o + Compile.x64Args.getD (p.1 - Flat.FR) 0 := by
  have hw : argWordsAt s.words base (base + j) = s.words.getD j 0 := by simp [argWordsAt]; omega
  have h := M.pins j sg hj
  rw [hw] at hq ⊢
  simp only [x64Tgt, entryPins, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd (by simpa [Compile.x64Args] using hq) h
  · intro p hp; have := h p hp; exact ⟨this.1.1, this.1.2, this.2⟩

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

theorem PassFacts.maps_size {T : Tgt} {o : Compile.Options} {sigs : Nat → Option Sig}
    {base : Nat} {own : List Lin.Fn} {ps : Passes} (H : PassFacts T o sigs base own ps) :
    ps.maps.size = base + own.length := by
  obtain ⟨rs, hm, hs⟩ := H.maps
  rw [hm, ← H.lengths.2.2.1, ← hs]
  simp [mapsOf]

theorem PassFacts.noBranch {T : Tgt} {o : Compile.Options} {sigs : Nat → Option Sig}
    {base : Nat} {own : List Lin.Fn} {ps : Passes} (H : PassFacts T o sigs base own ps)
    (hb : branchesOn o = false) : ps.qb = ps.f1 := by
  have := congrArg Prod.fst H.qf
  simpa [branchStep, hb] using this

/-- From `n` facts, one for each number below `n`, a list of `n` witnesses. -/
theorem exists_list {α : Type} (P : Nat → α → Prop) :
    ∀ n, (∀ m, m < n → ∃ x, P m x) → ∃ l : List α, l.length = n ∧ ∀ m x, l[m]? = some x → P m x
  | 0, _ => ⟨[], rfl, fun _ _ h => by simp at h⟩
  | n + 1, h => by
    obtain ⟨l, hl, hP⟩ := exists_list P n fun m hm => h m (by omega)
    obtain ⟨x, hx⟩ := h n (by omega)
    refine ⟨l ++ [x], by simp [hl], fun m y hy => ?_⟩
    rw [List.getElem?_append] at hy
    split at hy
    · exact hP m y hy
    · rename_i hm
      have : m = n := by
        have := (List.getElem?_eq_some_iff.1 hy).1
        simp at this; omega
      subst this
      simp [hl] at hy; subst hy; exact hx

end Millipede.Mod

namespace Millipede.Mod

theorem expsOf_get {base : Nat} {own : List Lin.Fn} {ps : Passes} {N : Sel.Cert} {stk : List Nat} {conv : String → SigConv}
    {j : Nat} {sg : Sig} (h : (expsOf base own ps N stk conv)[j]? = some sg) :
    ∃ fo fq fp, own[j]? = some fo ∧ ps.q[j]? = some fq ∧ ps.p[j]? = some fp ∧
      sg.frame0 = fq.frame ∧ sg.frame = fp.frame ∧ sg.data = fp.data ∧ sg.rets = fp.ret.length ∧
      sg.entry = RegAlloc.mapOf ps.maps (base + j) 0 ∧ sg.live = RegAlloc.liveAt ps.lv (base + j) 0 := by
  simp only [expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  subst h
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [Nat.add_comm], by rw [Nat.add_comm]⟩

/-- Each signature that `expsOf` gives records the convention `conv` gives for its name. -/
theorem expsOf_conv {base : Nat} {own : List Lin.Fn} {ps : Passes} {N : Sel.Cert} {stk : List Nat}
    {conv : String → SigConv} {j : Nat} {sg : Sig} (h : (expsOf base own ps N stk conv)[j]? = some sg) :
    sg.conv = conv sg.name := by
  simp only [expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  subst h
  rfl

/-- The slots that an exported signature records as zeroed at its entry are those its module's
passes zero at its function's entry. -/
theorem expsOf_zeros {base : Nat} {own : List Lin.Fn} {ps : Passes} {N : Sel.Cert} {stk : List Nat}
    {conv : String → SigConv} {j : Nat} {sg : Sig} (h : (expsOf base own ps N stk conv)[j]? = some sg) :
    sg.zeros = ps.zs.getD j [] := by
  simp only [expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  subst h
  simp [Nat.add_comm]

/-- The stack that an exported signature records is the stack `stk` gives its function. -/
theorem expsOf_stack {base : Nat} {own : List Lin.Fn} {ps : Passes} {N : Sel.Cert} {stk : List Nat} {conv : String → SigConv}
    {j : Nat} {sg : Sig} (h : (expsOf base own ps N stk conv)[j]? = some sg) :
    sg.stack = stk.getD (base + j) 0 := by
  simp only [expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  subst h
  simp [Nat.add_comm]

/-- The renumbering of module `s`, number `m` of `srcs`, into the program they make together. -/
def atM (srcs : List Src) (m : Nat) (s : Src) : Nat → Nat :=
  atOf (layout (srcs.take m) 0 {}).2 s.imports (offAt Src.len srcs m)

/-- The rows of the modules' own functions in arrays indexed by the numbers of a module's view,
one after another. -/
def rowsG {α : Type} (srcs : List Src) (pss : List Passes) (sel : Passes → Array α) : Array α :=
  ((srcs.zip pss).flatMap fun (s, ps) => (sel ps).toList.drop s.imports.length).toArray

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

/-- A row of the modules' rows, looked up in its module's block. -/
theorem rowsG_get {α : Type} {srcs : List Src} {pss : List Passes} {sel : Passes → Array α}
    (hps : pss.length = srcs.length)
    (hlen : ∀ (m : Nat) (s : Src) (ps : Passes), srcs[m]? = some s → pss[m]? = some ps →
      (sel ps).size = s.imports.length + s.len)
    {m : Nat} {s : Src} {ps : Passes} (hs : srcs[m]? = some s) (hp : pss[m]? = some ps)
    {j : Nat} (hj : j < s.len) :
    (rowsG srcs pss sel)[offAt Src.len srcs m + j]? = (sel ps)[s.imports.length + j]? := by
  have hoff : offAt Src.len srcs m = offAt (fun x : Src × Passes => x.1.len) (srcs.zip pss) m := by
    refine offAt_congr _ _ _ _ (by simp [hps]) (fun i x y hx hy => ?_) m
    obtain ⟨h1, -⟩ := List.getElem?_zip_eq_some.1 hy; rw [hx] at h1; cases h1; rfl
  rw [rowsG, List.getElem?_toArray, hoff, getElem?_flatMap
    (fun x : Src × Passes => (sel x.2).toList.drop x.1.imports.length) (fun x => x.1.len)
    (srcs.zip pss) (fun x hx => ?_) m (s, ps) j (zip_get hs hp) hj]
  · simp [List.getElem?_drop]
  · obtain ⟨m', h1, h2⟩ := mem_zip_get hx
    simp [hlen m' _ _ h1 h2]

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
    atM srcs m s g < offAt Src.len srcs m ∧ (outs.flatMap (·.exports))[atM srcs m s g]? = some sg

theorem expsOf_names {base : Nat} {own : List Lin.Fn} {ps : Passes} {N : Sel.Cert} {stk : List Nat}
    {conv : String → SigConv}
    (hq : ps.q.length = own.length) (hp : ps.p.length = own.length) :
    (expsOf base own ps N stk conv).map (·.name) = own.map (·.name) := by
  simp only [expsOf, List.map_map]
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases h1 : own[j]? with
  | none => simp [List.zip, List.getElem?_zipWith, h1]
  | some f =>
    have hj := (List.getElem?_eq_some_iff.1 h1).1
    simp [List.zip, List.getElem?_zipWith, h1, List.getElem?_eq_getElem (show j < ps.q.length by omega),
      List.getElem?_eq_getElem (show j < ps.p.length by omega)]

theorem Run.of_compileAll {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    (hc : compileAll T o srcs = .ok outs) : ∃ pss, Run T o srcs outs pss := by
  obtain ⟨hl, hm⟩ := compileAll_ok hc
  have hrun : ∀ m, m < srcs.length → ∃ ps, ∀ s out, srcs[m]? = some s → outs[m]? = some out →
      ModRun T o s out ps := by
    intro m hlt
    obtain ⟨s, hs⟩ : ∃ s, srcs[m]? = some s := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨out, ho, hco⟩ := hm m s hs
    obtain ⟨ps, hps⟩ := ModRun.of_compile hco
    exact ⟨ps, fun s' out' hs' ho' => by
      rw [hs] at hs'; rw [ho] at ho'; cases hs'; cases ho'; exact hps⟩
  obtain ⟨pss, hpl, hpss⟩ := exists_list _ srcs.length hrun
  have hO : Outs srcs outs := ⟨hl, fun m s out hs ho => by
    obtain ⟨ps, hps⟩ : ∃ ps, pss[m]? = some ps :=
      ⟨_, List.getElem?_eq_getElem (by rw [hpl]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
    have R := hpss m ps hps s out hs ho
    have L := (PassFacts.of R.passes).lengths
    rw [R.exports.choose_spec, expsOf_names L.2.1 L.2.2.1]⟩
  refine ⟨pss, hO, hpl, fun m s out ps hs ho hp => hpss m ps hp s out hs ho,
    fun m s out g sg hs ho hg => ?_⟩
  obtain ⟨out', ho', hco⟩ := hm m s hs
  rw [ho] at ho'; cases ho'
  obtain ⟨imps, ps, hi, -, rfl, -, -, -, -, -, -⟩ := compile_ok hco
  obtain ⟨n, hn, hsig⟩ := importSigs_get hi hg
  have hA := hO.agree m (by have := (List.getElem?_eq_some_iff.1 hs).1; omega) n
  rcases hA with ⟨-, h0⟩ | ⟨G, h1, h2, h3⟩
  · rw [h0] at hsig; cases hsig
  · have hat : atM srcs m s g = G := by
      have hgl := (List.getElem?_eq_some_iff.1 hn).1
      simp only [atM, atOf, hgl, ↓reduceIte, List.getElem?_toArray, List.getElem?_map, hn,
        Option.map_some, Option.getD_some, Std.HashMap.getD_eq_getD_getElem?, h1]
    rw [hat]
    exact ⟨h2, by simp only at h3; rw [← h3, hsig]⟩

end Millipede.Mod

namespace Millipede.Mod

/-- A signature that the outputs export is that of function `j` of a module `m`, after its
passes. -/
theorem Run.sig {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    {pss : List Passes} (R : Run T o srcs outs pss) {G : Nat} {sg : Sig}
    (h : (outs.flatMap (·.exports))[G]? = some sg) :
    ∃ m s ps j fq fp, srcs[m]? = some s ∧ pss[m]? = some ps ∧ j < s.len ∧
      G = offAt Src.len srcs m + j ∧ ps.q[j]? = some fq ∧ ps.p[j]? = some fp ∧
      sg.frame0 = fq.frame ∧ sg.frame = fp.frame ∧ sg.rets = fp.ret.length ∧
      fq.ret.length = fp.ret.length ∧
      sg.entry = RegAlloc.mapOf ps.maps (s.imports.length + j) 0 ∧
      sg.live = RegAlloc.liveAt ps.lv (s.imports.length + j) 0 := by
  obtain ⟨m, out, j, ho, hj, rfl, he⟩ := getElem?_flatMap_inv (·.exports) (·.exports.length) outs
    (fun _ _ => rfl) G sg h
  obtain ⟨s, hs⟩ : ∃ s, srcs[m]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [← R.hOuts.length]; exact (List.getElem?_eq_some_iff.1 ho).1)⟩
  obtain ⟨ps, hp⟩ : ∃ ps, pss[m]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.pss_len]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
  have M := R.run m s out ps hs ho hp
  rw [M.exports.choose_spec] at he
  obtain ⟨fo, fq, fp, h1, h2, h3, e1, e2, -, e3, e4, e5⟩ := expsOf_get he
  have F := PassFacts.of M.passes
  have hfn := all2_get F.alloc j fq fp h2 h3
  simp only [Bool.and_eq_true, RegAlloc.fnOk, beq_iff_eq] at hfn
  refine ⟨m, s, ps, j, fq, fp, hs, hp, by rw [← R.hOuts.len hs ho]; exact hj,
    by rw [R.hOuts.off_eq], h2, h3, e1, e2, e3, hfn.1.1.1.1.1.2.1.2, by rw [e4, M.base], by rw [e5, M.base]⟩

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

/-- A check of two programs the modules make together holds when the check of each function of
each module holds, renamed, at its number in the program. -/
theorem glob_all2 {srcs : List Src} {pss : List Passes} {sel1 sel2 : Passes → List Lin.Fn}
    {F : Nat → Lin.Fn → Lin.Fn → Bool} (hps : pss.length = srcs.length)
    (hl1 : Lens srcs pss sel1) (hl2 : Lens srcs pss sel2)
    (h : ∀ m s ps j a b n, srcs[m]? = some s → pss[m]? = some ps → j < s.len →
      (sel1 ps)[j]? = some a → (sel2 ps)[j]? = some b → (s.lin.map (·.name))[j]? = some n →
      F (offAt Src.len srcs m + j) (a.renN (atM srcs m s) n) (b.renN (atM srcs m s) n) = true) :
    RegAlloc.all2 F 0 (renumber srcs (pss.map sel1)).1 (renumber srcs (pss.map sel2)).1 = true := by
  refine all2_of_get (glob_length hl1 hl2) fun G a b ha hb => ?_
  obtain ⟨m, s, ps, j, hs, hp, hj, rfl, hfa⟩ := glob_inv hps hl1 ha
  rw [glob_get hps hl2 hs hp hj] at hb
  rw [renBlock_get] at hfa hb
  cases h1 : (sel1 ps)[j]? <;> cases h2 : (sel2 ps)[j]? <;>
    cases h3 : (s.lin.map (·.name))[j]? <;> simp [h1, h2, h3] at hfa hb
  subst hfa hb
  rw [Nat.zero_add]
  exact h m s ps j _ _ _ hs hp hj h1 h2 h3

end Millipede.Mod

namespace Millipede.Mod

theorem atM_own (srcs : List Src) (m : Nat) (s : Src) (j : Nat) :
    atM srcs m s (s.imports.length + j) = offAt Src.len srcs m + j := by
  simp only [atM, atOf]; rw [ite_eq_right (by omega)]; simp

theorem atM_ge {srcs : List Src} {m : Nat} {s : Src} {g : Nat} (hg : s.imports.length ≤ g) :
    atM srcs m s g = offAt Src.len srcs m + (g - s.imports.length) := by
  simp [atM, atOf, Nat.not_lt.2 hg]

/-- Every signature that the outputs export describes the function at its number in the program
of the functions `sel` after the passes, with the frame `fr`. -/
def SigsFit (srcs : List Src) (outs : List Out) (pss : List Passes) (sel : Passes → List Lin.Fn)
    (fr : Sig → Nat) : Prop :=
  ∀ (G : Nat) (sg : Sig), (outs.flatMap (·.exports))[G]? = some sg →
    ∃ f' : Lin.Fn, (renumber srcs (pss.map sel)).1[G]? = some f' ∧ f'.frame = fr sg ∧ f'.ret.length = sg.rets

theorem Run.fit_q {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    {pss : List Passes} (R : Run T o srcs outs pss) (hl : Lens srcs pss (·.q)) :
    SigsFit srcs outs pss (·.q) (·.frame0) := by
  intro G sg h
  obtain ⟨m, s, ps, j, fq, fp, hs, hp, hj, rfl, h2, h3, e1, -, e3, e4, -⟩ := R.sig h
  rw [glob_get R.pss_len hl hs hp hj, renBlock_get, h2]
  obtain ⟨n, hn⟩ : ∃ n, (s.lin.map (·.name))[j]? = some n :=
    ⟨_, List.getElem?_eq_getElem (by simpa [Src.len] using hj)⟩
  exact ⟨fq.renN (atM srcs m s) n, by simp [hn], by simp [Lin.Fn.renN, e1], by simp [Lin.Fn.renN, e3, e4]⟩

theorem Run.fit_p {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    {pss : List Passes} (R : Run T o srcs outs pss) (hl : Lens srcs pss (·.p)) :
    SigsFit srcs outs pss (·.p) (·.frame) := by
  intro G sg h
  obtain ⟨m, s, ps, j, fq, fp, hs, hp, hj, rfl, h2, h3, -, e2, e3, -, -⟩ := R.sig h
  rw [glob_get R.pss_len hl hs hp hj, renBlock_get, h3]
  obtain ⟨n, hn⟩ : ∃ n, (s.lin.map (·.name))[j]? = some n :=
    ⟨_, List.getElem?_eq_getElem (by simpa [Src.len] using hj)⟩
  exact ⟨fp.renN (atM srcs m s) n, by simp [hn], by simp [Lin.Fn.renN, e2], by simp [Lin.Fn.renN, e3]⟩

/-- A callee of function `j` of module `m` in its view has, at its number in the program the
modules make together, the frame and returned words it has in the view. -/
theorem Run.callee {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    {pss : List Passes} (R : Run T o srcs outs pss) {sel : Passes → List Lin.Fn} {fr : Sig → Nat}
    (hl : Lens srcs pss sel) (hfit : SigsFit srcs outs pss sel fr) {m : Nat} {s : Src} {out : Out}
    {ps : Passes} (hs : srcs[m]? = some s) (ho : outs[m]? = some out) (hp : pss[m]? = some ps)
    {j : Nat} (hj : j < s.len) :
    ∀ g f, g < out.imports.length + j →
      (view out.imports.length (stubAt (out.imports.toArray[·]?) fr) (sel ps)).funs[g]? = some f →
      ∃ f', (renumber srcs (pss.map sel)).1[atM srcs m s g]? = some f' ∧ f'.frame = f.frame ∧
        f'.ret.length = f.ret.length := by
  have M := R.run m s out ps hs ho hp
  intro g f hg hf
  rw [view_get] at hf
  split at hf
  · rename_i hlt
    obtain ⟨sg, hsg⟩ : ∃ sg, out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem hlt⟩
    simp only [stubAt, List.getElem?_toArray, hsg, Option.some.injEq] at hf
    subst hf
    obtain ⟨-, hG⟩ := R.imports m s out g sg hs ho hsg
    obtain ⟨f', h1, h2, h3⟩ := hfit _ _ hG
    exact ⟨f', h1, by simp [stubOf, h2], by simp [stubOf, h3]⟩
  · rename_i hge
    rw [M.base] at hge hg hf
    rw [atM_ge (by omega)]
    have hj' : g - s.imports.length < s.len := by omega
    rw [show offAt Src.len srcs m + (g - s.imports.length) = offAt Src.len srcs m + (g - s.imports.length)
      from rfl, glob_get R.pss_len hl hs hp hj', renBlock_get, hf]
    obtain ⟨n, hn⟩ : ∃ n, (s.lin.map (·.name))[g - s.imports.length]? = some n :=
      ⟨_, List.getElem?_eq_getElem (by simpa [Src.len] using hj')⟩
    exact ⟨f.renN (atM srcs m s) n, by simp [hn], rfl, rfl⟩

theorem Run.callee_lt {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    {pss : List Passes} (R : Run T o srcs outs pss) {m : Nat} {s : Src} {out : Out}
    (hs : srcs[m]? = some s) (ho : outs[m]? = some out) {j : Nat} :
    ∀ g, g < out.imports.length + j →
      atM srcs m s g < atM srcs m s (out.imports.length + j) := by
  intro g hg
  have hb : out.imports.length = s.imports.length := by
    obtain ⟨ps, hp⟩ : ∃ ps, pss[m]? = some ps :=
      ⟨_, List.getElem?_eq_getElem (by rw [R.pss_len]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
    exact (R.run m s out ps hs ho hp).base
  rw [hb] at hg ⊢
  rw [atM_own]
  by_cases hlt : g < s.imports.length
  · obtain ⟨sg, hsg⟩ : ∃ sg, out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have := (R.imports m s out g sg hs ho hsg).1
    omega
  · rw [atM_ge (by omega)]; omega

end Millipede.Mod

namespace Millipede.Mod

/-- The well-formedness check of the program of the functions `sel` after the passes holds when
each module checked each of its functions in its view with the frames `fr` of the imports. -/
theorem Run.wf {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out}
    {pss : List Passes} (R : Run T o srcs outs pss) {sel : Passes → List Lin.Fn} {fr : Sig → Nat}
    (hl : Lens srcs pss sel) (hfit : SigsFit srcs outs pss sel fr)
    (hmod : ∀ (m : Nat) (s : Src) (out : Out) (ps : Passes) (j : Nat) (f : Lin.Fn),
      srcs[m]? = some s → outs[m]? = some out → pss[m]? = some ps → (sel ps)[j]? = some f →
      wfFn ((view out.imports.length (stubAt (out.imports.toArray[·]?) fr) (sel ps)).funs.toArray[·]?)
        (out.imports.length + j) f = true) :
    RegAlloc.all2 (fun i fn _ => wfFn ((renumber srcs (pss.map sel)).1[·]?) i fn) 0
      (renumber srcs (pss.map sel)).1 (renumber srcs (pss.map sel)).1 = true := by
  refine glob_all2 R.pss_len hl hl fun m s ps j a b n hs hp hj ha hb hn => ?_
  obtain ⟨out, ho⟩ : ∃ out, outs[m]? = some out :=
    ⟨_, List.getElem?_eq_getElem (by rw [R.hOuts.length]; exact (List.getElem?_eq_some_iff.1 hs).1)⟩
  have M := R.run m s out ps hs ho hp
  have h := wfFn_ren (renumbering := atM srcs m s) n (fun g f hg hf => R.callee hl hfit hs ho hp hj g f hg
    (by simpa only [List.getElem?_toArray] using hf)) (R.callee_lt hs ho) (hmod m s out ps j a hs ho hp ha)
  rw [M.base, atM_own] at h
  exact h

end Millipede.Mod
