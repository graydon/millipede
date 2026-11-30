module

public import Millipede.Object.ModuleSym
public import Millipede.Object.ModuleCost
public import Millipede.Object.ModuleNames

@[expose] public section

/-!
# Selection of the program the modules make together

Each module selects its allocated functions in its view. The program the modules make together
holds the renamed copy of every such function, block after block, and its selection selects each
copy where its module selected the original. This file shows that the selection of that program
succeeds, and that each function and buffer it selects is, after renaming its symbols, one that a
module selected, renamed by the module's own renaming.
-/

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {A : Asm.Arch}

/-- The selection of a list of functions joined from two lists. -/
theorem selFns_append (D : Sel.Selector A) (P : Lin.Prog) :
    ∀ (l1 l2 : List Lin.Fn) (i : Nat), Sel.selFns D P i (l1 ++ l2) = (do
      let (f1, d1) ← Sel.selFns D P i l1
      let (f2, d2) ← Sel.selFns D P (i + l1.length) l2
      pure (f1 ++ f2, d1 ++ d2))
  | [], l2, i => by
    simp only [List.nil_append, Sel.selFns, List.length_nil, Nat.add_zero]
    cases Sel.selFns D P i l2 <;> rfl
  | fn :: l1, l2, i => by
    simp only [List.cons_append, Sel.selFns, List.length_cons]
    rw [selFns_append D P l1 l2 (i + 1)]
    cases Sel.selFn D P i fn with
    | error e => rfl
    | ok r =>
      cases h1 : Sel.selFns D P (i + 1) l1 with
      | error e => simp [bind, Except.bind]
      | ok r1 =>
        simp only [bind, Except.bind, pure, Except.pure]
        rw [show i + 1 + l1.length = i + (l1.length + 1) by omega]
        cases Sel.selFns D P (i + (l1.length + 1)) l2 <;> simp

/-- Selection of the renamed block of a module: when each function the module selects has a renamed
copy that the program selects, the block of copies is selected, and each function and buffer
selected from it is, after renaming by `symRen'`, one the module selected, renamed by `symRen`. -/
theorem selFns_block {D D' : Sel.Selector A} {V P' : Lin.Prog}
    {ren : (String → String) → A.SInstr → A.SInstr} {symRen symRen' : String → String} (at_ : Nat → Nat) :
    ∀ (fs : List Lin.Fn) (ns : List String) (b b' : Nat)
      (sel : List (Asm.Fn A × List (String × List UInt8))), fs.length = ns.length →
      (∀ j fn n r, fs[j]? = some fn → ns[j]? = some n → Sel.selFn D V (b + j) fn = .ok r →
        ∃ r', Sel.selFn D' P' (b' + j) (fn.renN at_ n) = .ok r' ∧ renS ren symRen' r' = renS ren symRen r) →
      (fs.zipIdx b).mapM (fun x => Sel.selFn D V x.2 x.1) = .ok sel →
      ∃ fs' ds', Sel.selFns D' P' b' (renBlock at_ fs ns) = .ok (fs', ds') ∧
        (∀ f ∈ fs', ∃ r ∈ sel, renFn ren symRen' f = renFn ren symRen r.1) ∧
        (∀ d ∈ ds', ∃ r ∈ sel, ∃ e ∈ r.2, (symRen' d.1, d.2) = (symRen e.1, e.2))
  | [], ns, _, _, sel, _, _, h => by
    refine ⟨[], [], ?_, by simp, by simp⟩
    cases ns <;> rfl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | fn :: fs, n :: ns, b, b', sel, hl, H, h => by
    simp only [List.zipIdx_cons, List.mapM_cons] at h
    obtain ⟨r, hr, h⟩ := Link.bind_ok h
    obtain ⟨rs, hrs, h⟩ := Link.bind_ok h
    cases h
    obtain ⟨r', hr', hrr⟩ := H 0 fn n r rfl rfl (by simpa using hr)
    obtain ⟨fs', ds', hsel, hf, hd⟩ := selFns_block at_ fs ns (b + 1) (b' + 1) rs
      (by simpa using hl) (fun j fn n r hf hn h => by
        obtain ⟨r', h1, h2⟩ := H (j + 1) fn n r (by simpa using hf) (by simpa using hn)
          (by rw [← h]; congr 1; omega)
        exact ⟨r', by rw [← h1]; congr 1; omega, h2⟩) hrs
    simp only [renS, Prod.mk.injEq] at hrr
    refine ⟨r'.1 :: fs', r'.2 ++ ds', ?_, fun f hf' => ?_, fun d hd' => ?_⟩
    · simp only [renBlock, List.zip_cons_cons, List.map_cons, Sel.selFns]
      rw [Nat.add_zero] at hr'
      simp only [renBlock] at hsel
      simp [hr', hsel, bind, Except.bind, pure, Except.pure]
    · simp only [List.mem_cons] at hf'
      rcases hf' with rfl | hf'
      · exact ⟨r, List.mem_cons_self, hrr.1⟩
      · obtain ⟨q, hq, he⟩ := hf f hf'
        exact ⟨q, List.mem_cons_of_mem _ hq, he⟩
    · simp only [List.mem_append] at hd'
      rcases hd' with hd' | hd'
      · have : (symRen' d.1, d.2) ∈ r'.2.map fun d => (symRen' d.1, d.2) := List.mem_map_of_mem hd'
        rw [hrr.2] at this
        obtain ⟨e, he, he'⟩ := List.mem_map.1 this
        exact ⟨r, List.mem_cons_self, e, he, he'.symm⟩
      · obtain ⟨q, hq, e, he, he'⟩ := hd d hd'
        exact ⟨q, List.mem_cons_of_mem _ hq, e, he, he'⟩

/-- Selection of a list joined from blocks: when each block is selected at its offset, the list
is selected, and each function and data item selected from it satisfies what its block's do. -/
theorem selFns_flatMap {ι : Type} (D : Sel.Selector A) (P : Lin.Prog) (blk : ι → List Lin.Fn)
    (len : ι → Nat) (Pf : ι → Asm.Fn A → Prop) (Pd : ι → String × List UInt8 → Prop) :
    ∀ (l : List ι) (b : Nat), (∀ x ∈ l, (blk x).length = len x) →
      (∀ k x, l[k]? = some x → ∃ fs ds, Sel.selFns D P (b + offAt len l k) (blk x) = .ok (fs, ds) ∧
        (∀ f ∈ fs, Pf x f) ∧ ∀ d ∈ ds, Pd x d) →
      ∃ fs ds, Sel.selFns D P b (l.flatMap blk) = .ok (fs, ds) ∧
        (∀ f ∈ fs, ∃ x ∈ l, Pf x f) ∧ ∀ d ∈ ds, ∃ x ∈ l, Pd x d
  | [], _, _, _ => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l, b, hl, H => by
    obtain ⟨fs1, ds1, h1, hf1, hd1⟩ := H 0 x rfl
    obtain ⟨fs2, ds2, h2, hf2, hd2⟩ := selFns_flatMap D P blk len Pf Pd l (b + len x)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (fun k y hy => by
        obtain ⟨fs, ds, h, hf, hd⟩ := H (k + 1) y (by simpa using hy)
        rw [offAt_cons_succ, ← Nat.add_assoc] at h
        exact ⟨fs, ds, h, hf, hd⟩)
    rw [offAt_zero, Nat.add_zero] at h1
    refine ⟨fs1 ++ fs2, ds1 ++ ds2, ?_, fun f hf => ?_, fun d hd => ?_⟩
    · rw [List.flatMap_cons, selFns_append, h1, hl x List.mem_cons_self]
      simp [bind, Except.bind, h2, pure, Except.pure]
    · rcases List.mem_append.1 hf with hf | hf
      · exact ⟨x, List.mem_cons_self, hf1 f hf⟩
      · obtain ⟨y, hy, h⟩ := hf2 f hf; exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rcases List.mem_append.1 hd with hd | hd
      · exact ⟨x, List.mem_cons_self, hd1 d hd⟩
      · obtain ⟨y, hy, h⟩ := hd2 d hd; exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-! ## What a module's emit ran -/

/-- The selector a module's emit selects with, for the view after allocation. -/
abbrev selOf (T : Tgt) (out : Out) (ps : Passes) : Sel.Selector T.arch :=
  T.selFast (some ps.lv) (viewP out ps) (Sel.ticksOf (viewP out ps)) (viewP out ps).funs.toArray
    (viewP out ps).frames (viewP out ps).retLens

/-- The renaming of a module's object. -/
abbrev fwdOf (s : Src) (out : Out) : String → String :=
  fwdName s.name out.imports.length (out.imports.map (·.name) ++ out.exports.map (·.name)).toArray

/-- What the emit of a module ran: the selection of its functions in its view, the assembly and
renaming of the part of each selected function and of the part of the buffers and data region,
and the names of each function's callees. -/
theorem ModRun.emit_inv {T : Tgt} {o : Compile.Options} {s : Src} {out : Out} {ps : Passes}
    (M : ModRun T o s out ps) : ∃ sel,
      (ps.p.zipIdx out.imports.length).mapM (fun x => Sel.selFn (selOf T out ps) (viewP out ps) x.2 x.1)
        = .ok sel ∧
      sel.mapM (fun r => asmPart T s.name (fwdOf s out)
        { funs := [r.1], data := [], main := 0, bss := [] }) = .ok out.fobjs ∧
      asmPart T s.name (fwdOf s out) (dataPart (sel.flatMap (·.2))) = .ok out.dobj ∧
      (out.calls = ps.p.map fun fn => (callees fn).map fun g =>
        (out.imports.map (·.name) ++ out.exports.map (·.name)).toArray[g]?.getD "") ∧
      T.argsOk ps.lv out.imports.length ps.p = true := by
  have h := M.emit
  unfold emit at h
  obtain ⟨sel, hsel, h⟩ := Link.bind_ok h
  refine ⟨sel, ?_⟩
  have tail : ∀ {c : Prop} [Decidable c] {jp : Unit → Except String ((List Obj × Obj) × List (List String))}
      {e : String} {r}, (if c then jp () else (do let u ← (throw e : Except String Unit); jp u)) = .ok r →
      c ∧ jp () = .ok r := by
    intro c _ jp e r h; split at h
    · exact ⟨‹_›, h⟩
    · cases h
  have h1 := (tail h).2
  have h2 : ∀ {b : Bool} {c : Prop} [Decidable c]
      {jp : Unit → Except String ((List Obj × Obj) × List (List String))}
      {e : String} {r}, (if b = true then
        (if c then jp () else (do let u ← (throw e : Except String Unit); jp u)) else jp ()) = .ok r →
      jp () = .ok r := by
    intro b c _ jp e r h; split at h
    · exact (tail h).2
    · exact h
  obtain ⟨hargs, h1'⟩ := tail (h2 h1)
  obtain ⟨fobjs, hf, h3⟩ := Link.bind_ok h1'
  obtain ⟨dobj, hd, h4⟩ := Link.bind_ok h3
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨⟨rfl, rfl⟩, h5⟩ := h4
  exact ⟨hsel, hf, hd, h5.symm, hargs⟩

/-- Renaming by a map that `renameOk` checks is one to one on the names of the object. -/
theorem renameOk_inj {f g : String → String} {o : Obj} (h : renameOk f g o = true) :
    ∀ a ∈ o.names, ∀ b ∈ o.names, f a = f b → a = b := by
  simp only [renameOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have hb : ∀ n ∈ o.names, g (f n) = n := by
    intro n hn
    simp only [Obj.names, List.mem_append, List.mem_map] at hn
    rcases hn with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact h.1 x hx
    · exact h.2 x hx
  intro a ha b hb' he
  rw [← hb a ha, ← hb b hb', he]

/-! ## The names of the linked program -/

/-- The module of `srcs` that holds function `G` of the program the modules make together, and
the number of the function in the module. -/
def locate : List Src → Nat → Option (Src × Nat)
  | [], _ => none
  | s :: ss, G => if G < s.len then some (s, G) else locate ss (G - s.len)

theorem locate_get : ∀ (srcs : List Src) (m : Nat) (s : Src) (j : Nat), srcs[m]? = some s →
    j < s.len → locate srcs (offAt Src.len srcs m + j) = some (s, j)
  | [], _, _, _, h, _ => by simp at h
  | s' :: ss, 0, s, j, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [locate, offAt_zero, hj]
  | s' :: ss, m + 1, s, j, h, hj => by
    rw [offAt_cons_succ]
    simp only [locate, show ¬ s'.len + offAt Src.len ss m + j < s'.len by omega, ↓reduceIte]
    rw [show s'.len + offAt Src.len ss m + j - s'.len = offAt Src.len ss m + j by
      omega]
    exact locate_get ss m s j (by simpa using h) hj

/-- The renaming of the selected program the modules make together into the names of the linked
objects: function `G` gets the name of the `G`-th export of the modules, and the buffer of the
extern call at position `pc` of function `j` of module `s` the name `s$d<j>_<pc>`. -/
def globName (srcs : List Src) (outs : List Out) (str : String) : String :=
  match fnNum? str with
  | some G => ((outs.flatMap (·.exports))[G]?.map (·.name)).getD str
  | none =>
    match dataNum? str with
    | some (G, pc) =>
      match locate srcs G with
      | some (s, j) => s!"{s.name}$d{j}_{pc}"
      | none => str
    | none => str

theorem globName_fnSym {srcs : List Src} {outs : List Out} {G : Nat} {sg : Sig}
    (h : (outs.flatMap (·.exports))[G]? = some sg) : globName srcs outs (Sel.fnSym G) = sg.name := by
  simp [globName, h]

@[simp] theorem globName_memSym (srcs : List Src) (outs : List Out) :
    globName srcs outs Sel.memSym = Sel.memSym := by
  simp [globName]

section
variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- A callee of a module's function, renamed into the program, gets the name that the module's
object gives the callee. -/
theorem Run.fwd_callee (R : Run T o srcs outs pss) {m : Nat} {s : Src} {out : Out} {ps : Passes}
    (hs : srcs[m]? = some s) (ho : outs[m]? = some out) (hp : pss[m]? = some ps) {g : Nat}
    (hg : g < out.imports.length + s.len) :
    globName srcs outs (Sel.fnSym (atM srcs m s g)) = fwdOf s out (Sel.fnSym g) := by
  have M := R.run m s out ps hs ho hp
  have hl := R.hOuts.len hs ho
  rw [fwdOf, fwdName_fnSym (by simp; omega)]
  simp only [List.getElem_toArray]
  by_cases hb : g < out.imports.length
  · rw [List.getElem_append_left (by simpa using hb)]
    obtain ⟨-, h⟩ := R.imports m s out g out.imports[g] hs ho (List.getElem?_eq_getElem hb)
    rw [globName_fnSym h]; simp
  · rw [List.getElem_append_right (by simp; omega)]
    rw [atM_ge (by rw [← M.base]; omega), ← M.base]
    rw [globName_fnSym (R.hOuts.sig ho (List.getElem?_eq_getElem (by simp at hb ⊢; omega)))]
    simp

/-- The buffer of a module's function, renamed into the program, gets the name that the module's
object gives it. -/
theorem fwd_data {m : Nat} {s : Src} (out : Out) (hs : srcs[m]? = some s) {j : Nat} (hj : j < s.len) (pc : Nat) :
    globName srcs outs (Sel.dataSym (offAt Src.len srcs m + j) pc) =
      fwdOf s out (Sel.dataSym (out.imports.length + j) pc) := by
  rw [fwdOf, fwdName_dataSym]
  simp [globName, locate_get srcs m s j hs hj]

end

/-! ## The selection of each module's block -/

section
variable {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-- On x64, the block of a module's allocated functions in the program the modules make together
is selected, and each function and buffer selected from it is, after renaming into the names of
the linked program, one that the module selected, renamed by the module's renaming. -/
theorem Run.x64_block (R : Run (x64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main < (funsP srcs pss).length) {m : Nat} {s : Src} {out : Out} {ps : Passes}
    (hs : srcs[m]? = some s) (ho : outs[m]? = some out) (hp : pss[m]? = some ps)
    {sel : List (Asm.Fn X64.arch × List (String × List UInt8))}
    (hsel : (ps.p.zipIdx out.imports.length).mapM
      (fun x => Sel.selFn (selOf (x64Tgt o) out ps) (viewP out ps) x.2 x.1) = .ok sel) :
    ∃ fs ds, Sel.selFns (X64.selector (Compile.x64K o) (Compile.x64C o) o.selX64
        (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) (P := { Q0 with funs := funsP srcs pss })) { Q0 with funs := funsP srcs pss }
        (offAt Src.len srcs m) (renBlock (atM srcs m s) ps.p (s.lin.map (·.name))) = .ok (fs, ds) ∧
      (∀ f ∈ fs, ∃ r ∈ sel, renFn X64.SI.ren (globName srcs outs) f =
        renFn X64.SI.ren (fwdOf s out) r.1) ∧
      (∀ d ∈ ds, ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2)) := by
  obtain ⟨out', ho', M, F⟩ := R.ps_at hs hp
  rw [ho] at ho'; cases ho'
  rw [R.live_of Q0 hmain]
  refine selFns_block (atM srcs m s) ps.p (s.lin.map (·.name)) out.imports.length
    (offAt Src.len srcs m) sel (by simpa [Src.len] using F.lengths.2.2.1) (fun j fn n r hf hn h => ?_) hsel
  have hj : j < s.len := by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths.2.2.1; simp only [Src.len]; omega
  have H := R.callAgree Q0 hs ho hp hf
  have hw := F.wf_p hf
  refine selFn_ren n (fun pc x hx => ?_) ?_ rfl ?_ h
  · refine x64_selInstr_ren _ _ _ H n hx pc (fun g a d hc => ?_) ?_ (fun _ => by simp)
    · exact R.fwd_callee hs ho hp (by have := wfFn_call hw hc; omega)
    · exact fwd_data out hs hj pc
  · simp only [X64.selector, selOf, x64Tgt, H.abiSaveList_eq, abiW_renN]
    split <;> split <;> simp_all [X64.calls, X64.abiEntry, X64.SI.ren, Lin.Fn.renN]
  · rw [← atM_own srcs m s j, ← M.base]
    exact R.fwd_callee hs ho hp (by omega)

theorem a64_entry_ren (f g : String → String) (l : List A64.Instr) :
    (A64.ops l).map (Asm.WSI.ren f) = (A64.ops l).map (Asm.WSI.ren g) := by
  simp

/-- No allocated function of the modules is far on arm64. -/
theorem Run.a64_far (R : Run (a64Tgt o) o srcs outs pss) (Q0 : Lin.Prog) :
    A64.farProg { Q0 with funs := funsP srcs pss } = false := by
  simp only [A64.farProg, List.any_eq_false, decide_eq_true_eq, Nat.not_lt]
  exact fun f hf => R.frame_le hf

/-- On arm64, the block of a module's allocated functions in the program the modules make together
is selected, and each function and buffer selected from it is, after renaming into the names of
the linked program, one that the module selected, renamed by the module's renaming. -/
theorem Run.a64_block (R : Run (a64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main < (funsP srcs pss).length) {m : Nat} {s : Src} {out : Out} {ps : Passes}
    (hs : srcs[m]? = some s) (ho : outs[m]? = some out) (hp : pss[m]? = some ps)
    {sel : List (Asm.Fn A64.arch × List (String × List UInt8))}
    (hsel : (ps.p.zipIdx out.imports.length).mapM
      (fun x => Sel.selFn (selOf (a64Tgt o) out ps) (viewP out ps) x.2 x.1) = .ok sel) :
    ∃ fs ds, Sel.selFns (RegAlloc.A64Reg.selector (Compile.a64K o) (Compile.a64C o) o.selA64
        (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) {} (Sel.fnSym Q0.main)
        { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss }
        (offAt Src.len srcs m) (renBlock (atM srcs m s) ps.p (s.lin.map (·.name))) = .ok (fs, ds) ∧
      (∀ f ∈ fs, ∃ r ∈ sel, renFn Asm.WSI.ren (globName srcs outs) f =
        renFn Asm.WSI.ren (fwdOf s out) r.1) ∧
      (∀ d ∈ ds, ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2)) := by
  obtain ⟨out', ho', M, F⟩ := R.ps_at hs hp
  rw [ho] at ho'; cases ho'
  rw [R.live_of Q0 hmain]
  refine selFns_block (atM srcs m s) ps.p (s.lin.map (·.name)) out.imports.length
    (offAt Src.len srcs m) sel (by simpa [Src.len] using F.lengths.2.2.1) (fun j fn n r hf hn h => ?_) hsel
  have hj : j < s.len := by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths.2.2.1; simp only [Src.len]; omega
  have H := R.callAgree Q0 hs ho hp hf
  have hw := F.wf_p hf
  refine selFn_ren n (fun pc x hx => ?_) ?_ rfl ?_ h
  · refine a64_selInstr_ren _ _ _ H (R.a64_far Q0) n hx pc (fun g a d hc => ?_) ?_ (by simp)
    · exact R.fwd_callee hs ho hp (by have := wfFn_call hw hc; omega)
    · exact fwd_data out hs hj pc
  · simp only [RegAlloc.A64Reg.selector, selOf, a64Tgt, H.abiSaveList_eq, RegAlloc.A64Reg.abiEntry,
      leafRa_renN]
    exact a64_entry_ren _ _ _
  · rw [← atM_own srcs m s j, ← M.base]
    exact R.fwd_callee hs ho hp (by omega)

/-! ## The selection of the program -/

/-- Module `m` of `srcs` is `s`, compiled to `out` with the passes `ps`, and its emit selected
`sel`. -/
def ModSel (T : Tgt) (srcs : List Src) (outs : List Out) (pss : List Passes) (m : Nat) (s : Src)
    (out : Out) (ps : Passes) (sel : List (Asm.Fn T.arch × List (String × List UInt8))) : Prop :=
  srcs[m]? = some s ∧ outs[m]? = some out ∧ pss[m]? = some ps ∧
    (ps.p.zipIdx out.imports.length).mapM
      (fun x => Sel.selFn (selOf T out ps) (viewP out ps) x.2 x.1) = .ok sel

/-- The allocated program the modules make together is selected when each module's block is, and
each function and buffer selected from it is, after renaming into the names of the linked
program, one that a module selected, renamed by the module's renaming. -/
theorem Run.selFns_all {T : Tgt} (R : Run T o srcs outs pss) (Q0 : Lin.Prog)
    (D' : Sel.Selector T.arch) (ren : (String → String) → T.arch.SInstr → T.arch.SInstr)
    (hblk : ∀ m s out ps sel, ModSel T srcs outs pss m s out ps sel →
      ∃ fs ds, Sel.selFns D' { Q0 with funs := funsP srcs pss } (offAt Src.len srcs m)
          (renBlock (atM srcs m s) ps.p (s.lin.map (·.name))) = .ok (fs, ds) ∧
        (∀ f ∈ fs, ∃ r ∈ sel, renFn ren (globName srcs outs) f = renFn ren (fwdOf s out) r.1) ∧
        (∀ d ∈ ds, ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2))) :
    ∃ fs ds, Sel.selFns D' { Q0 with funs := funsP srcs pss } 0 (funsP srcs pss) = .ok (fs, ds) ∧
      (∀ f ∈ fs, ∃ m s out ps sel, ModSel T srcs outs pss m s out ps sel ∧
        ∃ r ∈ sel, renFn ren (globName srcs outs) f = renFn ren (fwdOf s out) r.1) ∧
      (∀ d ∈ ds, ∃ m s out ps sel, ModSel T srcs outs pss m s out ps sel ∧
        ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2)) := by
  have hper : ∀ k x, (modL srcs pss)[k]? = some x → ∃ fs ds, Sel.selFns D' { Q0 with funs := funsP srcs pss }
      (0 + offAt (fun x : (Src × Passes) × (Nat × (Nat → Nat)) => x.1.1.len) (modL srcs pss) k)
      (renBlock x.2.2 x.1.2.p (x.1.1.lin.map (·.name))) = .ok (fs, ds) ∧
      (∀ f ∈ fs, ∃ m out sel, ModSel T srcs outs pss m x.1.1 out x.1.2 sel ∧
        ∃ r ∈ sel, renFn ren (globName srcs outs) f = renFn ren (fwdOf x.1.1 out) r.1) ∧
      (∀ d ∈ ds, ∃ m out sel, ModSel T srcs outs pss m x.1.1 out x.1.2 sel ∧
        ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf x.1.1 out e.1, e.2)) := by
    intro k x hx
    have hk : k < srcs.length := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      simpa [modL, layout_length, R.pss_len] using this
    obtain ⟨s, hs⟩ : ∃ s, srcs[k]? = some s := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨ps, hp⟩ : ∃ ps, pss[k]? = some ps := ⟨_, List.getElem?_eq_getElem (by rw [R.pss_len]; exact hk)⟩
    rw [modL_get hs hp] at hx
    cases hx
    obtain ⟨out, ho, M, -⟩ := R.ps_at hs hp
    obtain ⟨sel, hsel, -, -, -⟩ := M.emit_inv
    obtain ⟨fs, ds, h, hf, hd⟩ := hblk k s out ps sel ⟨hs, ho, hp, hsel⟩
    refine ⟨fs, ds, by rw [Nat.zero_add, modL_off R.pss_len]; exact h, fun f hf' => ?_, fun d hd' => ?_⟩
    · exact ⟨k, out, sel, ⟨hs, ho, hp, hsel⟩, hf f hf'⟩
    · exact ⟨k, out, sel, ⟨hs, ho, hp, hsel⟩, hd d hd'⟩
  obtain ⟨fs, ds, h, hf, hd⟩ := selFns_flatMap D' { Q0 with funs := funsP srcs pss }
    (fun x : (Src × Passes) × (Nat × (Nat → Nat)) => renBlock x.2.2 x.1.2.p (x.1.1.lin.map (·.name)))
    (fun x => x.1.1.len)
    (fun x f => ∃ m out sel, ModSel T srcs outs pss m x.1.1 out x.1.2 sel ∧
      ∃ r ∈ sel, renFn ren (globName srcs outs) f = renFn ren (fwdOf x.1.1 out) r.1)
    (fun x d => ∃ m out sel, ModSel T srcs outs pss m x.1.1 out x.1.2 sel ∧
      ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf x.1.1 out e.1, e.2))
    (modL srcs pss) 0 (fun x hx => lens_block R.lens_p hx) hper
  refine ⟨fs, ds, (congrArg (Sel.selFns D' _ 0) (renumber_fst srcs pss (·.p))).trans h,
    fun f hf' => ?_, fun d hd' => ?_⟩
  · obtain ⟨x, -, m, out, sel, hm, hr⟩ := hf f hf'
    exact ⟨m, _, out, _, sel, hm, hr⟩
  · obtain ⟨x, -, m, out, sel, hm, hr⟩ := hd d hd'
    exact ⟨m, _, out, _, sel, hm, hr⟩


theorem argsFn_of {k c base : Nat} {lv : LiveSets} {p : List Lin.Fn}
    (h : (p.zipIdx base).all (fun x => argsFn k c lv x.2 x.1) = true) {j : Nat} {fn : Lin.Fn}
    (hj : p[j]? = some fn) : argsFn k c lv (base + j) fn = true := by
  rw [List.all_eq_true] at h
  exact h (fn, base + j) (List.mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simpa using hj⟩)

/-- Under the standard convention, the allocated program the modules make together passes the
check of the convention's arguments, because each module checks it on its own functions. -/
theorem Run.entryArgs (R : Run T o srcs outs pss)
    (hT : ∀ lv base p, T.argsOk lv base p = true →
      (p.zipIdx base).all (fun x => argsFn T.k T.c lv x.2 x.1) = true) (Q0 : Lin.Prog) :
    (RegAlloc.Live.entryIn T.k T.c (some (liveP srcs pss)) &&
      RegAlloc.Live.argsOk (some (liveP srcs pss)) { Q0 with funs := funsP srcs pss }) = true := by
  have hmod : ∀ {G : Nat} {f : Lin.Fn}, (funsP srcs pss)[G]? = some f → ∃ m s out ps j fp n,
      srcs[m]? = some s ∧ outs[m]? = some out ∧ pss[m]? = some ps ∧ G = offAt Src.len srcs m + j ∧
      ps.p[j]? = some fp ∧ f = fp.renN (atM srcs m s) n ∧
      argsFn T.k T.c ps.lv (out.imports.length + j) fp = true := by
    intro G f hf
    obtain ⟨m, s, ps, j, hs, hp, -, rfl, hb⟩ := glob_inv R.pss_len R.lens_p hf
    rw [renBlock_get] at hb
    obtain ⟨fp, hfp, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨out, ho, M, -⟩ := R.ps_at hs hp
    obtain ⟨-, -, -, -, -, hargs⟩ := M.emit_inv
    exact ⟨m, s, out, ps, j, fp, n, hs, ho, hp, rfl, hfp, rfl, argsFn_of (hT _ _ _ hargs) hfp⟩
  simp only [RegAlloc.Live.entryIn, RegAlloc.Live.argsOk, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp only [RegAlloc.Live.entryOk, Array.all_eq_true]
    intro G hG
    have hG' : G < (funsP srcs pss).length := by simpa [liveP, liveOwn_size] using hG
    obtain ⟨m, s, out, ps, j, fp, n, hs, ho, hp, rfl, hfp, -, hA⟩ :=
      hmod (List.getElem?_eq_getElem hG')
    have e := (R.callAgree Q0 hs ho hp hfp).row 0
    simp only [RegAlloc.liveAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hG,
      Option.getD_some] at e
    rw [Array.getD_eq_getD_getElem?, e]
    simp only [argsFn, Bool.and_eq_true, RegAlloc.liveAt, Array.getD_eq_getD_getElem?] at hA
    exact hA.1
  · simp only [List.all_eq_true]
    intro f hf ins hins
    obtain ⟨G, hG⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨m, s, out, ps, j, fp, n, hs, ho, hp, rfl, hfp, rfl, hA⟩ := hmod hG
    have H := R.callAgree Q0 hs ho hp hfp
    simp only [Lin.Fn.renN, List.mem_map] at hins
    obtain ⟨x, hx, rfl⟩ := hins
    simp only [argsFn, Bool.and_eq_true, List.all_eq_true] at hA
    have := hA.2 x hx
    cases x with
    | call g a d => simpa [Lin.Instr.ren, (H.callee g a d hx).2] using this
    | _ => rfl

theorem Run.x64_abiArgs (R : Run (x64Tgt o) o srcs outs pss) (ha : o.abi = true) (Q0 : Lin.Prog) :
    X64.abiArgs (Compile.x64K o) (Compile.x64C o) (some (liveP srcs pss))
      { Q0 with funs := funsP srcs pss } = true :=
  R.entryArgs (fun _ _ _ h => by simpa [x64Tgt, ha] using h) Q0

theorem Run.a64_abiArgs (R : Run (a64Tgt o) o srcs outs pss) (ha : o.abi = true) (Q0 : Lin.Prog) :
    RegAlloc.A64Reg.abiArgs (Compile.a64K o) (Compile.a64C o) (some (liveP srcs pss))
      { Q0 with funs := funsP srcs pss } = true :=
  R.entryArgs (fun _ _ _ h => by simpa [a64Tgt, ha] using h) Q0

/-- On x64, the allocated program the modules make together is selected, and each function and
buffer of the selected program is, after renaming into the names of the linked program, one that
a module selected, renamed by the module's renaming. -/
theorem Run.x64_select (R : Run (x64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main < (funsP srcs pss).length) :
    ∃ A, X64.select (Compile.x64K o) (Compile.x64C o) { Q0 with funs := funsP srcs pss } o.selX64 = .ok A ∧
      A.main = Q0.main ∧ A.bss = [(Sel.memSym, Q0.mem)] ∧
      (∀ f ∈ A.funs, ∃ m s out ps sel, ModSel (x64Tgt o) srcs outs pss m s out ps sel ∧
        ∃ r ∈ sel, renFn X64.SI.ren (globName srcs outs) f = renFn X64.SI.ren (fwdOf s out) r.1) ∧
      (∀ d ∈ A.data, ∃ m s out ps sel, ModSel (x64Tgt o) srcs outs pss m s out ps sel ∧
        ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2)) := by
  obtain ⟨s0, hs0⟩ : ∃ s, srcs[0]? = some s := by
    cases srcs with
    | nil => simp [funsP, renumber, layout] at hmain
    | cons s _ => exact ⟨s, rfl⟩
  obtain ⟨out0, ps0, -, -, M, -⟩ := R.at hs0
  have hg := M.guard
  obtain ⟨fs, ds, h, hf, hd⟩ := R.selFns_all Q0 _ X64.SI.ren fun m s out ps sel hm =>
    R.x64_block Q0 hmain hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  refine ⟨{ funs := fs, data := ds, main := Q0.main, bss := [(Sel.memSym, Q0.mem)] }, ?_, rfl, rfl,
    hf, hd⟩
  have hg' : ¬(o.sel.memBase = true ∧ X64.maxK ≤ Compile.x64K o) := by
    simp only [x64Tgt, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hg
    rcases hg with hg | hg <;> simp [hg]
  have hcl : Compile.x64C o = 0 ∨ RegAlloc.Live.clobOk (X64.cls (Compile.x64K o) (Compile.x64C o)).across
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss } = true := by
    by_cases hc : Compile.x64C o = 0
    · exact Or.inl hc
    · rw [R.live_of Q0 hmain]; exact Or.inr (R.clob hc (x64_across_ren o) Q0)
  have hsel : Sel.select (X64.selector (Compile.x64K o) (Compile.x64C o) o.selX64
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) (P := { Q0 with funs := funsP srcs pss }))
      { Q0 with funs := funsP srcs pss } =
      .ok { funs := fs, data := ds, main := Q0.main, bss := [(Sel.memSym, Q0.mem)] } := by
    simp only [Sel.select, hmain, ↓reduceIte]; erw [h]
    simp [bind, Except.bind, pure, Except.pure, X64.selector]; erw [List.append_nil]
  have hab : ¬(o.selX64.abi = true ∧ X64.abiArgs (Compile.x64K o) (Compile.x64C o)
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss } = false) := by
    rintro ⟨h1, h2⟩
    simp only [Compile.Options.selX64] at h1
    rw [R.live_of Q0 hmain, R.x64_abiArgs h1] at h2
    cases h2
  have hg'' : ¬(o.selX64.memBase = true ∧ X64.maxK ≤ Compile.x64K o) := hg'
  have hcode : ¬((funsP srcs pss).any (·.code.isEmpty) = true) := by
    simp only [List.any_eq_true, List.isEmpty_iff, not_exists, not_and]
    intro fn hfn
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
    exact R.code_p hg
  simp only [X64.select, hg'', hab, hcl, hcode, ↓reduceIte]
  exact hsel

/-- On arm64, the allocated program the modules make together is selected, and each function and
buffer of the selected program is, after renaming into the names of the linked program, one that
a module selected, renamed by the module's renaming. -/
theorem Run.a64_select (R : Run (a64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main < (funsP srcs pss).length) :
    ∃ A, RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) { Q0 with funs := funsP srcs pss }
        o.selA64 = .ok A ∧
      A.main = Q0.main ∧ A.bss = [(Sel.memSym, Q0.mem)] ∧
      (∀ f ∈ A.funs, ∃ m s out ps sel, ModSel (a64Tgt o) srcs outs pss m s out ps sel ∧
        ∃ r ∈ sel, renFn Asm.WSI.ren (globName srcs outs) f = renFn Asm.WSI.ren (fwdOf s out) r.1) ∧
      (∀ d ∈ A.data, ∃ m s out ps sel, ModSel (a64Tgt o) srcs outs pss m s out ps sel ∧
        ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2)) := by
  obtain ⟨fs, ds, h, hf, hd⟩ := R.selFns_all Q0 _ Asm.WSI.ren fun m s out ps sel hm =>
    R.a64_block Q0 hmain hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  refine ⟨{ funs := fs, data := ds, main := Q0.main, bss := [(Sel.memSym, Q0.mem)] }, ?_, rfl, rfl,
    hf, hd⟩
  have hcl : Compile.a64C o = 0 ∨ RegAlloc.Live.clobOk
      (RegAlloc.A64Reg.cls (Compile.a64K o) (Compile.a64C o)).across
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss } = true := by
    by_cases hc : Compile.a64C o = 0
    · exact Or.inl hc
    · rw [R.live_of Q0 hmain]; exact Or.inr (R.clob hc (a64_across_ren o) Q0)
  have hsel : Sel.select (RegAlloc.A64Reg.selector (Compile.a64K o) (Compile.a64C o) o.selA64
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) {} (Sel.fnSym Q0.main)
      { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss } =
      .ok { funs := fs, data := ds, main := Q0.main, bss := [(Sel.memSym, Q0.mem)] } := by
    simp only [Sel.select, hmain, ↓reduceIte]; erw [h]
    simp [bind, Except.bind, pure, Except.pure, RegAlloc.A64Reg.selector]; erw [List.append_nil]
  have hab : ¬(o.selA64.abi = true ∧ RegAlloc.A64Reg.abiArgs (Compile.a64K o) (Compile.a64C o)
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss } = false) := by
    rintro ⟨h1, h2⟩
    simp only [Compile.Options.selA64] at h1
    rw [R.live_of Q0 hmain, R.a64_abiArgs h1] at h2
    cases h2
  simp only [RegAlloc.A64Reg.select, hab, hcl, ↓reduceIte]
  exact hsel

end

end Millipede.Mod
