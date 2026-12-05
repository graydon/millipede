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

/-! ## What a module's emit ran -/

/-- The selector a module's emit selects with, for the view after allocation. -/
abbrev selOf (T : Tgt) (out : Out) (ps : Passes) : Sel.Selector T.arch :=
  T.selFast (some ps.lv) (viewP out ps) (Sel.ticksOf (viewP out ps)) (viewP out ps).funs.toArray
    (viewP out ps).frames (viewP out ps).retLens

/-- The renaming of a module's object. -/
abbrev fwdOf (s : Src) (out : Out) : String → String :=
  fwdName s.name out.imports.length (out.imports.map (·.name) ++ out.exports.map (·.name)).toArray

/-- What the emit of a module ran: the selection of its functions in its view, the assembly and
renaming of the part of each selected function and of the part of the buffers,
and the names of each function's callees. -/
theorem ModRunC.emit_inv {T : Tgt} {o : Compile.Options} {cOk : List Lin.Fn → Bool} {s : Src}
    {out : Out} {ps : Passes} (M : ModRunC T o cOk s out ps) : ∃ sel,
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

section
variable {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

end

/-! ## The selection of each module's block -/

section
variable {o : Compile.Options} {srcs : List Src} {outs : List Out} {pss : List Passes}

/-! ## The selection of the program -/

/-- Module `m` of `srcs` is `s`, compiled to `out` with the passes `ps`, and its emit selected
`sel`. -/
def ModSel (T : Tgt) (srcs : List Src) (outs : List Out) (pss : List Passes) (m : Nat) (s : Src)
    (out : Out) (ps : Passes) (sel : List (Asm.Fn T.arch × List (String × List UInt8))) : Prop :=
  srcs[m]? = some s ∧ outs[m]? = some out ∧ pss[m]? = some ps ∧
    (ps.p.zipIdx out.imports.length).mapM
      (fun x => Sel.selFn (selOf T out ps) (viewP out ps) x.2 x.1) = .ok sel

theorem argsFn_of {k c base : Nat} {lv : LiveSets} {p : List Lin.Fn}
    (h : (p.zipIdx base).all (fun x => argsFn k c lv x.2 x.1) = true) {j : Nat} {fn : Lin.Fn}
    (hj : p[j]? = some fn) : argsFn k c lv (base + j) fn = true := by
  rw [List.all_eq_true] at h
  exact h (fn, base + j) (List.mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simpa using hj⟩)

end

end Millipede.Mod
