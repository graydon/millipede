module

public import Millipede.Link.ModuleView
public import Millipede.Object.ModuleInit

@[expose] public section

/-!
# The selected program of a module's view, loaded where the module's code is

The proofs about a module run the selected program of the module's view, in which each import is a
stub with no code and every symbol has the name the selector gave it. The module's code is that
program without the stubs, with its symbols renamed into the names of the module's objects. This
module shows that the selected program of the view is loaded wherever the module's code is: each
own function's symbol is assigned what its renamed symbol is assigned, each stub's symbol the
address of its import, and the data region's symbol any address, because no own function names the
data region.

A function compiled on its own reaches the data region only through its region-base argument, so
the module's own code contains no `base` instruction, which is the only instruction whose selected
code names the data region's symbol.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- No own function of compiled module `P` reads the address of the data region with a `base`
instruction. -/
def Part.NoBase (P : Part) : Prop :=
  ∀ (j : Nat) (fn : Lin.Fn) (x : Nat), P.passes.p[j]? = some fn → Lin.Instr.base x ∉ fn.code

/-- The renaming that moves the data region's symbol to a name no selection gives and keeps every
other symbol. -/
def memAway (s : String) : String := if s = Sel.memSym then "mp_mem'" else s

theorem fnSym_ne_memSym (g : Nat) : Sel.fnSym g ≠ Sel.memSym := fun h => by
  have := fnNum?_fnSym g
  rw [h, fnNum?_memSym] at this
  cases this

theorem dataSym_ne_memSym (i pc : Nat) : Sel.dataSym i pc ≠ Sel.memSym := fun h => by
  have := dataNum?_dataSym i pc
  rw [h, dataNum?_memSym] at this
  cases this

theorem memAway_of_ne {s : String} (h : s ≠ Sel.memSym) : memAway s = s := by
  simp [memAway, h]

/-- `memAway` keeps exactly the symbols other than the data region's. -/
theorem memAway_eq_iff (s : String) : memAway s = s ↔ s ≠ Sel.memSym := by
  by_cases h : s = Sel.memSym
  · subst h; simp [memAway, Sel.memSym]
  · simp [memAway, h]

theorem renN_id (fn : Lin.Fn) : fn.renN id fn.name = fn := by
  have : Lin.Instr.ren id = id := funext fun x => by cases x <;> rfl
  cases fn
  simp [Lin.Fn.renN, this]

/-- An element of a list that a map leaves unchanged is unchanged by the map. -/
theorem map_self_mem {α : Type} {f : α → α} {l : List α} (h : l.map f = l) {a : α} (ha : a ∈ l) :
    f a = a := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  have := congrArg (·[i]?) h
  simpa [hi] using this

/-- Each own function of a compiled module with no `base` instruction selects to code and buffers
that name no data region: renaming the data region's symbol leaves them unchanged. -/
theorem Part.sel_memAway {P : Part} (hs : P.Selected) (hnb : P.NoBase) {r : SelFn} (hr : r ∈ P.sel) :
    renS X64.SI.ren memAway r = r := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨x, hx, hf⟩ := mapM_ok_get hs j r hj
  simp only [List.getElem?_zipIdx, Option.map_eq_some_iff] at hx
  obtain ⟨fn, hfn, rfl⟩ := hx
  simp only at hf
  have hv : (viewP P.out P.passes).funs[P.base + j]? = some fn := by rw [viewP_own]; exact hfn
  have H : CallAgree (viewP P.out P.passes) (viewP P.out P.passes) P.passes.lv P.passes.lv (P.base + j) (P.base + j)
      id fn := ⟨hv, by simp [Sel.calleeFrame, hv], fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨r', hr', he⟩ := selFn_ren (D := selOf (x64Tgt P.o) P.out P.passes)
    (D' := selOf (x64Tgt P.o) P.out P.passes) (V := viewP P.out P.passes) (P' := viewP P.out P.passes)
    (renumbering := id) (symRen := memAway) (symRen' := id) (ren := X64.SI.ren) fn.name
    (fun pc y hy => by
      rw [renN_id, show y.ren id = y by cases y <;> rfl]
      have := x64_selInstr_ren P.k (Compile.x64C P.o) P.o.selX64 H fn.name hy pc
        (symRen := memAway) (symRen' := id)
        (fun g a d _ => (memAway_of_ne (fnSym_ne_memSym g)).symm)
        (memAway_of_ne (dataSym_ne_memSym _ _)).symm
        (fun ⟨z, hz⟩ => absurd (hz ▸ hy) (hnb j fn z hfn))
      rw [renN_id, show y.ren id = y by cases y <;> rfl,
        ← Millipede.X64.selInstrArr_eq _ _ _ _ hv] at this
      exact this)
    (by
      rw [renN_id]
      simp only [X64.selector, selOf, x64Tgt]
      split <;> (try split) <;> simp_all [X64.calls, X64.abiEntry, X64.SI.ren])
    (by rw [renN_id]) (memAway_of_ne (fnSym_ne_memSym _)).symm hf
  rw [renN_id, Nat.add_comm] at hr'
  rw [Nat.add_comm] at hf
  cases hr'.symm.trans hf
  refine he.symm.trans ?_
  have h' : X64.SI.ren id = id := funext x64_ren_id
  obtain ⟨⟨n, e, b⟩, ds⟩ := r
  simp only [renS, renFn, h']
  congr 2
  · exact List.map_id e
  · exact (List.map_congr_left fun x _ => List.map_id x).trans (List.map_id b)
  · exact (List.map_congr_left fun d _ => rfl).trans (List.map_id ds)

/-- A function that renaming the data region's symbol leaves unchanged has the same bytes under
two symbol assignments that differ only at the data region's symbol. -/
theorem bytes_memAway {f : Asm.Fn Millipede.X64.arch} (hf : renFn X64.SI.ren memAway f = f)
    {symTab₁ symTab₂ : String → Option UInt64} (h : ∀ s, s ≠ Sel.memSym → symTab₂ s = symTab₁ s) (a : UInt64) :
    f.bytes symTab₂ a = f.bytes symTab₁ a := by
  have e : (fun s => symTab₂ (memAway s)) = fun s => symTab₁ (memAway s) := by
    funext s
    by_cases hs : s = Sel.memSym
    · subst hs; exact h _ (by simp [memAway, Sel.memSym])
    · rw [memAway_of_ne hs]; exact h s hs
  rw [← hf, bytes_ren x64_renLaws, e, ← bytes_ren x64_renLaws, hf]

/-- The selected function of an import's stub has no code. -/
theorem Part.stubFn_entry (P : Part) (m g : Nat) : (P.stubFn m g).entry = [] := by
  have hc : (stubAt (P.out.imports.toArray[·]?) (·.frame) g).code = [] := by
    simp only [stubAt]; split <;> rfl
  simp only [Part.stubFn, Part.selV, X64.selector, hc, ↓reduceIte]

/-- The selected program of a compiled module's view is loaded wherever the module's code is, when
no own function has a `base` instruction and each import's name has an address. The assignment
gives each symbol of the view what its name among the module's objects is given, and the data
region's symbol any address `D`. -/
theorem Part.selProg_loaded {P : Part} (hs : P.Selected) (hnb : P.NoBase)
    {symTab : String → Option UInt64} {mem : Memory} (hl : P.asm.Loaded symTab mem)
    (himp : ∀ g, g < P.base → ∃ a, symTab (fwdOf P.s P.out (Sel.fnSym g)) = some a) (D : UInt64)
    (mm : Nat) :
    (P.selProg mm).Loaded (fun s => if s = Sel.memSym then some D else symTab (fwdOf P.s P.out s)) mem := by
  have hl' := loaded_ren x64_renLaws (show (renP X64.SI.ren (fwdOf P.s P.out)
    { funs := P.sel.map (·.1), data := P.sel.flatMap (·.2), main := 0, bss := [] }).Loaded symTab mem
    from hl)
  have hne : ∀ s, s ≠ Sel.memSym →
      (fun s => if s = Sel.memSym then some D else symTab (fwdOf P.s P.out s)) s = symTab (fwdOf P.s P.out s) :=
    fun s h => by simp [h]
  refine ⟨fun f hf => ?_, fun d hd => ?_⟩
  · simp only [Part.selProg, List.mem_append, List.mem_map, List.mem_range] at hf
    rcases hf with ⟨g, hg, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨a, ha⟩ := himp g hg
      refine ⟨a, [], by
        rw [show (P.stubFn mm g).name = Sel.fnSym g from rfl, hne _ (fnSym_ne_memSym g)]; exact ha,
        ?_, trivial⟩
      have hb : (P.stubFn mm g).blocks = [] := rfl
      simp only [Asm.Fn.bytes, Asm.Fn.resolve, Asm.Fn.code, P.stubFn_entry, hb, List.flatten_nil,
        List.append_nil, Asm.resolveAt]
      rfl
    · have hm := Part.sel_memAway hs hnb hr
      have hf1 : renFn X64.SI.ren memAway r.1 = r.1 := congrArg Prod.fst hm
      obtain ⟨a, bs, h1, h2, h3⟩ := hl'.1 r.1 (List.mem_map_of_mem hr)
      have hn : r.1.name ≠ Sel.memSym := (memAway_eq_iff _).1 (congrArg Asm.Fn.name hf1)
      exact ⟨a, bs, by rw [hne _ hn]; exact h1, by rw [bytes_memAway hf1 hne]; exact h2, h3⟩
  · simp only [Part.selProg, List.mem_flatMap] at hd
    obtain ⟨r, hr, hd'⟩ := hd
    have hm := Part.sel_memAway hs hnb hr
    have hd2 : memAway d.1 = d.1 :=
      congrArg Prod.fst (map_self_mem (f := fun d : String × List UInt8 => (memAway d.1, d.2))
        (congrArg Prod.snd hm) hd')
    obtain ⟨a, h1, h2⟩ := hl'.2 d (List.mem_flatMap.2 ⟨r, hr, hd'⟩)
    exact ⟨a, by rw [hne _ ((memAway_eq_iff _).1 hd2)]; exact h1, h2⟩

end Millipede.Comp.X64
