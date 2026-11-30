module

public import Millipede.Link.ModuleLoad
public import Millipede.Link.OpenRun

@[expose] public section

/-!
# The entry of an export and the imports of a compiled module

An outside caller calls an export of a compiled module by the System V call at the export's symbol.
The proofs run the selected program of the module's view, in which each symbol has the name the
selector gave it, under the symbol assignment `Part.symAt`: each symbol of the view is assigned
what its name among the module's objects is assigned, and the data region's symbol is assigned
the region base that the caller passes. Under that assignment the caller's entry state is an entry
of the open run that `ocall_ext` simulates, and each import that can stand for a signature the
module was compiled against can stand for the stub of that signature in the view.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The symbol assignment of a compiled module's view whose data region is at `b`, under the
assignment `σ` of the module's objects. -/
def Part.symAt (P : Part) (σ : String → Option UInt64) (b : UInt64) (s : String) : Option UInt64 :=
  if s = Sel.memSym then some b else σ (fwdOf P.s P.out s)

theorem Part.symAt_fnSym (P : Part) (σ : String → Option UInt64) (b : UInt64) (g : Nat) :
    P.symAt σ b (Sel.fnSym g) = σ (fwdOf P.s P.out (Sel.fnSym g)) := by
  simp [Part.symAt, fnSym_ne_memSym]

/-- The stack region of an export's entry: the words of its stack bytes below the caller's `rsp`,
and the return address. -/
abbrev Part.loOf (sg : Sig) (sp : UInt64) : Nat := sp.toNat - 8 * (sg.stack / 8)

/-- A caller's entry of export `j` of a compiled module whose code is loaded is an entry of the
view's selected program, with the data region at the region base the caller passes and the stack
region of the export's stack bytes, when no own function has a `base` instruction and each import
has an address. -/
theorem Part.extEntry {P : Part} (hs : P.Selected) (hnb : P.NoBase) {I : List Imp} {j : Nat}
    {fn : Lin.Fn} {σ : String → Option UInt64} {a : UInt64} {args : List UInt64}
    {s : MState Millipede.X64.Regs} (hl : P.asm.Loaded σ s.mem) (hwx : s.mem.WxorX)
    (himp : ∀ g, g < P.base → ∃ a, σ (fwdOf P.s P.out (Sel.fnSym g)) = some a)
    (ha : σ (P.name j) = some a) (hp : Pre (P.sig I j fn) a args s) (mb : Sel.Flags) :
    Millipede.X64.ExtEntry P.k (Compile.x64C P.o) mb (P.viewM (P.memAt j)) (P.selProg (P.memAt j))
      (P.symAt σ ((P.sig I j fn).baseOf s.regs)) (Part.loOf (P.sig I j fn) (s.regs.gpr .rsp))
      ((P.sig I j fn).stack / 8 + 1) (P.base + j) s := by
  refine extEntry_of_pre (D := (P.sig I j fn).baseOf s.regs) (by simp [Part.symAt])
    ⟨P.selProg_loaded hs hnb hl himp _ _, hwx⟩ (by rw [Part.symAt_fnSym]; exact ha) hp
    (fun i hi => Or.inl ?_) ?_
  · show ((P.sig I j fn).baseOf s.regs + UInt64.ofNat i - (P.sig I j fn).baseOf s.regs).toNat <
      P.memAt j
    rw [show (P.sig I j fn).baseOf s.regs + UInt64.ofNat i - (P.sig I j fn).baseOf s.regs =
      UInt64.ofNat i by grind, UInt64.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  · exact hp.low ((P.sig I j fn).baseOf s.regs, P.memAt j) (List.mem_singleton_self _)

/-- An import that can stand for the signature of import `g` of a compiled module, and that meets
its contract at its symbol, can stand for the stub of `g` in the module's view, under the view's
symbol assignment with any data region. -/
theorem Part.impOk {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) {σ : String → Option UInt64}
    {Ctx : Memory → Prop} {b : UInt64} {lo mm g : Nat} {e : Export} (hne : P.ps.p ≠ []) (hg : g < P.base)
    (hsh : ImpShape P.k P.out g e) (hh : Holds σ Ctx e) :
    ImpOk (P.viewM mm) (.fixed P.ps.lv) (P.symAt σ b) Ctx lo P.k g e := by
  have F := PassFacts.of M.passes
  obtain ⟨sg, hsg, hname, hrets⟩ := hsh.sig
  have hst : (P.viewM mm).funs[g]? = some (stubOf sg.frame sg) := by
    simp only [viewP, view]
    rw [List.getElem?_append_left (by simpa using hg), List.getElem?_map, List.getElem?_range hg]
    simp [stubAt, hsg]
  refine ⟨?_, hsh.fits, hsh.pos, hsh.base, ⟨_, hst, by simp [stubOf, hrets]⟩, fun i hi => ?_,
    hsh.noData, hsh.low, hsh.onOwned, hsh.keeps⟩
  · obtain ⟨a, ha, hspec⟩ := hh
    refine ⟨a, ?_, hspec⟩
    rw [Part.symAt_fnSym]
    show σ (fwdName _ _ _ (Sel.fnSym g)) = _
    rw [fwdName_fnSym (by have : g < P.out.imports.length := hg; simp; omega)]
    have hg' : g < P.out.imports.length := hg
    rw [List.getElem_toArray, List.getElem_append_left (by simpa using hg'), List.getElem_map,
      (List.getElem?_eq_some_iff.1 hsg).2, ← hname]
    exact ha
  · have hlv : (RegAlloc.LiveFn.fixed P.ps.lv).live (P.viewM mm) = some P.ps.lv := by
      simp only [RegAlloc.LiveFn.fixed, M.viewCheck hne mm, ite_true]
    rw [hlv]
    have := hsh.live sg hsg i hi
    rw [← F.live_import hg (by simpa using hsg)] at this
    simpa [RegAlloc.Live.liveIn] using this

end Millipede.Comp.X64
