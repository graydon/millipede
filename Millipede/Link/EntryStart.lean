module

public import Millipede.Link.EntryRun
public import Millipede.Link.LinkCompiled
public import Millipede.Object.ModuleCost

@[expose] public section

/-!
# The start of the entry module

The module that holds the entry function is loaded with its imports and a data region, and the
loader starts it at the entry function's symbol. This module shows that the loader's start is an
`EStart` state of the module's view, so that `orun_main` runs the module's selected code along the
open run of the entry function. The view's selected program is loaded wherever the module's code
is, under the view's symbol assignment with the data region at the region's own symbol, because
the module's code names the data region by that symbol. The entry function comes last in the
view, contains no `ret` and is called by no function, so the stack is aligned at every call as
the standard convention requires. Every import that a state of the open run calls owns bytes of
the program's data region only, which is the region the imports' contracts name.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The view's entry function is the module's last function, after the imports and the
functions of its table. -/
theorem Part.view_main {T : Part} (M : ModRun (x64Tgt T.o) T.o T.s T.out T.passes)
    (ht : T.s.top.isSome = true) (mm : Nat) : (T.viewM mm).main = T.base + T.s.fns.length := by
  have h2 := (PassFacts.of M.passes).lengths.2.2.1
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 ht
  show T.out.imports.length + T.passes.p.length - 1 = _
  rw [h2]
  simp [Src.lin, htp]

/-- The allocated entry function of a compiled module that holds it. -/
theorem Part.top_fn {T : Part} (M : ModRun (x64Tgt T.o) T.o T.s T.out T.passes)
    (ht : T.s.top.isSome = true) : ∃ fn, T.passes.p[T.s.fns.length]? = some fn := by
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 ht
  refine ⟨_, List.getElem?_eq_getElem ?_⟩
  rw [(PassFacts.of M.passes).lengths.2.2.1]; simp [Src.lin, htp]

/-- The entry function at the bottom of the stack does not return, as `BotParity` requires of
`main`. -/
theorem Part.mainParity {T : Part} (M : ModRun (x64Tgt T.o) T.o T.s T.out T.passes)
    (ht : T.s.top.isSome = true) (mm : Nat) : Millipede.X64.BotParity (T.viewM mm) .main := by
  show Millipede.X64.returns (Sel.calleeFn (T.viewM mm) (T.viewM mm).main) = false
  obtain ⟨fn, hfn⟩ := Part.top_fn M ht
  unfold Sel.calleeFn
  rw [Part.view_main M ht, show (T.viewM mm).funs[T.base + T.s.fns.length]? = some fn from
    (viewP_own T.out T.passes _).trans hfn]
  have := M.top_noRet ht hfn
  simpa [Millipede.X64.returns, NoRet] using this

/-- The names of a module's objects keep the data region's symbol. -/
theorem fwdOf_memSym (P : Part) : fwdOf P.s P.out Sel.memSym = Sel.memSym := by
  simp [fwdOf, fwdName, fnNum?, dataNum?, Sel.memSym]

/-- The view's symbol assignment with the data region at the address that `symTab` gives the
region's symbol is `symTab` after the names of the module's objects. -/
theorem Part.symAt_self (P : Part) {symTab : String → Option UInt64} {D : UInt64}
    (hD : symTab Sel.memSym = some D) : P.symAt symTab D = fun s => symTab (fwdOf P.s P.out s) := by
  funext s
  by_cases hs : s = Sel.memSym
  · subst hs; simp [Part.symAt, hD]
  · simp [Part.symAt, hs]

/-- The selected program of a compiled module's view is loaded wherever the module's code is,
when each import's name has an address and the data region's symbol keeps its address. -/
theorem Part.selProg_loaded_self {P : Part} {symTab : String → Option UInt64} {D : UInt64}
    {mem : Memory} (hl : P.asm.Loaded symTab mem) (hD : symTab Sel.memSym = some D)
    (himp : ∀ g, g < P.base → ∃ a, symTab (fwdOf P.s P.out (Sel.fnSym g)) = some a) (mm : Nat) :
    (P.selProg mm).Loaded (P.symAt symTab D) mem := by
  have hl' := loaded_ren x64_renLaws (show (renP X64.SI.ren (fwdOf P.s P.out)
    { funs := P.sel.map (·.1), data := P.sel.flatMap (·.2), main := 0, bss := [] }).Loaded symTab mem
    from hl)
  rw [Part.symAt_self P hD]
  refine ⟨fun f hf => ?_, fun d hd => hl'.2 d hd⟩
  simp only [Part.selProg, List.mem_append, List.mem_map, List.mem_range] at hf
  rcases hf with ⟨g, hg, rfl⟩ | ⟨r, hr, rfl⟩
  · obtain ⟨a, ha⟩ := himp g hg
    refine ⟨a, [], ha, ?_, trivial⟩
    have hb : (P.stubFn mm g).blocks = [] := rfl
    simp only [Asm.Fn.bytes, Asm.Fn.resolve, Asm.Fn.code, P.stubFn_entry, hb, List.flatten_nil,
      List.append_nil, Asm.resolveAt]
    rfl
  · exact hl'.1 r.1 (List.mem_map_of_mem hr)

/-- The facts of the loader's start of the entry module `T` that `entryStart` reads (proof-only):
`T` is compiled and holds the entry function, its imports stand for its signatures and meet
their contracts, its code is loaded in every memory of the context, the symbol assignment places
the data region of `M` bytes, which the imports' contracts name, at `D`, and the machine state `s₀`
is the loader's start with a stack of `sz` bytes, which holds the open bound of the entry
function. -/
structure EntryCtx (T : Part) (imps : List Export) (D : UInt64) (M : Nat)
    (symTab : String → Option UInt64) (Ctx : Memory → Prop) (entry : String) (sz : Nat)
    (s₀ : MState Millipede.X64.Regs) : Prop where
  compiled : T.Compiled
  top : T.s.top.isSome = true
  len : imps.length = T.base
  shape : ∀ g e, imps[g]? = some e → ImpShape D M T.k (Compile.x64C T.o) T.out g e
  /-- the data region's symbol, when placed, is at `D` -/
  region : ∀ a, symTab Sel.memSym = some a → a = D
  stable : Stable Ctx
  loaded : ∀ m, Ctx m → (entryModule T imps M).asm.Loaded symTab m ∧ m.WxorX
  holds : ∀ e ∈ imps, Holds symTab Ctx e
  ctx : Ctx s₀.mem
  start : Start (entryModule T imps M) symTab entry sz s₀
  name : T.name T.s.fns.length = entry
  /-- the stack holds the entry function's open bound; the link's stack bound covers it -/
  room : openBound T.k (Compile.x64C T.o) (T.viewM M) imps (T.viewM M).main ≤ sz
  /-- every call of an import that the view's open run from its initial state makes meets the
  import's precondition -/
  calls : ∀ oracle, CallsMeet Millipede.X64.costModel D (T.viewM M) (imps.map (Export.imp T.k)) oracle (T.viewM M).init

open Millipede.X64 in
/-- The loader's start of the entry module is an `EStart` state of the module's view with the data
region at its symbol's address `D`, the stack region of the start, the module's live sets and
budget certificate, and the imports as the view's first functions. The region lies below the
stack region, and the certificate's potential at the entry function's entry pays for the entry
sequence. -/
theorem EntryCtx.estart {T : Part} {imps : List Export} {D : UInt64} {M : Nat}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps D M symTab Ctx entry sz s₀) :
    ∃ D lo N, symTab Sel.memSym = some D ∧ D.toNat + M ≤ lo ∧ Sel.Region s₀.mem lo N ∧
      EStart T.k (Compile.x64C T.o) T.o.selX64 (T.viewM M) (T.selProg M) (T.symAt symTab D) lo N
        (.fixed T.passes.lv) Ctx imps costModel T.passes.pot.get s₀ ∧
      ∃ v, T.passes.pot.get (T.viewM M).main 0 = some v ∧
        ((counts T.k (Compile.x64C T.o) T.o.selX64 (some T.passes.lv)).entry (T.viewM M) : Int) + v ≤ 0 := by
  have C := E.compiled
  have MR := C.run
  obtain ⟨hw, ⟨a, ha, hr⟩, ⟨lo, N, hR, hz, htop, hN, hbelow⟩, hbss⟩ := E.start
  obtain ⟨D', hD', -⟩ := hbss (Sel.memSym, M) (List.mem_singleton_self _)
  have hD : symTab Sel.memSym = some D := by rw [hD', E.region D' hD']
  have hDlo : D.toNat + M ≤ lo := hbelow _ (List.mem_singleton_self _) D hD
  have hne : T.passes.p ≠ [] := by
    obtain ⟨fn, hfn⟩ := Part.top_fn MR E.top
    rintro h; simp [h] at hfn
  have hsgOf : ∀ (g : Nat) (sg : Mod.Sig), T.out.imports[g]? = some sg →
      ∃ e, imps[g]? = some e ∧ ImpShape D M T.k (Compile.x64C T.o) T.out g e := fun g sg hsg => by
    have hg : g < imps.length := by rw [E.len]; exact (List.getElem?_eq_some_iff.1 hsg).1
    exact ⟨_, List.getElem?_eq_getElem hg, E.shape _ _ (List.getElem?_eq_getElem hg)⟩
  have hsel := Part.selectedWith MR C.sel hne C.abi
    (fun g sg hsg => by obtain ⟨e, -, hsh⟩ := hsgOf g sg hsg; exact hsh.fit sg hsg)
    (fun g sg hsg => by obtain ⟨e, -, hsh⟩ := hsgOf g sg hsg; exact hsh.entryLive sg hsg) M
  have hlv : (RegAlloc.LiveFn.fixed T.passes.lv).live (T.viewM M) = some T.passes.lv := by
    simp only [RegAlloc.LiveFn.fixed, MR.viewCheck hne M, ite_true]
  have hmain := Part.view_main MR E.top M
  have hneed := T.needs_le_open (I := imps.map (Export.imp T.k)) (by simp [E.len])
    (fun g sg im hsg him => by
      obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp T.k = im := by
        simpa [List.getElem?_map] using him
      exact (E.shape g e he).stack_imp hsg) (T.viewM M).main
  have hroom := E.room
  have hsN : (T.viewM M).stackBytes (frameModel.words T.k (Compile.x64C T.o)) ≤ 8 * N := by
    exact Nat.le_trans hneed (Nat.le_trans hroom hN)
  have hld := E.loaded _ E.ctx
  have himpA : ∀ g, g < T.base → ∃ a, symTab (fwdOf T.s T.out (Sel.fnSym g)) = some a := by
    intro g hg'
    obtain ⟨e, he⟩ : ∃ e, imps[g]? = some e := ⟨_, List.getElem?_eq_getElem (by rw [E.len]; exact hg')⟩
    obtain ⟨a, ha, -⟩ := E.holds e (List.mem_of_getElem? he)
    exact ⟨a, by rw [Part.fwd_imp hg' (E.shape g e he)]; exact ha⟩
  have hselL : ∀ m, Ctx m → (T.selProg M).Loaded (T.symAt symTab D) m := fun m hm =>
    Part.selProg_loaded_self (show T.asm.Loaded symTab m from ⟨(E.loaded m hm).1.1, (E.loaded m hm).1.2⟩)
      hD himpA M
  have hσD : T.symAt symTab D Sel.memSym = some D := by simp [Part.symAt]
  obtain ⟨v, hv, hev⟩ := (emit_budget MR.emit).2 E.top
  have hfit : (lo + 8 * N) % 16 = 0 := by
    have h1 : (Sel.wa lo N).toNat = lo + 8 * N := by
      have := hR.top; simp only [Sel.wa, UInt64.toNat_ofNat']; omega
    rw [htop] at h1
    rw [← h1]; rfl
  have H : OpenHyp T.k (Compile.x64C T.o) T.o.selX64 (T.viewM M) (T.selProg M) (T.symAt symTab D) lo N
      (.fixed T.passes.lv) Ctx imps costModel T.passes.pot.get .main :=
    { abi := C.abi
      kc := Part.kc C.sel hne
      sel := hsel
      wf := Part.viewWf MR hne _
      budget := by rw [hlv]; exact Part.budget MR _
      stable := E.stable
      imps := fun g e he => by
        have hg' : g < T.base := by rw [← E.len]; exact (List.getElem?_eq_some_iff.1 he).1
        exact Part.impOk (D := D) MR hne hg' (E.shape g e he) (E.holds e (List.mem_of_getElem? he))
      cert := fun g e v he hv => by
        obtain ⟨sg', hsg', -, hrets⟩ := (E.shape g e he).sig
        have hg' : g < T.base := by rw [← E.len]; exact (List.getElem?_eq_some_iff.1 he).1
        rw [(PassFacts.of MR.passes).pot_import hg' (by simpa using hsg')] at hv
        rw [Sel.calleeFrame, T.view_stub hg' hsg', hrets]
        exact (E.shape g e he).pot sg' hsg' v hv
      room := Nat.le_trans hroom hN
      need := hneed
      top := hfit
      callees := Part.calleesReturn MR _
      bot := Part.mainParity MR E.top M
      own := by show imps.length ≤ (T.viewM M).main; rw [hmain, E.len]; exact Nat.le_add_right _ _
      code := fun g' hg' gf hgf => by
        rw [E.len] at hg'
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hg'
        have : T.passes.p[j']? = some gf := by
          rw [← viewP_own]; exact hgf
        exact (PassFacts.of MR.passes).code_p this }
  obtain ⟨-, -, -, hfs, -⟩ := Sel.select_spec hsel.sel
  obtain ⟨fn0, hfn0⟩ := Part.top_fn MR E.top
  have hfm : (T.viewM M).funs[(T.viewM M).main]? = some fn0 := by
    rw [hmain]; exact (viewP_own T.out T.passes _).trans hfn0
  obtain ⟨f, hf, hsf⟩ := hfs _ _ hfm
  have hI : Init T.k (Compile.x64C T.o) (T.viewM M) (T.selProg M) (T.symAt symTab D) lo N s₀ :=
    { world := hw, wx := hld.2, loaded := hselL _ E.ctx, region := hR
      entry := ⟨f, hf, by
        rw [hsf.name, Part.symAt_fnSym, hmain]
        show symTab (T.name T.s.fns.length) = _
        rw [E.name, ha, hr]; rfl⟩
      sp := by rw [hr, ← htop]; rfl
      zero := fun fn hfn x hx => by
        have h1 := Lin.frameBytes_le (frameModel.words T.k (Compile.x64C T.o)) (T.viewM M) (T.viewM M).main
        rw [frameBytes_eq hfn] at h1
        have h2 : (T.viewM M).stackBytes (frameModel.words T.k (Compile.x64C T.o)) =
            (Lin.needs (frameModel.words T.k (Compile.x64C T.o)) (T.viewM M).funs).getD (T.viewM M).main 0 := rfl
        rw [load_wa hR (by omega), hz _ (by omega)]
      bound := hsN
      bss := fun b hb => by
        rw [show (T.selProg M).bss = [(Sel.memSym, M)] from rfl, List.mem_singleton] at hb
        subst hb
        obtain ⟨a', ha', hz'⟩ := hbss _ (List.mem_singleton_self _)
        exact ⟨a', by rw [hσD, ← hD, ha'], hz'⟩
      below := fun b hb D' hD' => by
        rw [show (T.selProg M).bss = [(Sel.memSym, M)] from rfl, List.mem_singleton] at hb
        subst hb
        rw [hσD] at hD'; cases hD'
        exact hDlo
      regs0 := fun r hr' => by rw [hr]; simp [linux, hr'] }
  exact ⟨D, lo, N, hD, hDlo, hR, ⟨H, hI, E.ctx, by
    show (T.passes.pot.get (T.viewM M).main 0).isSome = true
    rw [show (T.viewM M).main = (view T.base (stubAt (T.out.imports.toArray[·]?) (·.frame)) T.passes.p).main
      from rfl, hv]; rfl⟩, v, hv, hev⟩

/-- The open run of the entry function from the view's initial state is its open run from the
entry with a zero frame, a zero heap and the initial world. -/
theorem Part.view_init {T : Part} (M : ModRun (x64Tgt T.o) T.o T.s T.out T.passes)
    (ht : T.s.top.isSome = true) (mm : Nat) :
    (T.viewM mm).init = linEntry (T.base + T.s.fns.length) Flat.Frame.zero (fun _ => 0) World.init := by
  rw [Lin.Prog.init, Part.view_main M ht]; rfl

/-- Every state of the open run of the entry module's view from its initial state satisfies
`OInv`, with the data region of `M` bytes at `D` that the imports' contracts name, when every call
of an import that the run makes meets the import's precondition. The open stack stays within the
entry function's open bound because the module's functions call only functions before them, and
each import owns bytes of the data region only. -/
theorem Part.entryInv {T : Part} (C : T.Compiled) (ht : T.s.top.isSome = true)
    {imps : List Export} (hI : imps.length = T.base) {D : UInt64} {M : Nat}
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D M T.k (Compile.x64C T.o) T.out g e)
    {oracle : Oracle}
    (hcalls : CallsMeet Millipede.X64.costModel D (T.viewM M) (imps.map (Export.imp T.k)) oracle (T.viewM M).init) :
    ∀ n x, (osem Millipede.X64.costModel D (T.viewM M) (imps.map (Export.imp T.k))).run oracle
      (T.viewM M).init n = some x →
      OInv T.k (Compile.x64C T.o) (T.viewM M) imps (T.viewM M).main D oracle x := by
  have MR := C.run
  rw [Part.view_init MR ht M] at hcalls ⊢
  rw [Part.view_main MR ht M]
  exact oinv_of (Part.callsDown MR (by simp [hI]) M) (by rw [hI]; exact Nat.le_add_right _ _)
    (fun n x hx fn g' args d e hf hc he => (hshape g' e he).region _) hcalls

open Millipede.X64 in
/-- The entry module from the loader's start runs along the open run of its entry function. With
the data region at its symbol's address `D`, when the open
run of the view from its initial state never gets stuck, the machine from the start never gets
stuck, produces the open run's events, keeps its stack within the entry function's open bound,
and at each open state is at a related state whose instruction count plus potential is at most the
open clock plus the entry sequence and the entry's certified potential. -/
theorem EntryCtx.run {T : Part} {imps : List Export} {D : UInt64} {M : Nat}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps D M symTab Ctx entry sz s₀) (oracle : Oracle) :
    ∃ lo N, symTab Sel.memSym = some D ∧ D.toNat + M ≤ lo ∧
      (oC T.k (Compile.x64C T.o) T.o.selX64 (.fixed T.passes.lv) .main).base (T.symAt symTab D) = D ∧
      ((mainSem T.k (Compile.x64C T.o) T.o.selX64 (T.viewM M) (T.symAt symTab D) (.fixed T.passes.lv) imps
        costModel).NeverStuck oracle (T.viewM M).init →
      let S := mainSem T.k (Compile.x64C T.o) T.o.selX64 (T.viewM M) (T.symAt symTab D) (.fixed T.passes.lv)
        imps costModel
      Millipede.X64.M.NeverStuck oracle (s₀, 0) ∧
      TraceEq (S.traceAt oracle (T.viewM M).init) (Millipede.X64.M.traceAt oracle (s₀, 0)) ∧
      (∀ n t, Millipede.X64.M.run oracle (s₀, 0) n = some t →
        OSp T.k (Compile.x64C T.o) (T.viewM M) imps (T.viewM M).main lo N t.1) ∧
      ∀ d s, S.run oracle (T.viewM M).init d = some s → ∃ e t q,
        Millipede.X64.M.run oracle (s₀, 0) e = some t ∧
        ORc T.k (Compile.x64C T.o) T.o.selX64 (T.viewM M) (T.selProg M) (T.symAt symTab D) lo N
          (.fixed T.passes.lv) Ctx T.passes.pot.get .main s t q ∧
        (t.2 : Int) + q ≤ (counts T.k (Compile.x64C T.o) T.o.selX64
          ((RegAlloc.LiveFn.fixed T.passes.lv).live (T.viewM M))).entry (T.viewM M) +
          Sel.pot (T.viewM M) T.passes.pot.get (T.viewM M).init + s.clock) := by
  obtain ⟨D', lo, N, hD', hDlo, hR, S, -⟩ := E.estart
  have hD : symTab Sel.memSym = some D := by rw [hD', E.region D' hD']
  have hDD : D = D' := (E.region D' hD').symm
  subst hDD
  have hσD : T.symAt symTab D Sel.memSym = some D := by simp [Part.symAt]
  have hbase : (oC T.k (Compile.x64C T.o) T.o.selX64 (.fixed T.passes.lv) .main).base (T.symAt symTab D) = D := by
    rw [Sel.Conv.base_of hσD, conv_absData]; rfl
  refine ⟨lo, N, hD, hDlo, hbase, fun hns => ?_⟩
  have hinv := Part.entryInv E.compiled E.top E.len E.shape (E.calls oracle)
  rw [← hbase] at hinv
  have hinv' : ∀ n x, (mainSem T.k (Compile.x64C T.o) T.o.selX64 (T.viewM M) (T.symAt symTab D)
      (.fixed T.passes.lv) imps costModel).run oracle (T.viewM M).init n = some x →
      OInv T.k (Compile.x64C T.o) (T.viewM M) imps (botRoot (T.viewM M) .main)
        ((oC T.k (Compile.x64C T.o) T.o.selX64 (.fixed T.passes.lv) .main).base (T.symAt symTab D)) oracle x :=
    hinv
  exact orun_main S oracle hinv' hns

end Millipede.Comp.X64
