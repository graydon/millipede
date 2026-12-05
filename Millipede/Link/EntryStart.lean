module

public import Millipede.Link.EntryRun
public import Millipede.Link.LinkCompiled
public import Millipede.Object.ModuleCost

@[expose] public section

/-!
# The start of the entry module

The module that holds the entry function is loaded with its imports, and the loader starts it at
the entry function's symbol. This module shows that the loader's start is an `EStart` state of the
module's view, so that `orun_main` runs the module's selected code along the open run of the entry
function (`EntryCtx.run`). The view's selected program is loaded wherever the module's code is. The
entry function comes last in the view, contains no `ret` and is called by no function, so the stack
is aligned at every call as the standard convention requires. Each state of the open run satisfies
`OInv` when the run calls each import on its precondition and lends it bytes of the run's blocks
(`Part.entryInv`), and the run keeps its blocks apart while its earlier calls do so
(`EntryCtx.apart`), because the machine's own run places the blocks in its stack. The loader's start places the module's own functions at distinct addresses when
its exported names are distinct (`Start.ownDistinct`), because an import's stub has no code and the
symbol of each own function is the name of its export.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The view's entry function is the module's last function, after the imports and the
functions of its table. -/
theorem Part.view_main {T : Part} (M : ModRun (x64Tgt T.o) T.o T.s T.out T.passes)
    (ht : T.s.top.isSome = true) : (viewP T.out T.passes).main = T.base + T.s.fns.length := by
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
    (ht : T.s.top.isSome = true) : Millipede.X64.BotParity (viewP T.out T.passes) .main := by
  show Millipede.X64.returns (Sel.calleeFn (viewP T.out T.passes) (viewP T.out T.passes).main) = false
  obtain ⟨fn, hfn⟩ := Part.top_fn M ht
  unfold Sel.calleeFn
  rw [Part.view_main M ht, show (viewP T.out T.passes).funs[T.base + T.s.fns.length]? = some fn from
    (viewP_own T.out T.passes _).trans hfn]
  have := M.top_noRet ht hfn
  simpa [Millipede.X64.returns, NoRet] using this

/-- The facts of the loader's start of the entry module `T` that `entryStart` reads (proof-only):
`T` is compiled and holds the entry function, its imports stand for its signatures and meet
their contracts, its code is loaded in every memory of the context, and the machine state `s₀` is
the loader's start with a stack of `sz` bytes, which holds the open bound of the entry function.
The link places the module as `Part.Placed` says. -/
structure EntryCtx (T : Part) (imps : List Export)
    (symTab : String → Option UInt64) (Ctx : Memory → Prop) (entry : String) (sz : Nat)
    (s₀ : MState Millipede.X64.Regs) : Prop where
  compiled : T.CompiledI
  top : T.s.top.isSome = true
  len : imps.length = T.base
  shape : ∀ g e, imps[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e
  stable : Stable Ctx
  loaded : ∀ m, Ctx m → (entryModule T imps).asm.Loaded symTab m ∧ m.WxorX
  holds : ∀ e ∈ imps, Holds symTab Ctx e
  ctx : Ctx s₀.mem
  start : Start (entryModule T imps) symTab entry sz s₀
  name : T.name T.s.fns.length = entry
  /-- the stack holds the entry function's open bound; the link's stack bound covers it -/
  room : openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main ≤ sz
  /-- every call of an import that the view's open run makes, from an initial state whose root
  block holds the entry function's data and whose run keeps its blocks apart while its calls meet
  their preconditions and lend bytes of its blocks, meets the import's precondition and lends bytes
  of the run's blocks -/
  calls : ∀ oracle (st : Millipede.Start), st.root.size = (viewP T.out T.passes).mainData →
    OApartSafeWhile Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st) [] →
    CallsMeet Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st) ∧
    CallsLend Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st)
  /-- the link places the module's own functions at distinct addresses, defines each import's
  symbol and runs no import through the module's code -/
  placed : T.Placed imps symTab Ctx

/-- Every function of a compiled module's view that has no code has no data: an import's stub has
neither, and each own function has code. -/
theorem Part.stubData {T : Part} (M : ModRun (x64Tgt T.o) T.o T.s T.out T.passes) (g' : Nat)
    (gf : Lin.Fn) (hgf : (viewP T.out T.passes).funs[g']? = some gf) (hcode : gf.code = []) :
    gf.data = 0 := by
  rcases Nat.lt_or_ge g' T.base with hg' | hg'
  · -- an import's stub has no data
    obtain ⟨sg, hsg⟩ : ∃ sg, T.out.imports[g']? = some sg :=
      ⟨_, List.getElem?_eq_getElem (show g' < T.out.imports.length from hg')⟩
    rw [T.view_stub hg' hsg] at hgf; cases hgf; rfl
  · -- an own function has code
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hg'
    have : T.passes.p[j']? = some gf := by rw [← viewP_own]; exact hgf
    exact absurd hcode ((PassFacts.of M.passes).code_p this)

/-- The loader's start of the entry module places the module's own functions at distinct
addresses, as `Part.Placed` asks, when the module's exported names are distinct. -/
theorem Start.ownDistinct {T : Part} {imps : List Export} {symTab : String → Option UInt64}
    {entry : String} {sz : Nat} {s₀ : MState Millipede.X64.Regs} (C : T.CompiledI)
    (hnd : (T.out.exports.map (·.name)).Nodup) (S : Start (entryModule T imps) symTab entry sz s₀) :
    Sel.OwnDistinct (viewP T.out T.passes) T.selProg (T.symAt symTab) :=
  Part.ownDistinct C hnd S.distinct

open Millipede.X64 in
/-- The loader's start of the entry module is an `EStart` state of the module's view with the stack
region of the start, the module's live sets and budget certificate, and the imports as the view's
first functions. The certificate's potential at the entry function's entry pays for the entry
sequence. -/
theorem EntryCtx.estart {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) :
    ∃ lo N, Sel.Region s₀.mem lo N ∧
      EStart T.k (Compile.x64C T.o) T.o.sel (viewP T.out T.passes) T.selProg (T.symAt symTab) lo N
        (.fixed T.passes.lv) Ctx imps costModel T.passes.pot.get s₀ ∧
      ∃ v, T.passes.pot.get (viewP T.out T.passes).main 0 = some v ∧
        ((counts T.k (Compile.x64C T.o) T.o.sel (some T.passes.lv)).entry (viewP T.out T.passes) : Int) + v ≤ 0 := by
  have C := E.compiled
  have MR := C.run
  obtain ⟨hw, ⟨a, ha, hr⟩, ⟨lo, N, hR, hz, htop, hN, -⟩, -, -⟩ := E.start
  have hne : T.passes.p ≠ [] := by
    obtain ⟨fn, hfn⟩ := Part.top_fn MR E.top
    rintro h; simp [h] at hfn
  have hsgOf : ∀ (g : Nat) (sg : Mod.Sig), T.out.imports[g]? = some sg →
      ∃ e, imps[g]? = some e ∧ ImpShape T.k (Compile.x64C T.o) T.out g e := fun g sg hsg => by
    have hg : g < imps.length := by rw [E.len]; exact (List.getElem?_eq_some_iff.1 hsg).1
    exact ⟨_, List.getElem?_eq_getElem hg, E.shape _ _ (List.getElem?_eq_getElem hg)⟩
  have hsel := Part.selectedWith MR C.sel hne
    (fun g sg hsg => by obtain ⟨e, -, hsh⟩ := hsgOf g sg hsg; exact hsh.fit sg hsg)
    (fun g sg hsg => by obtain ⟨e, -, hsh⟩ := hsgOf g sg hsg; exact hsh.entryLive sg hsg)
  have hlv : (RegAlloc.LiveFn.fixed T.passes.lv).live (viewP T.out T.passes) = some T.passes.lv := by
    simp only [RegAlloc.LiveFn.fixed, MR.viewCheck hne, ite_true]
  have hmain := Part.view_main MR E.top
  have hneed := T.needs_le_open (I := imps.map (Export.imp T.k)) (by simp [E.len])
    (fun g sg im hsg him => by
      obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp T.k = im := by
        simpa [List.getElem?_map] using him
      exact (E.shape g e he).stack_imp hsg) (viewP T.out T.passes).main
  have hroom := E.room
  have hsN : (viewP T.out T.passes).stackBytes (frameModel.words T.k (Compile.x64C T.o)) ≤ 8 * N :=
    Nat.le_trans hneed (Nat.le_trans hroom hN)
  have hld := E.loaded _ E.ctx
  obtain ⟨v, hv, hev⟩ := (emit_budget MR.emit).2 E.top
  have hfit : (lo + 8 * N) % 16 = 0 := by
    have h1 : (Sel.wa lo N).toNat = lo + 8 * N := by
      have := hR.top; simp only [Sel.wa, UInt64.toNat_ofNat']; omega
    rw [htop] at h1
    rw [← h1]; rfl
  -- the open run's hypotheses
  have H : OpenHyp T.k (Compile.x64C T.o) T.o.sel (viewP T.out T.passes) T.selProg (T.symAt symTab) lo N
      (.fixed T.passes.lv) Ctx imps costModel T.passes.pot.get .main (fun _ => false) :=
    { kc := Part.kc C.sel hne
      sel := hsel
      wf := Part.viewWf MR hne
      budget := by rw [hlv]; exact Part.budget MR
      stable := E.stable
      imps := fun g e he => by
        have hg' : g < T.base := by rw [← E.len]; exact (List.getElem?_eq_some_iff.1 he).1
        exact Part.impOk MR hne hg' (E.shape g e he) (E.holds e (List.mem_of_getElem? he))
      quiet := fun g e he => by
        have hg' : g < T.base := by rw [← E.len]; exact (List.getElem?_eq_some_iff.1 he).1
        rw [T.symAt_fnSym, Part.fwd_imp hg' (E.shape g e he)]
        exact E.placed.quiet e (List.mem_of_getElem? he)
      cert := fun g e v he hv => by
        obtain ⟨sg', hsg', -, hrets⟩ := (E.shape g e he).sig
        have hg' : g < T.base := by rw [← E.len]; exact (List.getElem?_eq_some_iff.1 he).1
        rw [(PassFacts.of MR.passes).pot_import hg' (by simpa using hsg')] at hv
        rw [Sel.calleeFrame, T.view_stub hg' hsg', hrets]
        exact (E.shape g e he).pot sg' hsg' v hv
      room := Nat.le_trans hroom hN
      need := hneed
      top := hfit
      callees := Part.calleesReturn MR
      bot := Part.mainParity MR E.top
      own := by show imps.length ≤ (viewP T.out T.passes).main; rw [hmain, E.len]; exact Nat.le_add_right _ _
      code := fun g' hg' gf hgf => by
        rw [E.len] at hg'
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hg'
        have : T.passes.p[j']? = some gf := by
          rw [← viewP_own]; exact hgf
        exact (PassFacts.of MR.passes).code_p this
      size := Sel.select_codeSized hsel.sel
      stubData := Part.stubData MR }
  obtain ⟨-, -, -, hfs, -⟩ := Sel.select_spec hsel.sel
  obtain ⟨fn0, hfn0⟩ := Part.top_fn MR E.top
  have hfm : (viewP T.out T.passes).funs[(viewP T.out T.passes).main]? = some fn0 := by
    rw [hmain]; exact (viewP_own T.out T.passes _).trans hfn0
  obtain ⟨f, hf, hsf⟩ := hfs _ _ hfm
  have hI : Init T.k (Compile.x64C T.o) (viewP T.out T.passes) T.selProg (T.symAt symTab) lo N s₀ :=
    { world := hw, wx := hld.2
      loaded := Part.selProg_loaded (show T.asm.Loaded symTab s₀.mem from ⟨hld.1.1, hld.1.2⟩)
      region := hR
      entry := ⟨f, hf, by
        rw [hsf.name, Part.symAt_fnSym, hmain]
        show symTab (T.name T.s.fns.length) = _
        rw [E.name, ha, hr]; rfl⟩
      sp := by rw [hr, ← htop]; rfl
      zero := fun fn hfn x hx hxa => by
        -- the frame of `main` holds its slot words and fits in the stack region
        rcases abiW_cases T.k (Compile.x64C T.o) fn with ⟨h0, -⟩ | ⟨hlo, hhi⟩
        · omega
        have h1 := Lin.frameBytes_le (frameModel.words T.k (Compile.x64C T.o)) (viewP T.out T.passes)
          (viewP T.out T.passes).main
        rw [frameBytes_eq hfn] at h1
        have h2 : (viewP T.out T.passes).stackBytes (frameModel.words T.k (Compile.x64C T.o)) =
            (Lin.needs (frameModel.words T.k (Compile.x64C T.o)) (viewP T.out T.passes).funs).getD
              (viewP T.out T.passes).main 0 := rfl
        have hroom : abiW T.k (Compile.x64C T.o) fn ≤ N := by omega
        rw [load_wa hR (by omega), hz _ (by omega)]
      bound := hsN
      regs0 := fun r hr' => by rw [hr]; simp [linux, hr']
      distinct := E.placed.distinct }
  exact ⟨lo, N, hR, ⟨H, hI, E.ctx, by
    show (T.passes.pot.get (viewP T.out T.passes).main 0).isSome = true
    rw [hv]; rfl⟩, v, hv, hev⟩

/-- The open run of the entry function from the view's initial state is its open run from the
entry with a zero frame, the start's heap and the initial world. -/
theorem Part.view_init {T : Part} (M : ModRun (x64Tgt T.o) T.o T.s T.out T.passes)
    (ht : T.s.top.isSome = true) (st : Millipede.Start) :
    (viewP T.out T.passes).init st =
      linEntry (T.base + T.s.fns.length) Flat.Frame.zero st.heap World.init (Blocks.start st) := by
  rw [Lin.Prog.init, Part.view_main M ht]; rfl

/-- Every state of the open run of the entry module's view from an initial state has an open stack
within the entry function's open bound, because the module's functions call only functions before
them. -/
theorem Part.entryDepth {T : Part} (C : T.CompiledI) (ht : T.s.top.isSome = true)
    {imps : List Export} (hI : imps.length = T.base) {oracle : Oracle} {st : Millipede.Start} :
    ∀ n x, (osem Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k))).run oracle
      ((viewP T.out T.passes).init st) n = some x →
      odepth (Millipede.X64.frameModel.words T.k (Compile.x64C T.o)) (viewP T.out T.passes)
          (imps.map (Export.imp T.k)) x ≤
        openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main := by
  have MR := C.run
  rw [Part.view_init MR ht, Part.view_main MR ht]
  exact odepth_le _ _ (Part.callsDown MR (by simp [hI])) oracle (by simp [hI]) _ _ _ _

/-- Every state of the open run of the entry module's view from an initial state satisfies `OInv`
when every call of an import that the run makes meets the import's precondition and lends bytes of
the run's blocks (`Part.entryDepth` gives the rest of `OInv`). -/
theorem Part.entryInv {T : Part} (C : T.CompiledI) (ht : T.s.top.isSome = true)
    {imps : List Export} (hI : imps.length = T.base) {oracle : Oracle} {st : Millipede.Start}
    (hcalls : CallsMeet Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k))
      oracle ((viewP T.out T.passes).init st))
    (hlend : CallsLend Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k))
      oracle ((viewP T.out T.passes).init st)) :
    ∀ n x, (osem Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k))).run oracle
      ((viewP T.out T.passes).init st) n = some x →
      OInv T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main oracle x :=
  fun n x hx => ⟨Part.entryDepth C ht hI n x hx, fun hw => (hlend n x hx hw).impLentIn,
    fun im args d hw hi => hcalls n x im args d hx hw hi⟩

open Millipede.X64 in
/-- The open run of the entry module's view from Lin's start at the loader's start keeps its blocks
apart while its calls of imports meet their preconditions and lend bytes of its blocks
(`OApartSafeWhile`, lending nothing read-only), because the machine places the blocks. Each state
before such a state satisfies `OInv`, so the state is related by
`ORc` to a machine state and its live blocks lie apart in the stack window (`orc_sep`), and a call
of an import there pushes a block within the import's stack apart from them (`orc_hook`). -/
theorem EntryCtx.apart {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) {lo N : Nat}
    (S : EStart T.k (Compile.x64C T.o) T.o.sel (viewP T.out T.passes) T.selProg (T.symAt symTab) lo N
      (.fixed T.passes.lv) Ctx imps costModel T.passes.pot.get s₀) (oracle : Oracle) :
    OApartSafeWhile costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes) T.selProg
        (T.symAt symTab) lo N oracle s₀) [] := by
  intro n s hrun hpre hlend _
  -- the machine's start is related to Lin's start by `ORc`, within the open bound
  obtain ⟨m₁, hst, hR, hall⟩ := S.entry oracle
  have hsp := hall _ (Nat.le_refl _) _ hst
  have h0 : (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
      T.selProg (T.symAt symTab) lo N oracle s₀).world.halted = false := by
    rfl
  -- every state before `s` satisfies `OInv`, and the module itself is lent no range
  have hinv : ∀ n' x, n' < n → (osem costModel (viewP T.out T.passes) (imps.map (Export.imp T.k))).run
      oracle (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
        T.selProg (T.symAt symTab) lo N oracle s₀) n' = some x →
      OInv T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main oracle x ∧
        (x.world.halted = false →
          WritesApartAt (viewP T.out T.passes) (imps.map (Export.imp T.k)) [] x) :=
    fun n' x hn hx => ⟨⟨Part.entryDepth E.compiled E.top E.len n' x hx,
      fun hw => (hlend n' x hn hx hw).impLentIn,
      fun im args d hw hi => hpre n' x im args d hn hx hw hi⟩, fun _ => .nil⟩
  exact ⟨orc_sep S.hyp (by simp) .nil hR hsp h0 n s hrun hinv, fun hw im args d hi data hd =>
    (orc_hook S.hyp (by simp) .nil hR hsp hrun hinv
      (Part.entryDepth E.compiled E.top E.len n s hrun) hw hi).1 data hd⟩

open Millipede.X64 in
/-- The entry module from the loader's start runs along the open run of its entry function. When
the open run of the view from Lin's start never gets stuck, the machine from the loader's start
never gets stuck, produces the open run's events, keeps its stack within the entry function's open
bound, and at each open state is at a related state whose instruction count plus potential is at
most the open clock plus the entry sequence and the entry's certified potential. -/
theorem EntryCtx.run {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) (oracle : Oracle) :
    ∃ lo N,
      let s₁ := mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
        T.selProg (T.symAt symTab) lo N oracle s₀
      let S := mainSem T.k (viewP T.out T.passes) imps costModel
      S.NeverStuck oracle s₁ →
      Millipede.X64.M.NeverStuck oracle (s₀, 0) ∧
      TraceEq (S.traceAt oracle s₁) (Millipede.X64.M.traceAt oracle (s₀, 0)) ∧
      (∀ n t, Millipede.X64.M.run oracle (s₀, 0) n = some t →
        OSp T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main lo N t.1) ∧
      ∀ d s, S.run oracle s₁ d = some s → ∃ e t q,
        Millipede.X64.M.run oracle (s₀, 0) e = some t ∧
        ORc T.k (Compile.x64C T.o) T.o.sel (viewP T.out T.passes) T.selProg (T.symAt symTab) lo N
          (.fixed T.passes.lv) Ctx T.passes.pot.get .main [] [] oracle s₀ s t q ∧
        (t.2 : Int) + q ≤ (counts T.k (Compile.x64C T.o) T.o.sel
          ((RegAlloc.LiveFn.fixed T.passes.lv).live (viewP T.out T.passes))).entry (viewP T.out T.passes) +
          Sel.pot (viewP T.out T.passes) T.passes.pot.get s₁ + s.clock := by
  obtain ⟨lo, N, -, S, -⟩ := E.estart
  obtain ⟨hmeet, hlend⟩ := E.calls oracle _ (Sel.calleeFn_main_data _) (E.apart S oracle)
  exact ⟨lo, N, orun_main S oracle (Part.entryInv E.compiled E.top E.len hmeet hlend)⟩

end Millipede.Comp.X64
