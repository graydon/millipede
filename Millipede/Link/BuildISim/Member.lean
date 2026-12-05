module

public import Millipede.Link.BuildISim.Sim
public import Millipede.Link.BuildISim.Lock
public import Millipede.Link.BuildISim.Imps
public import Millipede.Link.BuildISim.OpenEnds
public import Millipede.Link.BuildISim.ViewSwap

@[expose] public section

/-!
# A member's open call through the passes

The function that a member part compiles for its member is called by a caller in another module
in the allocated view, from a frame that holds the C argument words in their registers. The body's
simulation speaks of the view before the passes, where the function reads the same words from the
frame its entry map relates to the allocated one, and where each import reads the words that the
allocation would move into its registers (`impsBefore`). The passes are open refinements
(`Part.allocCall`, `Part.apartPre`), so a realization before the passes is one after them.

`MemberLin.Statement` splits along that route into two pieces. `MemberPre.Statement` is the
realization before the passes: from every frame related to the caller's, the open call returns
within the body's steps with the member's result. `MemberPlace.Statement`, which is open, holds the
remaining facts: some placement of the blocks meets the guard of the allocated view, the run writes
no shared byte, each call of an import before the passes lends bytes of the run's blocks, so that
the guard implies the plain guard, and every placement's run ends alike.

`MemberPre.Statement` follows from `MemberFlat.Statement`, the open Flat run of the function's body.
That run is read in the view `Part.viewTab`, whose import functions are the linearized callees of
the calls by signature, because a compiled call needs its callee to agree with the view and the
stubs of the view before the passes have no code. `MemberFlat.Statement` splits into the code that
`Mod.addFn` compiles for the member (`MemberCode.Statement`) and the open Flat run of that code
(`MemberRun.Statement`), both open.

## Theorem map

- `endOf_congr`: two ends that `oreturns_unique` equates give the same outcome to the caller.
- `Part.impsPre_moved`: allocation moves the imports of the view before the passes to the machine
  imports, from `Part.impsBefore_moved` and `impsReadSig_of` over `ImpsAt.shapes`.
- `Part.viewTab_sameOwn`, `Part.viewTab_data`: the view of the body's simulation agrees with the
  view before the passes past the imports, and its import functions have no data.
- `memberFlat_of_pieces`: `MemberFlat.Statement` from `MemberCode.Statement` and
  `MemberRun.Statement`.
- `memberPre_of_flat`: `MemberPre.Statement` from `MemberFlat.Statement`, the open Flat run of the
  function's body, lifted to the open Lin call by `OpenEndsAt.oreturns` in `Part.viewTab` and
  carried to the view before the passes by `SameOwn`.
- `memberLin_of_pieces`: `MemberLin.Statement` from the two pieces, through `Part.apartPre`,
  `OApartSafeWhile.apart` and `Part.allocCall` at each placement and `oreturns_unique` for the
  answer's clock and outcome.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The imports of a compiled part's view before the passes: the machine imports `imps`, each
reading the words that the allocation moves to its entry map's locations. This is data. -/
noncomputable def Part.impsPre (P : Part) (imps : List Export) : List Imp :=
  impsBefore P.passes.maps (imps.map (Export.imp P.k))

/-- The view of a compiled part of module `m` that the simulation of a body reads: the view before
the passes with the linearized callees of the calls by signature in place of the imports' stubs, so
every callee of a compiled call agrees with the view. The open run never enters an import, so it
runs alike in both views (`Part.viewTab_sameOwn`). This is data. -/
def Part.viewTab (P : Part) (m : ModSrcI) : Lin.Prog :=
  Mod.view P.base (fun g => ((m.importFns.map Lin.linFn)[g]?).getD default) P.s.lin

/-- The import that the open Flat run of a member of module `m` calls for a callee of a call by
signature: the import of the callee's name. This is data. -/
noncomputable def Part.calleeImps (P : Part) (m : ModSrcI) (imps : List Export) (c : Flat.Callee) : Option Imp :=
  ((m.importFns.zip (P.impsPre imps)).find? (·.1.name == c.name)).map (·.2)

/-- The key of the function that `Mod.addFn` compiles for member `mem` of module `m` with symbol
`name` and body `B`. This is data. -/
def memberKey (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (name : String) (B : BodyAt m.ownSigs s) :
    Flat.CallKey :=
  fnKey ⟨name, m.typeConv mem⟩ (m.memberRef mem) B.body

/-- The Flat statement that `Mod.addFn` hoists for member `mem` of module `m` with symbol `name` and
body `B`: the entry moves of the parameters and the body lowered by signature, inside the code of
the member's key. This is data. -/
def memberStmt (m : ModSrcI) {s : FSig} (mem : FMem s m.ownSigs) (name : String) (B : BodyAt m.ownSigs s) :
    Flat.Stmt :=
  let k := memberKey m mem name B
  k.code (.seq (Flat.paramEntry (m.typeConv mem).wordParam B.body.wordParam s.params 0 0)
    (Flat.lowerMA B.body B.body.sbt k.tm ⟨k.locs, k.n, k.d⟩ (Flat.slotsIn k.locs) (FRen.targets m.targetsL B.fnRen)))

/-- Function `g` of a view at or past `base` is the own function `g - base`. -/
theorem view_own {base g : Nat} {stub : Nat → Lin.Fn} {own : List Lin.Fn} (hg : base ≤ g) :
    (Mod.view base stub own).funs[g]? = own[g - base]? := by
  simp only [Mod.view]
  rw [List.getElem?_append_right (by simpa using hg)]; simp

/-- The view before the passes and the view of the body's simulation agree past the imports, all
of which are imports of `Part.impsPre`. -/
theorem Part.viewTab_sameOwn {P : Part} {m : ModSrcI} {imps : List Export}
    (hlen : (P.impsPre imps).length = P.base) :
    SameOwn P.viewPre (P.viewTab m) (Imp.ofList (P.impsPre imps)) P.base :=
  ⟨fun g hg => by simp [hlen, hg], fun g hg => by rw [Part.viewPre, Part.viewTab, view_own hg, view_own hg]⟩

/-- Every import of `Part.impsPre` has a stack at least the data of its function in the view of the
body's simulation, whose import functions have no data. -/
theorem Part.viewTab_data {P : Part} {m : ModSrcI} {imps : List Export}
    (hlen : (P.impsPre imps).length = P.base) :
    ∀ g im gf, Imp.ofList (P.impsPre imps) g = some im → (P.viewTab m).funs[g]? = some gf →
      gf.data ≤ im.stack := by
  intro g im gf hi hf
  have hg : g < P.base := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
  simp only [Part.viewTab, Mod.view] at hf
  rw [List.getElem?_append_left (by simpa using hg), List.getElem?_map, List.getElem?_range hg] at hf
  simp only [Option.map_some, Option.some.injEq] at hf
  subst hf
  have h0 : ∀ fn ∈ m.importFns.map Lin.linFn, fn.data = 0 := by
    simp [ModSrcI.importFns, Lin.linFn, Flat.importFn]
  cases hx : (m.importFns.map Lin.linFn)[g]? with
  | none => exact Nat.zero_le _
  | some fn => simp only [Option.getD_some, h0 fn (List.mem_of_getElem? hx), Nat.zero_le]

/-- Two ends of one open call that agree on the bytes and the world, and on the returned words when
running, give the caller the same outcome. -/
theorem endOf_congr {lent : List (UInt64 × Nat)} {h : UInt64 → UInt8} {n : Nat} {o o' : Outcome}
    (hb : o'.bytes = o.bytes) (hw : o'.world = o.world) (hr : o.world.halted = false → o'.rets = o.rets) :
    endOf lent h n o' = endOf lent h n o := by
  cases o; cases o'; simp only at hb hw hr; subst hb hw
  unfold endOf; split
  · rfl
  · simp_all [Outcome.keep]

/-- Allocation moves the arguments of the imports of a built part's view before the passes to its
machine imports, and keeps each import's stack. -/
theorem Part.impsPre_moved {o : Compile.Options} {m : ModSrcI}
    {out : Mod.Out} {P : Part} (B : PartBuilt o m out P)
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} {imps : List Export}
    (hI : ImpsAt m P calleeSems imps) :
    Alloc.ImpsMoved P.viewPre P.passes.maps (P.impsPre imps) (imps.map (Export.imp P.k)) ∧
      (P.impsPre imps).length = P.base ∧
      ∀ g im im', Imp.ofList (P.impsPre imps) g = some im →
        Imp.ofList (imps.map (Export.imp P.k)) g = some im' → im.stack ≤ im'.stack := by
  have hlen : imps.length = P.base := by simpa using congrArg List.length hI.names
  refine ⟨Part.impsBefore_moved B.compiled.run (by simpa using hlen) (impsReadSig_of hI.shapes),
    by simp [Part.impsPre, impsBefore, hlen], fun g im im' h h' => ?_⟩
  simp only [Imp.ofList, Part.impsPre, impsBefore, List.getElem?_mapIdx] at h h'
  rw [h'] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact Nat.le_refl _

/-- Among the numbers with a property `p`, all at most `N`, if one exists there is a greatest. -/
theorem Nat.exists_greatest_of_le {p : Nat → Prop} :
    ∀ N : Nat, (∀ c, p c → c ≤ N) → (∃ c, p c) → ∃ c, p c ∧ ∀ c', p c' → c' ≤ c
  | 0, hb, ⟨c, hc⟩ => ⟨c, hc, fun c' h' => by have := hb c' h'; have := hb c hc; omega⟩
  | N + 1, hb, hne => by
    by_cases hN : p (N + 1)
    · exact ⟨N + 1, hN, hb⟩
    · exact Nat.exists_greatest_of_le N
        (fun c hc => by have := hb c hc; have : c ≠ N + 1 := fun e => hN (e ▸ hc); omega) hne

/-! ## The pieces -/

/-- Piece P2c-pre: in a member part that the build accepts, when every member meets its
obligations, the function of an export's name realizes the member before the passes. For every
frame `f` that holds the interface's C argument words in their registers there is a frame `G`
that the function's entry map relates to `f` and that is zero where the entry zeroes. From `G`,
at every placement of the blocks whose run before the passes keeps them apart, the open call with
the imports `Part.impsPre` returns within the steps of the member's body, every call of an import
that it makes meets the import's precondition, and from a running world the caller's outcome holds
the member's result. It follows from `MemberFlat.Statement` (`memberPre_of_flat`). -/
def MemberPre.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ e ∈ m.exports, ∀ B, m.own.body e.mem = some B → ∀ j fn, P.passes.p[j]? = some fn →
      P.name j = e.conv.decl.name →
      ∀ oracle ws rp h w vs env, IfaceEntry P.k e.conv ws rp h vs env →
      ∀ f, ArgsAt P.k (e.conv.cArgs ws rp) f →
      ∃ G, RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0) G f ∧
        (∀ y ∈ P.zerosAt.getD (P.base + j) [], G y = 0) ∧
        ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
          root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
          OApartWhile Millipede.X64.costModel P.viewPre (P.impsPre imps) oracle
            (linEntry (P.base + j) G (rootFill h root bytes) w
              (P.blocksAt j (e.conv.cArgs ws rp) h so root)) →
          ∃ o' clk, OReturns Millipede.X64.costModel P.viewPre (P.impsPre imps) oracle (P.base + j) G
              (rootFill h root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) h so root) o' clk ∧
            CallsMeet Millipede.X64.costModel P.viewPre (P.impsPre imps) oracle
              (linEntry (P.base + j) G (rootFill h root bytes) w
                (P.blocksAt j (e.conv.cArgs ws rp) h so root)) ∧
            clk ≤ (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
              Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps ∧
            (w.halted = false → IfaceAnswers e.conv ((m.own.sem oracle (calleeSems oracle)).get e.mem env w)
              (ws.take e.conv.words) rp h
              (endOf (P.lent j (e.conv.cArgs ws rp)) h ((P.passes.p[j]?.map (·.ret.length)).getD 0) o'))

/-- The open Flat run of `body`, the compiled statement of the part's function `j` with the pending
return of the operands `ret`, calling the imports `fimps` by callee, realizes the meaning `sem` of
the interface `x` within the clock bound `bound` (proof-only). For every frame `f` with the
interface's C argument words in their registers there is a frame `G` that the function's entry map
relates to `f`, zero where the entry zeroes, from which the run ends (`OpenEndsAt`) at every
placement of the blocks; when the blocks stay apart up to the end, the end's clock is within
`bound` and, from a running world, the end holds the meaning's result. -/
def MemberRunsAt (P : Part) (j : Nat) (x : IfaceConv)
    (sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World)
    (bound : Oracle → Env x.params → World → Nat)
    (fimps : Flat.Callee → Option Imp) (ret : List Flat.Operand) (body : Flat.Stmt) : Prop :=
  ∀ oracle ws rp h w vs env, IfaceEntry P.k x ws rp h vs env →
  ∀ f, ArgsAt P.k (x.cArgs ws rp) f →
  ∃ G, RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0) G f ∧
    (∀ y ∈ P.zerosAt.getD (P.base + j) [], G y = 0) ∧
    ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
      let s₀ := Lin.callState body ret 0 G G (rootFill h root bytes) w
        (P.blocksAt j (x.cArgs ws rp) h so root)
      ∃ n, OpenEndsAt Millipede.X64.costModel fimps oracle s₀ ret 0 G n ∧
        (Flat.SepH (openRun Millipede.X64.costModel oracle fimps) (Imp.hooks oracle fimps) n s₀ →
          let s := onextN Millipede.X64.costModel fimps oracle n s₀
          s.clock ≤ bound oracle env w ∧
          (w.halted = false → IfaceAnswers x (sem oracle env w) (ws.take x.words) rp h
            (endOf (P.lent j (x.cArgs ws rp)) h ((P.passes.p[j]?.map (·.ret.length)).getD 0)
              ⟨ret.map (·.eval s.frame), s.mem, s.world⟩)))

/-- Piece P2c-flat: in a member part that the build accepts, when every member meets its
obligations, the function of an export's name in the view of the body's simulation
(`Part.viewTab`) is a compiled Flat statement `body` followed by `ret` (`Lin.EntryCode`), its calls
of imports call the imports `Part.impsPre` that the Flat callees `fimps` name (`Lin.ImpsMatch`),
and the open Flat run of `body` realizes the member's meaning within the steps of the member's body
(`MemberRunsAt`). It follows from `MemberCode.Statement` and `MemberRun.Statement`
(`memberFlat_of_pieces`). -/
def MemberFlat.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ e ∈ m.exports, ∀ B, m.own.body e.mem = some B → ∀ j fn, P.passes.p[j]? = some fn →
      P.name j = e.conv.decl.name →
      ∃ (fimps : Flat.Callee → Option Imp) (lfn : Lin.Fn) (body : Flat.Stmt),
        Lin.EntryCode (P.viewTab m) (P.base + j) lfn body ∧
        Lin.ImpsMatch (P.viewTab m) fimps (P.impsPre imps) ∧
        MemberRunsAt P j e.conv (fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem)
          (fun oracle env w => (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
            Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps)
          fimps lfn.ret body

/-- Piece P2c-code: in a member part that the build accepts, the function of an export's name in
the view of the body's simulation is the statement `memberStmt` that `Mod.addFn` compiled for the
member followed by `ret`, from the module's own functions that the front compiled, the optimised
ones or the source's, and its calls of imports call the imports `Part.impsPre` of their callees'
names (`Part.calleeImps`). It is open. -/
def MemberCode.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P → ImpsAt m P calleeSems imps →
    ∀ e ∈ m.exports, ∀ j fn, P.passes.p[j]? = some fn → P.name j = e.conv.decl.name →
      ∃ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) ∧ ∃ B', own'.body e.mem = some B' ∧
        ∃ lfn : Lin.Fn, lfn.ret = (memberKey { m with own := own' } e.mem e.conv.decl.name B').ret ∧
          Lin.EntryCode (P.viewTab m) (P.base + j) lfn (memberStmt { m with own := own' } e.mem e.conv.decl.name B') ∧
          Lin.ImpsMatch (P.viewTab m) (P.calleeImps m imps) (P.impsPre imps)

/-- Piece P2c-run: in a member part that the build accepts, when every member meets its
obligations, the open Flat run of the statement `memberStmt` that `Mod.addFn` compiles for an
export's member, from the source's own functions or the optimised ones, calling the imports
`Part.calleeImps`, realizes the member's meaning within the steps of the source member's body
(`MemberRunsAt`). It is open. -/
def MemberRun.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ e ∈ m.exports, ∀ B, m.own.body e.mem = some B → ∀ j fn, P.passes.p[j]? = some fn →
      P.name j = e.conv.decl.name →
      ∀ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) → ∀ B', own'.body e.mem = some B' →
        MemberRunsAt P j e.conv (fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem)
          (fun oracle env w => (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
            Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps)
          (P.calleeImps m imps) (memberKey { m with own := own' } e.mem e.conv.decl.name B').ret
          (memberStmt { m with own := own' } e.mem e.conv.decl.name B')

/-- `MemberFlat.Statement` follows from the compiled code of the member (`MemberCode.Statement`)
and the open Flat run of that code (`MemberRun.Statement`). -/
theorem memberFlat_of_pieces {o : Compile.Options} (hcode : MemberCode.Statement o)
    (hrun : MemberRun.Statement o) : MemberFlat.Statement o := by
  intro m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
  obtain ⟨own', hown, B', hB', lfn, hret, E, hM⟩ := hcode m out P calleeSems imps hpart hc hroot hB hI e he j fn hj hn
  refine ⟨_, lfn, _, E, hM, ?_⟩
  rw [hret]
  exact hrun m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn own' hown B' hB'

/-- `MemberPre.Statement` follows from `MemberFlat.Statement`: the open Flat run of the function's
body lifts to the open Lin call of the function in the view of the body's simulation
(`OpenEndsAt.oreturns`), whose guard the guard before the passes gives, and which returns and calls
its imports as the call before the passes does (`SameOwn`), so the Flat run's clock and end are
the call's. -/
theorem memberPre_of_flat {o : Compile.Options} (hflat : MemberFlat.Statement o) : MemberPre.Statement o := by
  intro m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
    oracle ws rp h w vs env hE f hf
  obtain ⟨fimps, lfn, body, E, hM, hall⟩ :=
    hflat m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
  have hlen := (Part.impsPre_moved hB hI).2.1
  have S := Part.viewTab_sameOwn (m := m) hlen
  obtain ⟨G, hA, hz, hrun⟩ := hall oracle ws rp h w vs env hE f hf
  refine ⟨G, hA, hz, fun so root bytes hsz hG => ?_⟩
  have own := SameOwn.ownAt_entry (Nat.le_add_right P.base j) G (rootFill h root bytes) w
    (P.blocksAt j (e.conv.cArgs ws rp) h so root)
  obtain ⟨n, R, hend⟩ := hrun so root bytes hsz
  obtain ⟨hret, hmeet, hsep⟩ := R.oreturns hM E (Part.viewTab_data hlen) (S.apartWhile own hG)
  obtain ⟨hle, hans⟩ := hend hsep
  exact ⟨_, _, S.oreturns (Nat.le_add_right _ _) hret, S.callsMeet own hmeet, hle, hans⟩

/-- Piece P2c-place: in a member part that the build accepts, the open call of the function of an
export's name in the allocated view, from a frame `f` with the interface's C argument words in
their registers, has a placement of its blocks that meets the guard `OApartSafeWhile`, and at
every such placement the run writes no shared byte (`SharedApart`). Before the passes, from every
frame that the function's entry map relates to `f` and that is zero where the entry zeroes, each
call of an import lends bytes of the run's blocks (`CallsLend`) at every placement whose run meets
the guard `OApartSafeWhile` with no ranges. Two placements that meet the guard of the allocated
view give the caller the same outcome. It is open. -/
def MemberPlace.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ e ∈ m.exports, ∀ j fn, P.passes.p[j]? = some fn → P.name j = e.conv.decl.name →
      ∀ oracle ws rp h w vs env, IfaceEntry P.k e.conv ws rp h vs env →
      ∀ f, ArgsAt P.k (e.conv.cArgs ws rp) f →
      let I := imps.map (Export.imp P.k)
      let cargs := e.conv.cArgs ws rp
      let V := viewP P.out P.passes
      let entry := fun (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8) =>
        linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j cargs h so root)
      let guarded := fun (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8) =>
        root.size = (Sel.calleeFn V (P.base + j)).data ∧
        OApartSafeWhile Millipede.X64.costModel V I oracle (entry so root bytes) (P.shared j cargs)
      (∃ so root bytes, guarded so root bytes) ∧
      (∀ so root bytes, guarded so root bytes →
        SharedApart V I oracle (entry so root bytes) (P.shared j cargs)) ∧
      (∀ G, RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0) G f →
        (∀ y ∈ P.zerosAt.getD (P.base + j) [], G y = 0) →
        ∀ so root bytes, root.size = (Sel.calleeFn V (P.base + j)).data →
        let pre := linEntry (P.base + j) G (rootFill h root bytes) w (P.blocksAt j cargs h so root)
        OApartSafeWhile Millipede.X64.costModel P.viewPre (P.impsPre imps) oracle pre [] →
        CallsLend Millipede.X64.costModel P.viewPre (P.impsPre imps) oracle pre) ∧
      ∀ so root bytes so' root' bytes' o₁ clk₁ o₂ clk₂, guarded so root bytes → guarded so' root' bytes' →
        OReturns Millipede.X64.costModel V I oracle (P.base + j) f (rootFill h root bytes) w
          (P.blocksAt j cargs h so root) o₁ clk₁ →
        OReturns Millipede.X64.costModel V I oracle (P.base + j) f (rootFill h root' bytes') w
          (P.blocksAt j cargs h so' root') o₂ clk₂ →
        endOf (P.lent j cargs) h ((P.passes.p[j]?.map (·.ret.length)).getD 0) o₂ =
          endOf (P.lent j cargs) h ((P.passes.p[j]?.map (·.ret.length)).getD 0) o₁

/-- `MemberLin.Statement` follows from its two pieces. At each placement that meets the guard of
the allocated view, `Part.apartPre` carries the guard to the view before the passes, where
`MemberPlace.Statement` gives the lending and with it the plain guard (`OApartSafeWhile.apart`);
`MemberPre.Statement` returns there within the body's steps, and `Part.allocCall` carries the
return, the imports' preconditions and the lending to the allocated view. The
answer's clock is the largest among the guarded placements, which exists because every clock is
within the body's steps, and every placement gives the same outcome (`MemberPlace.Statement`);
every answer's clock is that of a guarded placement, by `oreturns_unique` at its own placement. -/
theorem memberLin_of_pieces {o : Compile.Options} (hpre : MemberPre.Statement o)
    (hpl : MemberPlace.Statement o) : MemberLin.Statement o := by
  intro m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
  obtain ⟨hmov, hlen, hS⟩ := Part.impsPre_moved hB hI
  have hne : P.passes.p ≠ [] := fun h0 => by simp [h0] at hj
  intro oracle ws rp hp w vs env hE
  -- one guarded placement of the allocated view returns within the body's steps with the result
  have run_at : ∀ f, ArgsAt P.k (e.conv.cArgs ws rp) f → ∀ so root bytes,
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
      OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (linEntry (P.base + j) f (rootFill hp root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) hp so root))
        (P.shared j (e.conv.cArgs ws rp)) →
      ∃ o' clk, OReturns Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
          (P.base + j) f (rootFill hp root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) hp so root) o' clk ∧
        CallsMeet Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
          (linEntry (P.base + j) f (rootFill hp root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) hp so root)) ∧
        CallsLend Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
          (linEntry (P.base + j) f (rootFill hp root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) hp so root)) ∧
        clk ≤ (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
          Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps ∧
        (w.halted = false → IfaceAnswers e.conv ((m.own.sem oracle (calleeSems oracle)).get e.mem env w)
          (ws.take e.conv.words) rp hp
          (endOf (P.lent j (e.conv.cArgs ws rp)) hp ((P.passes.p[j]?.map (·.ret.length)).getD 0) o')) := by
    intro f hf so root bytes hsz hG
    obtain ⟨G, hA, hz, hall⟩ := hpre m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
      oracle ws rp hp w vs env hE f hf
    have PL := hpl m out P calleeSems imps hpart hc hroot hB hI hsafe e he j fn hj hn oracle ws rp hp w vs env hE f hf
    -- the guard before the passes, the lending there, the return there and its carry back
    have hGpre := Part.apartPre hB.compiled.run hne hlen hmov hS hA hz hG (PL.2.1 so root bytes ⟨hsz, hG⟩).writes
    have hLpre := PL.2.2.1 G hA hz so root bytes hsz hGpre
    obtain ⟨o', clk, hret, hmeet, hle, hans⟩ := hall so root bytes hsz
      (hGpre.apart hLpre fun _ => WritesApartWhile.nil)
    obtain ⟨clk', hle', hret', hmeet', hlend'⟩ := Part.allocCall hB.compiled.run hne hlen hmov hS hA hz hret hmeet hLpre
    exact ⟨o', clk', hret', hmeet', hlend', Nat.le_trans hle' hle, hans⟩
  refine ⟨?_, fun o clk ha => ?_⟩
  · -- the answer of the guarded placement with the largest clock, whose outcome every other gives
    obtain ⟨⟨so, root, bytes, hsz, hG⟩, hshared, -, hsame⟩ := hpl m out P calleeSems imps hpart hc hroot hB hI
      hsafe e he j fn hj hn oracle ws rp hp w vs env hE _ hE.args
    let guardedClock := fun c => ∃ so root bytes o₀,
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
      OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (linEntry (P.base + j) (Flat.Frame.ofList vs) (rootFill hp root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) hp so root))
        (P.shared j (e.conv.cArgs ws rp)) ∧
      OReturns Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (P.base + j) (Flat.Frame.ofList vs) (rootFill hp root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) hp so root) o₀ c
    have hbound : ∀ c, guardedClock c → c ≤ _ := fun c ⟨so, root, bytes, o₀, hsz, hG, hr⟩ => by
      obtain ⟨o', clk', hret', -, -, hle, -⟩ := run_at _ hE.args so root bytes hsz hG
      exact (oreturns_unique hr hret').2.2.1 ▸ hle
    obtain ⟨o₀, clk₀, hret₀, -, -, -, -⟩ := run_at _ hE.args so root bytes hsz hG
    obtain ⟨c, ⟨so, root, bytes, o₀, hsz, hG, hret₀⟩, hmax⟩ :=
      Nat.exists_greatest_of_le _ hbound ⟨clk₀, so, root, bytes, o₀, hsz, hG, hret₀⟩
    refine ⟨endOf (P.lent j (e.conv.cArgs ws rp)) hp ((P.passes.p[j]?.map (·.ret.length)).getD 0) o₀,
      c, _, hE.args, ⟨so, root, bytes, hsz, hG, o₀, hret₀⟩, fun so' root' bytes' hsz' hG' => ?_⟩
    obtain ⟨o', clk', hret', hmeet', hlend, -, -⟩ := run_at _ hE.args so' root' bytes' hsz' hG'
    have hsh := hshared so' root' bytes' ⟨hsz', hG'⟩
    have hend := hsame so root bytes so' root' bytes' o₀ c o' clk' ⟨hsz, hG⟩ ⟨hsz', hG'⟩ hret₀ hret'
    exact ⟨o', clk', hmax clk' ⟨so', root', bytes', o', hsz', hG', hret'⟩, hret', hmeet', hlend, hsh, hend.symm⟩
  · -- an answer is the answer at its own placement
    obtain ⟨f, hf, ⟨so, root, bytes, hsz, hG, o₀, hret₀⟩, hall⟩ := ha
    obtain ⟨o₁, clk₁, hret₁, -, -, hle, hans⟩ := run_at f hf so root bytes hsz hG
    obtain ⟨o', clk', -, hret', -, -, -, rfl⟩ := hall so root bytes hsz hG
    obtain ⟨-, -, hc₀, -⟩ := oreturns_unique hret₁ hret₀
    obtain ⟨hb, hw, -, hr⟩ := oreturns_unique hret₁ hret'
    refine ⟨hc₀ ▸ hle, fun hrun => ?_⟩
    rw [endOf_congr hb hw hr]; exact hans hrun

end Millipede.Comp.X64
