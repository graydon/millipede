module

public import Millipede.Link.BuildISim.Sim
public import Millipede.Link.BuildISim.Lock
public import Millipede.Link.BuildISim.Imps
public import Millipede.Link.BuildISim.OpenEnds

@[expose] public section

/-!
# A member's open call through the passes

The function that a member part compiles for its member is called by a caller in another module
in the allocated view, from a frame that holds the C argument words in their registers. The body's
simulation speaks of the view before the passes, where the function reads the same words from the
frame its entry map relates to the allocated one, and where each import reads the words that the
allocation would move into its registers (`impsBefore`). The passes are open refinements
(`Part.allocCall`, `Part.apartPre`), so a realization before the passes is one after them.

`MemberLin.Statement` splits along that route into two pieces. `MemberPre.Statement` is proved
from `MemberFlat.Statement`, which is open, and `MemberPlace.Statement` is open. `MemberPre.Statement`
is the realization before the passes: from every frame related to the caller's, the open call
returns within the body's steps with the member's result. `MemberPlace.Statement` holds the facts of
the allocated view that the passes do not carry: some placement of the blocks meets the guard, the
guard gives the run's guard without its clauses on lent bytes and writes, the run lends and writes
as its contract allows, and every placement's run ends alike.

## Theorem map

- `endOf_congr`: two ends that `oreturns_unique` equates give the same outcome to the caller.
- `Part.impsPre_moved`: allocation moves the imports of the view before the passes to the machine
  imports, from `Part.impsBefore_moved` and `impsReadSig_of` over `ImpsAt.shapes`.
- `memberPre_of_flat`: `MemberPre.Statement` from `MemberFlat.Statement`, the open Flat run of the
  function's body, lifted to the open Lin call by `OpenEndsAt.oreturns`.
- `memberLin_of_pieces`: `MemberLin.Statement` from the two pieces, through `Part.apartPre` and
  `Part.allocCall` at each placement and `oreturns_unique` for the answer's clock and outcome.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The imports of a compiled part's view before the passes: the machine imports `imps`, each
reading the words that the allocation moves to its entry map's locations. This is data. -/
noncomputable def Part.impsPre (P : Part) (imps : List Export) : List Imp :=
  impsBefore P.passes.maps (imps.map (Export.imp P.k))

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
theorem Part.impsPre_moved {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Mod.Sig}
    {out : Mod.Out} {P : Part} (B : PartBuilt o m sigs out P)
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
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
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

/-- Piece P2c-flat: in a member part that the build accepts, when every member meets its
obligations, the function of an export's name in the view before the passes is the compiled Flat
statement `body` followed by `ret` (`Lin.EntryCode`), its calls of imports call the imports
`Part.impsPre` that the Flat callees `fimps` name (`Lin.ImpsMatch`), and every import's stack holds
its stub's data. For every frame `f` with the interface's C argument words in their registers there
is a frame `G` that the function's entry map relates to `f`, zero where the entry zeroes, from which
the open Flat run of `body` ends (`OpenEndsAt`) at every placement of the blocks; when the blocks
stay apart up to the end, the end's clock is within the steps of the member's body and, from a
running world, the end holds the member's result. It is open. -/
def MemberFlat.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ e ∈ m.exports, ∀ B, m.own.body e.mem = some B → ∀ j fn, P.passes.p[j]? = some fn →
      P.name j = e.conv.decl.name →
      ∃ (fimps : Flat.Callee → Option Imp) (lfn : Lin.Fn) (body : Flat.Stmt),
        Lin.EntryCode P.viewPre (P.base + j) lfn body ∧ Lin.ImpsMatch P.viewPre fimps (P.impsPre imps) ∧
        (∀ g im gf, Imp.ofList (P.impsPre imps) g = some im → P.viewPre.funs[g]? = some gf →
          gf.data ≤ im.stack) ∧
        ∀ oracle ws rp h w vs env, IfaceEntry P.k e.conv ws rp h vs env →
        ∀ f, ArgsAt P.k (e.conv.cArgs ws rp) f →
        ∃ G, RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0) G f ∧
          (∀ y ∈ P.zerosAt.getD (P.base + j) [], G y = 0) ∧
          ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
            root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
            let s₀ := Lin.callState body lfn.ret 0 G G (rootFill h root bytes) w
              (P.blocksAt j (e.conv.cArgs ws rp) h so root)
            ∃ n, OpenEndsAt Millipede.X64.costModel fimps oracle s₀ lfn.ret 0 G n ∧
              (Flat.SepH (openRun Millipede.X64.costModel oracle fimps) (Imp.hooks oracle fimps) n s₀ →
                let s := onextN Millipede.X64.costModel fimps oracle n s₀
                s.clock ≤ (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
                  Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps ∧
                (w.halted = false → IfaceAnswers e.conv ((m.own.sem oracle (calleeSems oracle)).get e.mem env w)
                  (ws.take e.conv.words) rp h
                  (endOf (P.lent j (e.conv.cArgs ws rp)) h ((P.passes.p[j]?.map (·.ret.length)).getD 0)
                    ⟨lfn.ret.map (·.eval s.frame), s.mem, s.world⟩)))

/-- `MemberPre.Statement` follows from `MemberFlat.Statement`: the open Flat run of the function's
body lifts to the open Lin call of the function (`OpenEndsAt.oreturns`), which keeps its blocks
apart by `OApartWhile`, so the Flat run's clock and end are the call's. -/
theorem memberPre_of_flat {o : Compile.Options} (hflat : MemberFlat.Statement o) : MemberPre.Statement o := by
  intro m sigs out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
    oracle ws rp h w vs env hE f hf
  obtain ⟨fimps, lfn, body, E, hM, hdata, hall⟩ :=
    hflat m sigs out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
  obtain ⟨G, hA, hz, hrun⟩ := hall oracle ws rp h w vs env hE f hf
  refine ⟨G, hA, hz, fun so root bytes hsz hG => ?_⟩
  obtain ⟨n, R, hend⟩ := hrun so root bytes hsz
  obtain ⟨hret, hmeet, hsep⟩ := R.oreturns hM E hdata hG
  obtain ⟨hle, hans⟩ := hend hsep
  exact ⟨_, _, hret, hmeet, hle, hans⟩

/-- Piece P2c-place: in a member part that the build accepts, the open call of the function of an
export's name in the allocated view, from a frame `f` with the interface's C argument words in
their registers, has a placement of its blocks that meets the guard `OApartSafeWhile`. At every
such placement the run also meets the guard `OApartWhile`, each call of an import lends bytes of
the run's blocks (`CallsLend`), and the run writes no shared byte (`SharedApart`). Two placements
that meet the guard give the caller the same outcome. It is open. -/
def MemberPlace.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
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
        OApartWhile Millipede.X64.costModel V I oracle (entry so root bytes) ∧
        CallsLend Millipede.X64.costModel V I oracle (entry so root bytes) ∧
        SharedApart V I oracle (entry so root bytes) (P.shared j cargs)) ∧
      ∀ so root bytes so' root' bytes' o₁ clk₁ o₂ clk₂, guarded so root bytes → guarded so' root' bytes' →
        OReturns Millipede.X64.costModel V I oracle (P.base + j) f (rootFill h root bytes) w
          (P.blocksAt j cargs h so root) o₁ clk₁ →
        OReturns Millipede.X64.costModel V I oracle (P.base + j) f (rootFill h root' bytes') w
          (P.blocksAt j cargs h so' root') o₂ clk₂ →
        endOf (P.lent j cargs) h ((P.passes.p[j]?.map (·.ret.length)).getD 0) o₂ =
          endOf (P.lent j cargs) h ((P.passes.p[j]?.map (·.ret.length)).getD 0) o₁

/-- `MemberLin.Statement` follows from its two pieces. At each placement that meets the guard of
the allocated view, `MemberPlace.Statement` gives the plain guard, which `Part.apartPre` carries to
the view before the passes; `MemberPre.Statement` returns there within the body's steps, and
`Part.allocCall` carries the return and the imports' preconditions to the allocated view. The
answer's clock is the largest among the guarded placements, which exists because every clock is
within the body's steps, and every placement gives the same outcome (`MemberPlace.Statement`);
every answer's clock is that of a guarded placement, by `oreturns_unique` at its own placement. -/
theorem memberLin_of_pieces {o : Compile.Options} (hpre : MemberPre.Statement o)
    (hpl : MemberPlace.Statement o) : MemberLin.Statement o := by
  intro m sigs out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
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
        clk ≤ (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
          Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps ∧
        (w.halted = false → IfaceAnswers e.conv ((m.own.sem oracle (calleeSems oracle)).get e.mem env w)
          (ws.take e.conv.words) rp hp
          (endOf (P.lent j (e.conv.cArgs ws rp)) hp ((P.passes.p[j]?.map (·.ret.length)).getD 0) o')) := by
    intro f hf so root bytes hsz hG
    obtain ⟨G, hA, hz, hall⟩ := hpre m sigs out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn
      oracle ws rp hp w vs env hE f hf
    have hG' := ((hpl m sigs out P calleeSems imps hpart hc hroot hB hI hsafe e he j fn hj hn
      oracle ws rp hp w vs env hE f hf).2.1 so root bytes ⟨hsz, hG⟩).1
    obtain ⟨o', clk, hret, hmeet, hle, hans⟩ := hall so root bytes hsz
      (Part.apartPre hB.compiled.run hne hlen hmov hS hA hz hG')
    obtain ⟨clk', hle', hret', hmeet'⟩ := Part.allocCall hB.compiled.run hne hlen hmov hS hA hz hret hmeet
    exact ⟨o', clk', hret', hmeet', Nat.le_trans hle' hle, hans⟩
  refine ⟨?_, fun o clk ha => ?_⟩
  · -- the answer of the guarded placement with the largest clock, whose outcome every other gives
    obtain ⟨⟨so, root, bytes, hsz, hG⟩, hfacts, hsame⟩ := hpl m sigs out P calleeSems imps hpart hc hroot hB hI
      hsafe e he j fn hj hn oracle ws rp hp w vs env hE _ hE.args
    let guardedClock := fun c => ∃ so root bytes o₀,
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
      OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (linEntry (P.base + j) (Flat.Frame.ofList vs) (rootFill hp root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) hp so root))
        (P.shared j (e.conv.cArgs ws rp)) ∧
      OReturns Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (P.base + j) (Flat.Frame.ofList vs) (rootFill hp root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) hp so root) o₀ c
    have hbound : ∀ c, guardedClock c → c ≤ _ := fun c ⟨so, root, bytes, o₀, hsz, hG, hr⟩ => by
      obtain ⟨o', clk', hret', -, hle, -⟩ := run_at _ hE.args so root bytes hsz hG
      exact (oreturns_unique hr hret').2.2.1 ▸ hle
    obtain ⟨o₀, clk₀, hret₀, -, -, -⟩ := run_at _ hE.args so root bytes hsz hG
    obtain ⟨c, ⟨so, root, bytes, o₀, hsz, hG, hret₀⟩, hmax⟩ :=
      Nat.exists_greatest_of_le _ hbound ⟨clk₀, so, root, bytes, o₀, hsz, hG, hret₀⟩
    refine ⟨endOf (P.lent j (e.conv.cArgs ws rp)) hp ((P.passes.p[j]?.map (·.ret.length)).getD 0) o₀,
      c, _, hE.args, ⟨so, root, bytes, hsz, hG, o₀, hret₀⟩, fun so' root' bytes' hsz' hG' => ?_⟩
    obtain ⟨o', clk', hret', hmeet', -, -⟩ := run_at _ hE.args so' root' bytes' hsz' hG'
    obtain ⟨-, hlend, hsh⟩ := hfacts so' root' bytes' ⟨hsz', hG'⟩
    have hend := hsame so root bytes so' root' bytes' o₀ c o' clk' ⟨hsz, hG⟩ ⟨hsz', hG'⟩ hret₀ hret'
    exact ⟨o', clk', hmax clk' ⟨so', root', bytes', o', hsz', hG', hret'⟩, hret', hmeet', hlend, hsh, hend.symm⟩
  · -- an answer is the answer at its own placement
    obtain ⟨f, hf, ⟨so, root, bytes, hsz, hG, o₀, hret₀⟩, hall⟩ := ha
    obtain ⟨o₁, clk₁, hret₁, -, hle, hans⟩ := run_at f hf so root bytes hsz hG
    obtain ⟨o', clk', -, hret', -, -, -, rfl⟩ := hall so root bytes hsz hG
    obtain ⟨-, -, hc₀, -⟩ := oreturns_unique hret₁ hret₀
    obtain ⟨hb, hw, -, hr⟩ := oreturns_unique hret₁ hret'
    refine ⟨hc₀ ▸ hle, fun hrun => ?_⟩
    rw [endOf_congr hb hw hr]; exact hans hrun

end Millipede.Comp.X64
