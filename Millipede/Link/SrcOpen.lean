module

public import Millipede.Link.SrcRet
public import Millipede.Link.FlatOpen
public import Millipede.Link.SrcDom
public import Millipede.Link.SrcRoot

@[expose] public section

/-!
# One call of an export in the open semantics

A module's open Flat run executes a call of an import in one step through the import's hook, which
writes the meaning's result words to the caller's destination slots and takes the memory and the
world from the meaning's outcome. When the import is seen before allocation as `im.before E` of a
compiled export `im` of some source (`ImpSrc`), and every pair of the entry map `E` pins a parameter
slot to its C argument register (`EntryPin`), the hook answers for the callee's Core body as the
lowering's call case needs (`HookSound`). The callee's block pushed by the call has the lowering's
hypotheses, so the parameter words meet the safety precondition `SafePre`, and the import's
contract then gives its precondition, the Core result's world, a cost within the Core steps, every
byte kept, and the Core value where the callee's tail mode puts it.

The exporter's side runs the export's body from its own block. A C caller enters the function with
no Flat `call` pushing its block, so the root block of the start is the function's block, and the
lowering's simulation from that block (`Flat.lowerEntry`) in the open run setting of the module's
imports is an open Flat run that, while the live blocks stay apart, makes each access in a live
block, meets each import's precondition, and ends with the Core result returned as words.

Theorem map:
- `ReachLG.onextN`: a judgment of the lowering in the open run setting is an open Flat run.
- `openEndsAt_of`: the open Flat run of an export's body from its root block ends (`OpenEndsAt`)
  with the Core result (`CoreOut`), by `Flat.lowerEntry`, `ReachLG.onextN` and
  `ExportSrc.retAt_of_tq`.
- `fenvRel_argsDenote` and `mhyp_importArgs`: the callee frame's parameter slots hold words that
  denote the callee's environment and meet `SafePre`, from the frame relation and safety in `MHyp`.
- `cArgWords_wordKinds`, `slotArgs_reverse` and `agree_slotArgs`: those words in C's order, held
  in the argument registers of a frame, agree with the callee frame at every pinned pair.
- `ImpSrc.hookSound`: the hook of `im.before E` answers for the source's body, from
  `mhyp_importArgs`, `agree_slotArgs` and `movedArgs_agree`, `Imp.ReadsAt`, `ImpSrc.pre`,
  `ImpSrc.core`, `Exp.exec_world`/`Exp.exec_val` and `ExportSrc.tq_of_retAt` (SrcRet.lean).
- `OpenEndsAt.sepH`: the open Flat run of a function's body keeps its blocks apart up to its end
  when the open Lin call of the function does (`OApartWhile`) and every import's stack holds its
  function's data block, by `Lin.orel_run`, `Lin.run_strip`, `sepAt_of_rel` and `RetTail.step`.
- `OpenEndsAt.oreturns`: the open Lin call then ends with the Flat run's outcome and meets its
  imports' preconditions, by `OpenEndsAt.sepH`, `Lin.call_oreturns` and `Lin.call_callsMeet`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The words in the `n` frame slots of `f` from slot `FR` on, last slot first. A callee keeps
its word parameters in these slots, and this list holds their words in the order of the
parameters. This is data. -/
def slotArgs (f : Frame) (n : Nat) : List UInt64 := (List.range n).reverse.map fun i => f (FR + i)

theorem slotArgs_succ (f : Frame) (n : Nat) : slotArgs f (n + 1) = f (FR + n) :: slotArgs f n := by
  simp [slotArgs, List.range_succ]

theorem slotArgs_length (f : Frame) (n : Nat) : (slotArgs f n).length = n := by simp [slotArgs]

/-- A frame that represents the parameters `ps`, each a one-word scalar kept in a frame slot, holds
in its parameter slots words that denote them as parameters passed by value. Parameter `j` sits in
the slot after the later parameters' slots, which is the head of `slotArgs`. -/
theorem fenvRel_argsDenote {h : Heap} {f : Frame} {wp : Nat → Bool} :
    ∀ {ps : List Ty} (env : Env ps) (o j : Nat) (S : List SI),
      (∀ i, i < ps.length → wp (j + i) = true ∧ (ps.getD i .unit).wordTy = true) →
      FEnvRel f env (paramLocs wp ps o j) S →
      ArgsDenote h env (wordKinds ps) (slotArgs f ps.length)
  | _, .nil, _, _, _, _, _ => by simp [ArgsDenote, wordKinds, slotArgs]
  | _, .cons (t := t) (varTypes := ts) v env, o, j, S, hw, hf => by
    have h0 := hw 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    have hn : slotsIn (paramLocs wp ts (o + t.size) (j + 1)) = ts.length := slotsIn_paramLocs _ _ _ _
    simp only [paramLocs, h0.1, ite_true, FEnvRel, hn] at hf
    simp only [List.length_cons, slotArgs_succ]
    refine ⟨?_, fenvRel_argsDenote env _ _ _ (fun i hi => ?_) hf.2⟩
    · -- the head parameter's word is in its slot, as `SlotRel` reads it
      obtain ⟨-, -, -, hW⟩ := hf.1
      exact ⟨h0.2, (wordsRel_one (Ty.wordTy_slotN h0.2)).1 hW⟩
    · have := hw (i + 1) (by simp; omega)
      simpa [show j + (i + 1) = j + 1 + i by omega] using this

/-- An export whose parameters are words kept in frame slots takes one argument word per
parameter. -/
theorem ExportSrc.SlotWords.words {src : ExportSrc} (slots : src.SlotWords) :
    src.words = src.fn.params.length := by
  rw [ExportSrc.words, slots.byValue]
  generalize src.fn.params = ps
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    simp only [wordKinds, List.map_cons, List.sum_cons] at ih ⊢
    (rw [ih]; simp [ParamKind.words]; omega)

/-- The importer's side of a call of an import: at the entry of a call of the export with source
`src`, whose parameters are words kept in frame slots, where the callee has the lowering's
hypotheses in its block at `base`, the callee frame's parameter slots hold words that denote the
callee's environment, and those words meet the safety precondition `SafePre`, because the
lowering's hypotheses include the body's safety from that environment. The frame relation of the
callee's slot-resident parameters gives the words (`fenvRel_argsDenote`). -/
theorem mhyp_importArgs {run : RunSetting} {src : ExportSrc} (slots : src.SlotWords) {bl : Blocks}
    {tm : Tl} {shape : FrameShape} {base d : Nat} {penv : Env src.fn.params} {f : Frame}
    {h : Heap} {w : World} (H : MHyp run bl src.fn.body tm (shape.callee src.fn.body base) d penv f h w) :
    ArgsDenote h penv src.kinds ((slotArgs f src.fn.params.length).take src.words) ∧
      SafePre src run.oracle (slotArgs f src.fn.params.length) h w := by
  have hd : ArgsDenote h penv src.kinds ((slotArgs f src.fn.params.length).take src.words) := by
    rw [slots.words, List.take_of_length_le (by simp [slotArgs_length]), slots.byValue]
    refine fenvRel_argsDenote penv 0 0 _ (fun i hi => ?_) H.sl.rel
    have hp := slots.inSlots i hi
    simp only [Exp.wordParam, Bool.and_eq_true] at hp
    exact ⟨by simpa using slots.inSlots i hi, hp.1.2⟩
  exact ⟨hd, ⟨⟨penv, hd, Exp.safe_of_safeArgs _ _ _ _ H.safe⟩⟩⟩

/-- The C argument words of parameters passed by value are their first words in reverse, because a
Core function lists its parameters last first. -/
theorem cArgWords_wordKinds : ∀ (ps : List Ty) (ws : List UInt64),
    cArgWords (wordKinds ps) ws = (ws.take ps.length).reverse
  | [], _ => rfl
  | _ :: ps, ws => by
    have ih := cArgWords_wordKinds ps (ws.drop 1)
    simp only [wordKinds, List.map_cons, cArgWords, ParamKind.words] at ih ⊢
    rw [ih]
    cases ws <;> simp

/-- The parameter words of a frame in C's order: parameter `i`'s word is in slot `FR + i`. -/
theorem slotArgs_reverse (f : Frame) (n : Nat) :
    (slotArgs f n).reverse = (List.range n).map fun i => f (FR + i) := by
  simp [slotArgs, List.map_reverse]

/-- The pair `p` of an entry map pins one of `q` word parameters: parameter `i` in slot `FR + i` at
the location of argument register `i`, with `k` preserved register locations. -/
def EntryPin (k q : Nat) (p : Nat × Nat) : Prop :=
  FR ≤ p.1 ∧ p.1 - FR < q ∧ p.2 = k + Compile.x64Args.getD (p.1 - FR) 0

/-- A frame that holds the parameter words of frame `f` in C's order in the argument registers
agrees with `f` under every entry map whose pairs are pins. -/
theorem agree_slotArgs {k q : Nat} {E : RegAlloc.LocMap} {f g : Frame}
    (hE : ∀ p ∈ E, EntryPin k q p) (hA : ArgsAt k (slotArgs f q).reverse g) : RegAlloc.Agree E f g := by
  intro p hp
  obtain ⟨h1, h3, h2⟩ := hE p hp
  obtain ⟨py, px⟩ := p
  simp only at h1 h3 h2 ⊢
  obtain ⟨y, rfl⟩ : ∃ y, py = FR + y := ⟨py - FR, by omega⟩
  simp only [Nat.add_sub_cancel_left] at h3 h2
  rw [h2, hA y (by simp [slotArgs_length]; omega)]
  simp [slotArgs_reverse]

/-- Some list of words, read as a frame, holds up to six argument words in their pinned locations,
because the six argument locations are distinct and lie below `k + 16`. -/
theorem argsAt_list (k : Nat) (ws : List UInt64) (hl : ws.length ≤ 6) :
    ∃ vs : List UInt64, ArgsAt k ws (Frame.ofList vs) := by
  have hinj : ∀ i, i < 6 → ∀ j, j < 6 → Compile.x64Args.getD i 0 = Compile.x64Args.getD j 0 →
      i = j := by decide
  have h16 : ∀ j, j < 6 → Compile.x64Args.getD j 0 < 16 := by decide
  -- location `x` holds the word of the argument pinned there
  let F : Nat → UInt64 := fun x => ws.getD (((List.range ws.length).find?
    fun i => k + Compile.x64Args.getD i 0 == x).getD 0) 0
  refine ⟨(List.range (k + 16)).map F, fun j hj => ?_⟩
  have hlt : k + Compile.x64Args.getD j 0 < k + 16 := by have := h16 j (by omega); omega
  have hr := List.getElem?_range hlt
  obtain ⟨i, hi⟩ : ∃ i, (List.range ws.length).find?
      (fun i => k + Compile.x64Args.getD i 0 == k + Compile.x64Args.getD j 0) = some i :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_range.2 hj, by simp⟩)
  have hil : i < ws.length := List.mem_range.1 (List.mem_of_find?_eq_some hi)
  have hij : i = j := hinj i (by omega) j (by omega) (by simpa using List.find?_some hi)
  subst hij
  simp only [List.getD_eq_getElem?_getD] at hr hi
  simp [F, Frame.ofList, List.getD_eq_getElem?_getD, hr, hi, List.getElem?_eq_getElem hj]

/-- The hook of the import `im.before E` seen before allocation, where `im` is a compiled export
with source `src` (`ImpSrc`) that reads its argument words only at the locations of the entry map
`E`, every pair of which pins a parameter to its C argument register, answers for a call of `src`'s
body (`HookSound`). At the call the callee frame's slots hold words that meet the safety
precondition (`mhyp_importArgs`). A frame `vs'` that holds their C words in the argument registers
agrees with the callee frame at `E`, so `im` gives the same outcome, cost and precondition on both,
and the import's contract gives the precondition, the cost and the outcome on `vs'`: a cost within
the Core body's steps under the x64 cost model, which `run` uses, the Core result's world, and in a
running world every byte kept and the value by the return convention, which the converse
`ExportSrc.tq_of_retAt` turns into the lowering's postcondition for the callee. -/
theorem ImpSrc.hookSound {k : Nat} {src : ExportSrc} {im : Imp} (hI : ImpSrc k src im)
    {E : RegAlloc.LocMap} {n : Nat} (hr : im.ReadsAt E n)
    (hpin : ∀ p ∈ E, EntryPin k src.fn.params.length p) (hwords : src.fn.params.length ≤ 6)
    {run : RunSetting} (hcm : run.costModel = Millipede.X64.costModel) :
    HookSound run src.fn.body (calleeTm src.fn.body) (calleeRetOps src.fn.body)
      ((im.before E).hook run.oracle) := by
  intro bl shape penv vs h w H
  -- the callee frame's parameter words meet the safety precondition
  obtain ⟨hd, hpre⟩ := mhyp_importArgs hI.slot H
  have hset : slotArgs ((Frame.ofList vs).set BP (bl.push (callFrame src.fn.body).data).cur.base)
      src.fn.params.length = slotArgs (Frame.ofList vs) src.fn.params.length := by
    simp only [slotArgs, List.map_inj_left]
    intro i _; exact Frame.set_ne _ _ (by simp [BP, FR])
  rw [hset] at hd hpre
  let ws := slotArgs (Frame.ofList vs) src.fn.params.length
  have hc : cArgWords src.kinds ws = ws.reverse := by
    rw [hI.slot.byValue, cArgWords_wordKinds, List.take_of_length_le (by simp [ws, slotArgs_length])]
  -- a frame `vs'` holding the C words in the argument registers
  obtain ⟨vs', hA⟩ := argsAt_list k ws.reverse (by simp [ws, slotArgs_length]; omega)
  have hA' : ArgsAt k (cArgWords src.kinds ws) (Frame.ofList vs') := hc ▸ hA
  -- it agrees with the callee frame at the entry map's locations
  have hLA : LocsAgree E (movedArgs E vs) vs' := movedArgs_agree (agree_slotArgs hpin hA)
  have hmean : im.mean run.oracle (movedArgs E vs) h w = im.mean run.oracle vs' h w :=
    hr.mean _ _ _ _ _ hLA
  have hcore := hI.core run.oracle ws h w vs' penv hA' hd (Exp.safe_of_safeArgs _ _ _ _ H.safe) H.notHalted
  rw [← hmean] at hcore
  have hworld : (src.fn.body.exec run.oracle .nil run.costModel .nil .copy penv w).world =
      (src.fn.body.denote run.oracle .nil penv w).2 := Exp.exec_world _ _ _ _ _
  have hval : (src.fn.body.exec run.oracle .nil run.costModel .nil .copy penv w).val =
      (src.fn.body.denote run.oracle .nil penv w).1 := Exp.exec_val _ _ _ _ _
  refine ⟨hr.pre _ _ _ _ _ (fun p hp => (hLA p hp).symm) (hI.pre run.oracle ws h w vs' hpre hA'),
    by show (im.mean _ _ _ _).world = _; rw [hcore.world, hworld],
    by
      rw [hcm]
      exact le_of_eq_of_le (hr.cost _ _ _ _ _ hLA) (hI.cost run.oracle ws h w vs' penv hA' hd (Exp.safe_of_safeArgs _ _ _ _ H.safe)),
    fun hrun a _ => hcore.keeps hrun _, fun hrun => ?_⟩
  -- the value by the return convention gives the lowering's postcondition
  obtain ⟨fr, hret, hq⟩ := src.tq_of_retAt hI.slot.wordRet _ _ (hcore.rets hrun)
  exact ⟨fr, hret, by rw [hval]; exact hq⟩

/-! ## The exporter's side -/

/-- A judgment of the lowering in the open run setting of the imports `imps` is an open Flat run.
Each of its states before the end, if the blocks stayed apart up to it (`Flat.SepH`), accesses
memory in a live block and meets the precondition of the import it calls, and if the blocks stayed
apart up to the end, the end equals a state meeting `P` up to the clock, with a clock at most that
state's. -/
theorem ReachLG.onextN {costModel : CostModel} {oracle : Oracle}
    {imps : Flat.Callee → Option Imp} {s : Flat.State} {P : Flat.State → Prop}
    (h : Flat.ReachLG (openRun costModel oracle imps) s P) :
    ∃ n, (∀ m, m < n → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m s →
        Flat.AccIn (onextN costModel imps oracle m s) ∧
        ((onextN costModel imps oracle m s).world.halted = false →
          ∀ (im : Imp) (args : List Operand) (d : Nat),
            impCall imps (onextN costModel imps oracle m s) = some (im, args, d) →
            im.pre oracle (args.map (Operand.eval (onextN costModel imps oracle m s).frame))
              (onextN costModel imps oracle m s).mem (onextN costModel imps oracle m s).world)) ∧
      (Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n s → ∃ s',
        Flat.eraseClock (onextN costModel imps oracle n s) = Flat.eraseClock s' ∧
        (onextN costModel imps oracle n s).clock ≤ s'.clock ∧ P s') := by
  obtain ⟨n, hm, he⟩ := h
  refine ⟨n, fun m hlt hsep => ?_, fun hsep => ?_⟩
  · -- the hooked run is the open run, and a hooked call is a call of an import
    obtain ⟨hacc, hpre⟩ := hm m hlt hsep
    rw [onextN_eq_stepHN]
    refine ⟨hacc, fun hw im args d hc => ?_⟩
    have hc' := hookAt_hooks oracle imps (Flat.stepHN costModel oracle (Imp.hooks oracle imps) m s)
    rw [hc] at hc'
    exact hpre hw _ _ _ hc'
  · rw [onextN_eq_stepHN]; exact he hsep

/-- The open Flat run from `s₀` of the imports `imps` reaches, after `n` steps, the end of a call
whose pending return writes the operands `ops` into frame `saved` at slot `d`, as long as the live
blocks stay apart (`Flat.SepH`). This is proof-only evidence. -/
structure OpenEndsAt (costModel : CostModel) (imps : Flat.Callee → Option Imp) (oracle : Oracle)
    (s₀ : Flat.State) (ops : List Operand) (d : Nat) (saved : Frame) (n : Nat) : Prop where
  /-- every state before the end makes its memory access, if any, inside a live block -/
  acc : ∀ m, m < n → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m s₀ →
    Flat.AccIn (onextN costModel imps oracle m s₀)
  /-- every call of an import before the end, in a running world, meets the import's precondition -/
  callsMeet : ∀ m (im : Imp) (args : List Operand) (d' : Nat), m < n →
    Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m s₀ →
    (onextN costModel imps oracle m s₀).world.halted = false →
    impCall imps (onextN costModel imps oracle m s₀) = some (im, args, d') →
    im.pre oracle (args.map (Operand.eval (onextN costModel imps oracle m s₀).frame))
      (onextN costModel imps oracle m s₀).mem (onextN costModel imps oracle m s₀).world
  /-- the run has halted, or it has finished the body with only the pending return left -/
  ends : Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n s₀ →
    (onextN costModel imps oracle n s₀).world.halted = true ∨
      ((onextN costModel imps oracle n s₀).cur = .skip ∧
        (onextN costModel imps oracle n s₀).kont = [.ret ops d saved])

/-- The outcome `out` of a call of an export with source `src` gives the Core result `r` of its
body: the outcome's world is the result's, and when that world is running the outcome holds the
result's value by the return convention (`ExportSrc.RetAt`). This is proof-only evidence. -/
structure CoreOut (src : ExportSrc) (r : Out src.fn.ret.carrier) (out : Outcome) : Prop where
  /-- the outcome's world is the Core result's -/
  world : out.world = r.world
  /-- a running outcome holds the value -/
  running : r.world.halted = false → src.RetAt r.val out

/-- The open Flat run of an export's body from its own block, the root block of `start`, ends with
every access in a live block and every call of an import meeting its precondition (`OpenEndsAt`),
and its end, within the Core body's steps, gives the body's Core result (`CoreOut`), as long as the
live blocks stay apart. The body is the code `Flat.lowerEntry` runs, because the callee of a plain
call of a word-returning function starts with `.block BP` and runs the body in mode `calleeTm`;
`ReachLG.onextN` reads the simulation as an open Flat run, and the simulation's postcondition is
the return convention (`ExportSrc.retAt_of_tq`). -/
theorem openEndsAt_of {src : ExportSrc} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    {start : Millipede.Start} {env : Env src.fn.params} {G : Frame} {w : World}
    (R : Flat.RootEntry (openRun Millipede.X64.costModel oracle imps) src.fn.body start env G w)
    (d : Nat) (saved : Frame) :
    ∃ n, OpenEndsAt Millipede.X64.costModel imps oracle
        (Lin.callState ((calleeOf src.fn.name src.fn.body).body) (calleeRetOps src.fn.body) d saved G start.heap w
          (Blocks.start start)) (calleeRetOps src.fn.body) d saved n ∧
      (Flat.SepH (openRun Millipede.X64.costModel oracle imps) (Imp.hooks oracle imps) n
          (Lin.callState ((calleeOf src.fn.name src.fn.body).body) (calleeRetOps src.fn.body) d saved G start.heap w
            (Blocks.start start)) →
        let s := onextN Millipede.X64.costModel imps oracle n
          (Lin.callState ((calleeOf src.fn.name src.fn.body).body) (calleeRetOps src.fn.body) d saved G start.heap w
            (Blocks.start start))
        s.clock ≤ (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb
            env w).steps ∧
          CoreOut src (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb
            env w) ⟨(calleeRetOps src.fn.body).map (·.eval s.frame), s.mem, s.world⟩) := by
  -- the export's body is the code the root lowering runs
  have hwr := R.wordRet
  have hcode : (calleeOf src.fn.name src.fn.body).body = Flat.rootCode src.fn.body := by
    simp [calleeOf, Flat.rootCode, calleeTm, hwr]
  have hsim := Flat.lowerEntry _ src.fn.body start env G w [.ret (calleeRetOps src.fn.body) d saved] 0 R
  obtain ⟨n, hm, he⟩ := ReachLG.onextN hsim
  simp only [Lin.callState, hcode]
  refine ⟨n, ⟨fun m hlt hs => (hm m hlt hs).1, fun m im args d' hlt hs hw hc => (hm m hlt hs).2 hw im args d' hc,
    fun hs => ?_⟩, fun hs => ?_⟩ <;> obtain ⟨s', he', hcl, hw', hcl', hend⟩ := he hs <;>
    have hsw := congrArg Flat.State.world he' <;> have hsc := congrArg Flat.State.cur he' <;>
    have hsk := congrArg Flat.State.kont he' <;> have hsf := congrArg Flat.State.frame he' <;>
    have hsm := congrArg Flat.State.mem he' <;>
    simp only [Flat.eraseClock] at hsw hsc hsk hsf hsm
  · -- the end is halted or back at the pending return
    rcases hend with hh | ⟨h1, h2, -⟩
    · exact Or.inl (by rw [hsw, hw']; exact hh)
    · exact Or.inr ⟨by rw [hsc, h1], by rw [hsk, h2]⟩
  · -- the clock, the world and the value by the return convention
    refine ⟨Nat.le_trans hcl (by simpa [openRun] using hcl'), hsw.trans hw', fun hrun => ?_⟩
    rcases hend with hh | ⟨-, -, -, -, hq, -⟩
    · exact absurd (hrun.symm.trans hh) Bool.false_ne_true
    rw [hsf, hsm, hsw]
    exact src.retAt_of_tq hwr s'.world hq

/-! ## The guard of the open Lin call gives the Flat run's guard -/

/-- Popping a block keeps the reachable blocks apart, because they are among those before. -/
theorem Blocks.Sep.pop {b : Blocks} (h : b.Sep) : b.pop.Sep := by
  unfold Blocks.pop
  split
  · exact h
  · rename_i c cs hs
    obtain ⟨hp, hw⟩ := h
    simp only [Blocks.reach, Blocks.live, hs] at hp hw
    refine ⟨?_, fun blk hb => hw blk ?_⟩
    · simp only [Blocks.reach, Blocks.live]
      exact (List.pairwise_cons.1 hp).2
    · simp only [Blocks.reach, Blocks.live, List.mem_cons, List.mem_append] at hb ⊢
      grind

/-- The continuation of a Flat state that runs a function's body ends with the pending return of
the call, or the return has been taken and the state has nothing left to run. -/
def RetTail (ops : List Operand) (d : Nat) (saved : Frame) (s : Flat.State) : Prop :=
  (∃ pre, s.kont = pre ++ [.ret ops d saved]) ∨ (s.kont = [] ∧ s.cur = .skip)

/-- One open Flat step keeps `RetTail`, and a step to an empty continuation either stutters or
takes the pending return, which pops the running block. -/
theorem RetTail.step {costModel : CostModel} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    {ops : List Operand} {d : Nat} {saved : Frame} {s : Flat.State} (h : RetTail ops d saved s) :
    RetTail ops d saved (onext costModel imps oracle s) ∧
      ((onext costModel imps oracle s).kont = [] →
        onext costModel imps oracle s = s ∨
          ((onext costModel imps oracle s).cur = .skip ∧
            (onext costModel imps oracle s).blocks = s.blocks.pop)) := by
  unfold Comp.X64.onext
  by_cases hw : s.world.halted = true
  · simp only [hw, ite_true]; exact ⟨h, fun _ => by simp⟩
  simp only [hw, Bool.false_eq_true, ite_false]
  cases hc : impCall imps s with
  | some x =>
    -- a hooked call finishes its statement and keeps the continuation
    obtain ⟨im, args, d'⟩ := x
    have hcur : s.cur ≠ .skip := by intro h0; simp [impCall, h0] at hc
    rcases h with ⟨pre, hk⟩ | ⟨-, hk⟩
    · refine ⟨.inl ⟨pre, by simpa [Imp.flatExec] using hk⟩, fun he => ?_⟩
      simp [Imp.flatExec, hk] at he
    · exact absurd hk hcur
  | none =>
    -- a Flat step pushes or pops the head of the continuation
    simp only
    obtain ⟨cur, kont, f, m, w, c, b⟩ := s
    rcases h with ⟨pre, hk⟩ | ⟨hk, hc'⟩ <;> simp only at hk <;> subst hk
    · cases cur <;> rcases pre with _ | ⟨hd, tl⟩ <;> (try cases hd) <;> simp [Flat.exec1, RetTail] <;>
        first | grind | (split <;> simp_all <;> exact ⟨_ :: tl, rfl⟩)
    · simp only at hc'; subst hc'; simp [Flat.exec1, RetTail]

/-- A matched continuation that ends with a pending return has a suspended Lin activation. -/
theorem matchK_stack_ne {P : Lin.Prog} {f : Nat} {k : List Kont} {pc : Nat} {stk : List Lin.Act}
    (h : Lin.MatchK P f k pc stk) :
    ∀ {pre : List Kont} {ops : List Operand} {d : Nat} {saved : Frame},
      k = pre ++ [.ret ops d saved] → stk ≠ [] := by
  induction h with
  | stop _ => intro pre _ _ _ hk; cases pre <;> simp at hk
  | seq _ _ ih | loop _ _ _ ih =>
    intro pre _ _ _ hk
    cases pre with
    | nil => simp at hk
    | cons x xs => simp only [List.cons_append, List.cons.injEq] at hk; exact ih hk.2
  | ret => intro _ _ _ _ _; simp
  | jmp _ _ ih => exact ih

/-- A Flat state related to a Lin state that meets the open guard `OSepAt` meets the Flat run's
guard, when every import's stack holds the data block of its function in the program. The blocks
are the same on both sides, and a hooked call is a call of an import at the related Lin state, whose
pushed block is the callee function's data. -/
theorem sepAt_of_rel {P : Lin.Prog} {I : ImpMap} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    (hM : Lin.ImpsMatch P imps I)
    (hdata : ∀ g im gf, I g = some im → P.funs[g]? = some gf → gf.data ≤ im.stack)
    {s : Flat.State} {t : Lin.State} (hR : Lin.Rel P s t) (hS : OSepAt P I t) :
    Flat.SepAt (Imp.hooks oracle imps) s := by
  refine ⟨hR.blocks ▸ hS.1, ?_⟩
  have hc := hR.cur
  unfold Flat.HookSep
  split
  · rename_i name fr body ret args d data hcur
    intro hw hsome
    obtain ⟨im, him⟩ : ∃ im, imps ⟨name, fr, body, ret⟩ = some im := by
      simpa [Imp.hooks, Option.isSome_iff_exists] using hsome
    rw [hcur] at hc
    obtain ⟨g, gf, hcall, hgf, -, -, -, hdat⟩ := hc.call
    have hI : I g = some im := by rw [hM.same _ _ _ _ _ _ _ _ _ _ hc hcall, him]
    obtain ⟨fn', hf', hi'⟩ := hcall.fetch1
    rw [← hR.blocks]
    exact hS.2 (by rw [hR.world]; exact hw) im args d (impAt_eq_some.2 ⟨fn', g, hf', hi', hI⟩) data
      (hdat ▸ hdata g im gf hI hgf)
  · trivial

/-- `Flat.SepH` of the open run setting is the guard at each of the first open Flat states. -/
theorem sepH_open {costModel : CostModel} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    {n : Nat} {s : Flat.State} :
    Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n s ↔
      ∀ k, k ≤ n → Flat.SepAt (Imp.hooks oracle imps) (onextN costModel imps oracle k s) := by
  simp only [Flat.SepH, onextN_eq_stepHN]; rfl

/-- The open Flat run of a function's body keeps the live blocks apart up to its end, when the open
Lin call of the function does: if the open Lin call from the same frame, memory, world and blocks
meets the guard `OSepAt` at every state while its calls of imports meet their preconditions
(`OApartWhile`), and every import's stack holds its function's data block, then the Flat run of an
`OpenEndsAt` meets `Flat.SepH` up to its end.
The proof is by induction on the Flat steps. Up to step `m` the run is guarded, so its accesses lie
in live blocks and the Lin run follows it (`Lin.orel_run`) to a state related to step `m + 1`.
While the body's pending return is still in the continuation, that state is a state of the Lin call
under the extra activation (`run_strip`), every call of an import before it is one the Flat run makes
under its guard, so it meets the import's precondition, and `OApartWhile` gives the guard there,
which `sepAt_of_rel` carries to the Flat state. Once the return is taken, the state only pops a
block or stutters (`RetTail.step`). -/
theorem OpenEndsAt.sepH {costModel : CostModel} {P : Lin.Prog} {I : ImpMap}
    {imps : Flat.Callee → Option Imp} {oracle : Oracle} {g : Nat} {fn : Lin.Fn} {body : Stmt}
    (hM : Lin.ImpsMatch P imps I) (E : Lin.EntryCode P g fn body) {jf jpc : Nat}
    (hJ : Lin.CodeAt P jf jpc [.jmp jpc]) {d : Nat} {saved f : Frame} {h : Heap} {w : World}
    {b : Blocks} {n : Nat}
    (R : OpenEndsAt costModel imps oracle (Lin.callState body fn.ret d saved f h w b) fn.ret d saved n)
    (hdata : ∀ g im gf, I g = some im → P.funs[g]? = some gf → gf.data ≤ im.stack)
    (hA : OApartWhile costModel P I oracle (linEntry g f h w b)) :
    Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n
      (Lin.callState body fn.ret d saved f h w b) := by
  let s₀ := Lin.callState body fn.ret d saved f h w b
  let a : Lin.Act := ⟨jf, jpc, saved, d⟩
  -- every state of the Flat run keeps the pending return or has taken it
  have htail : ∀ i, RetTail fn.ret d saved (onextN costModel imps oracle i s₀) := by
    intro i
    induction i with
    | zero => exact .inl ⟨[], rfl⟩
    | succ i ih => rw [Lin.onextN_succ']; exact ih.step.1
  -- the guard holds at every state up to the end, by induction on the steps
  rw [sepH_open]
  suffices key : ∀ m, m ≤ n → ∀ k, k ≤ m →
      Flat.SepAt (Imp.hooks oracle imps) (onextN costModel imps oracle k s₀) from key n (Nat.le_refl n)
  intro m
  induction m with
  | zero =>
    intro _ k hk
    obtain rfl : k = 0 := by omega
    have hG : OSepAt P I (linEntry g f h w b) :=
      hA 0 _ rfl fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)
    exact sepAt_of_rel hM hdata (Lin.rel_entry E hJ d saved f h w b) hG
  | succ m ih =>
    intro hm k hk
    have hS := ih (by omega)
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact hS k (by omega)
    obtain rfl : k = m + 1 := by omega
    -- the guard up to step `m` puts the accesses in live blocks, so the Lin call follows the run
    have hsep : ∀ i, i ≤ m → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) i s₀ :=
      fun i hi => sepH_open.2 fun j hj => hS j (by omega)
    have hmem : ∀ i, i < m + 1 → Lin.MemIn (onextN costModel imps oracle i s₀) :=
      fun i hi => Flat.memIn_of_accIn (R.acc i (by omega) (hsep i (by omega)))
    obtain ⟨k, u, hu, hR, hcalls⟩ := Lin.orel_run (costModel := costModel) (oracle := oracle) hM
      (m + 1) s₀ _ (Lin.rel_entry E hJ d saved f h w b) hmem
    rcases htail (m + 1) with ⟨pre, hk⟩ | ⟨hk, -⟩
    · -- the pending return is still there: the Lin state is one of the call under `a`, whose
      -- earlier calls of imports are the Flat run's, made under its guard
      obtain ⟨v, hv, rfl⟩ := Lin.run_strip (a := a) hJ k _ u hu (.inl (matchK_stack_ne hR.kont hk))
      have hG : OSepAt P I v := hA k v hv fun i x im args d' hi hx hxw hix => by
        obtain ⟨j, hj, hc, hRj⟩ := hcalls i (x.under a) (im, args, d') hi
          (Lin.orun_under a i _ x hx) hxw hix
        have hpre := R.callsMeet j im args d' (by omega) (hsep j (by omega))
          (by rw [← hRj.world]; exact hxw) hc
        rw [← hRj.frame, ← hRj.mem, ← hRj.world] at hpre
        exact hpre
      exact sepAt_of_rel hM hdata hR hG
    · -- the return is taken: the state stutters or pops a block
      have hstep := (htail m).step (costModel := costModel) (imps := imps) (oracle := oracle)
      rw [← Lin.onextN_succ'] at hstep
      rcases hstep.2 hk with he | ⟨hc, hb⟩
      · rw [he]; exact hS m (Nat.le_refl m)
      · refine ⟨hb ▸ Blocks.Sep.pop (hS m (Nat.le_refl m)).1, ?_⟩
        unfold Flat.HookSep; rw [hc]; trivial

/-- The open Lin call of a function whose body's open Flat run ends (`OpenEndsAt`) ends with the
Flat run's outcome and clock, and every call of an import that it makes meets the import's
precondition, when the call keeps its blocks apart as `OApartWhile` says and every import's stack
holds its function's data block. `OpenEndsAt.sepH` gives the Flat run's guard up to its end, which
removes the guard from `OpenEndsAt`, and `Lin.call_oreturns` and `Lin.call_callsMeet` lift the run. -/
theorem OpenEndsAt.oreturns {costModel : CostModel} {P : Lin.Prog} {I : ImpMap}
    {imps : Flat.Callee → Option Imp} {oracle : Oracle} {g : Nat} {fn : Lin.Fn} {body : Stmt}
    (hM : Lin.ImpsMatch P imps I) (E : Lin.EntryCode P g fn body) {jf jpc : Nat}
    (hJ : Lin.CodeAt P jf jpc [.jmp jpc]) {d : Nat} {saved f : Frame} {h : Heap} {w : World}
    {b : Blocks} {n : Nat}
    (R : OpenEndsAt costModel imps oracle (Lin.callState body fn.ret d saved f h w b) fn.ret d saved n)
    (hdata : ∀ g im gf, I g = some im → P.funs[g]? = some gf → gf.data ≤ im.stack)
    (hA : OApartWhile costModel P I oracle (linEntry g f h w b)) :
    let s' := onextN costModel imps oracle n (Lin.callState body fn.ret d saved f h w b)
    OReturns costModel P I oracle g f h w b ⟨fn.ret.map (·.eval s'.frame), s'.mem, s'.world⟩ s'.clock ∧
      CallsMeet costModel P I oracle (linEntry g f h w b) := by
  have hS := sepH_open.1 (R.sepH hM E hJ hdata hA)
  have hsep : ∀ i, i ≤ n → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) i
      (Lin.callState body fn.ret d saved f h w b) := fun i hi => sepH_open.2 fun j hj => hS j (by omega)
  have hmem := fun i (hi : i < n) => Flat.memIn_of_accIn (R.acc i hi (hsep i (by omega)))
  have hend := R.ends (hsep n (Nat.le_refl n))
  exact ⟨Lin.call_oreturns hM E hJ d saved f h w b n hmem hend,
    Lin.call_callsMeet hM E hJ d saved f h w b n hmem hend
      fun i im args d' hi hw hc => R.callsMeet i im args d' hi (hsep i (by omega)) hw hc⟩

end Millipede.Comp.X64
