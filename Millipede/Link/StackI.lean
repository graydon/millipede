module

public import Millipede.Link.IfaceImp
public import Millipede.Link.SrcStack
public import Millipede.Link.EntryStart

@[expose] public section

/-!
# The stack of a module compiled by interface

A module compiled by interface counts each call of an import at the stack bytes its interface
declares (`IfaceDecl.stackCeil`) and each call of one of its own members at that member's
`Exp.callStack` under the stacks of the members it calls (`ModSrcI.stacks`). This file proves that
the compiled code stays within those counts: an export's recorded stack is within the declared
`stackCeil` of its interface when its member's count is, and the root's open stack bound is within
`LibRootI.stackBound`. It reads two facts of the body-free build's shape, which are stated here as
the fields of `BuildIStackFacts`: the number of the compiled function of each member, and that a
function's bound before the passes is within the count of its body under the bounds of its callees.

## Theorem map

- `Exp.ownStackBytesSig_mono`, `Exp.callStack_mono`: the counts grow with the callees' stacks.
- `FLib.need_le_stacks`: a bound on each member of a library that is within its body's count under
  the bounds of its callees, and within the declared stack at each import, is within
  `FLib.stacks`. The proof is an induction over the library, with the monotonicity above.
- `Flat.lowerM_callBytesSig`: the lowering keeps the Flat call measure in which a call of a hooked
  name counts its hook within `Exp.ownStackBytesSig`, when each call by signature's callee stack
  covers its target's hook or frame (`Exp.StackHooksSig`). The proof of the build's facts reads
  it with each function's symbol hooked at its bound.
- `ImpsIface.stack_le`: the import of each interface's name has its stack within the interface's
  `stackCeil`.
- `Part.export_stack_le`, `Part.root_openBound_le`: after the passes, an export's stack and the
  entry function's open bound are within their bound before the passes (`viewP_needsOpen_le`,
  `needsOpen_words`).
- `BuildIStackFacts.need_le_stacks` feeds both headline theorems: each member's bound before the
  passes is within `ModSrcI.stacks` (`FLib.need_le_stacks`, `ImpsIface.stack_le`).
- `BuildIStackFacts.export_stack_le`: the stack of an export is within its member's
  `ModSrcI.stacks`, so within `stackCeil` when the member's count is, as `ModuleSimI` asks.
- `BuildIStackFacts.root_openBound_le`: the root's open bound is within `LibRootI.stackBound`.
-/

namespace Millipede

variable {fnSigs : List FSig}

/-! ## The counts grow with the callees' stacks -/

/-- Stack environment `a` gives each member at most the bytes that `b` gives it. -/
def StackEnv.Le (a b : StackEnv fnSigs) : Prop := ∀ (s : FSig) (m : FMem s fnSigs), a.get m ≤ b.get m

/-- A pulled stack environment reads each member at its image. -/
@[simp] theorem StackEnv.get_pull {fnSigs' : List FSig} (stacks : StackEnv fnSigs') :
    ∀ {fnSigs : List FSig} (fnRen : FRen fnSigs fnSigs') {s : FSig} (m : FMem s fnSigs),
      (stacks.pull fnRen).get m = stacks.get (fnRen.get m)
  | _, .cons _ _, _, .here => rfl
  | _, .cons _ fnRen, _, .there m => StackEnv.get_pull stacks fnRen m

/-- Pulling keeps the order of stack environments. -/
theorem StackEnv.Le.pull {fnSigs' : List FSig} {a b : StackEnv fnSigs'} (h : a.Le b)
    (fnRen : FRen fnSigs fnSigs') : (a.pull fnRen).Le (b.pull fnRen) := fun _ m => by
  simp only [StackEnv.get_pull]; exact h _ _

/-- Pulling through a renaming into a list extended at its head skips the head. -/
@[simp] theorem StackEnv.pull_weaken {s' : FSig} {fnSigs' : List FSig} (n : Nat)
    (stacks : StackEnv fnSigs') (fnRen : FRen fnSigs fnSigs') :
    (StackEnv.cons (s := s') n stacks).pull fnRen.weaken = stacks.pull fnRen := by
  induction fnRen with
  | nil => rfl
  | cons m fnRen ih => simp [FRen.weaken, StackEnv.pull, StackEnv.get, ih]

/-- The stack environment that gives each member the bytes `need` gives it. -/
def StackEnv.tabulate : (fnSigs : List FSig) → (∀ {s : FSig}, FMem s fnSigs → Nat) → StackEnv fnSigs
  | [], _ => .nil
  | _ :: fnSigs, need => .cons (need .here) (StackEnv.tabulate fnSigs fun m => need m.there)

@[simp] theorem StackEnv.get_tabulate :
    ∀ {fnSigs : List FSig} (need : ∀ {s : FSig}, FMem s fnSigs → Nat) {s : FSig} (m : FMem s fnSigs),
      (StackEnv.tabulate fnSigs need).get m = need m
  | _ :: _, _, _, .here => rfl
  | _ :: _, need, _, .there m => StackEnv.get_tabulate (fun m => need (.there m)) m

/-- The stack bytes of the calls inside a term grow with its callees' stacks. -/
theorem Exp.ownStackBytesSig_mono (frameModel : FrameModel) {a b : StackEnv fnSigs} (h : a.Le b)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    e.ownStackBytesSig frameModel a ≤ e.ownStackBytesSig frameModel b := by
  induction e <;> simp only [Exp.ownStackBytesSig] <;> grind [StackEnv.Le]

/-- The stack bytes of one call grow with its callees' stacks. -/
theorem Exp.callStack_mono (frameModel : FrameModel) {a b : StackEnv fnSigs} (h : a.Le b) {s : FSig}
    (body : Exp fnSigs s.params s.ret) :
    body.callStack frameModel a ≤ body.callStack frameModel b := by
  have := Exp.ownStackBytesSig_mono frameModel h body
  simp only [Exp.callStack]; omega

/-! ## Bounds within a library's stacks -/

/-- Each import of a library, as a member of the library. -/
def FLib.liftImp {importSigs : List FSig} :
    {fnSigs : List FSig} → FLib importSigs fnSigs → {s : FSig} → FMem s importSigs → FMem s fnSigs
  | _, .nil, _, i => i
  | _, .cons L _ _ _ _, _, i => .there (L.liftImp i)

/-- A bound `need` on the stack of each member of library `L` is within the library's stacks under
the imports' stacks `stacks`, when it is within the import's declared bytes at each import and
within each body's `Exp.callStack` under `need` itself at each own member. The proof is an induction
over the library: a member's body calls only members before it, which the induction bounds, and
`Exp.callStack` grows with its callees' stacks. -/
theorem FLib.need_le_stacks (frameModel : FrameModel) {importSigs : List FSig} (stacks : StackEnv importSigs) :
    ∀ {fnSigs : List FSig} (L : FLib importSigs fnSigs) (need : ∀ {s : FSig}, FMem s fnSigs → Nat),
      (∀ {s : FSig} (i : FMem s importSigs), need (L.liftImp i) ≤ stacks.get i) →
      (∀ {s : FSig} (m : FMem s fnSigs) (B : BodyAt fnSigs s), L.body m = some B →
        need m ≤ B.body.callStack frameModel ((StackEnv.tabulate fnSigs need).pull B.fnRen)) →
      (StackEnv.tabulate fnSigs need).Le (L.stacks frameModel stacks)
  | _, .nil, need, himp, _ => fun _ i => by simpa [FLib.liftImp, FLib.stacks] using himp i
  | _, .cons L _ _ fnRen b, need, himp, hown => by
    -- the members before the head are within the library's stacks by the induction
    have ih : (StackEnv.tabulate _ fun m => need m.there).Le (L.stacks frameModel stacks) :=
      FLib.need_le_stacks frameModel stacks L (fun m => need m.there)
      (fun i => himp i)
      (fun m B hB => by
        have := hown m.there B.weaken (by simp [FLib.body, hB])
        simpa [BodyAt.weaken, StackEnv.tabulate] using this)
    intro _ m
    cases m with
    | here =>
      -- the head's body is counted under its callees' bounds, within their stacks
      have h := hown .here ⟨_, fnRen.weaken, b⟩ rfl
      simp only [StackEnv.tabulate, StackEnv.pull_weaken] at h
      simp only [StackEnv.get_tabulate, FLib.stacks, StackEnv.get]
      exact Nat.le_trans h (Exp.callStack_mono frameModel (ih.pull fnRen) b)
    | there m =>
      have := ih _ m
      simpa [FLib.stacks, StackEnv.get] using this

end Millipede

namespace Millipede.Flat

variable {fnSigs : List FSig}

/-! ## The lowering within the counts, each callee at a hooked bound -/

/-- Every call of a term whose callee's name `hooks` maps to a number charges at least that number,
under the callee stacks `stacks` and the call targets `targets`. A call by body charges its callee's
frame, block and body, as `Exp.ownStackBytesSig` does. A call by signature charges `stacks`' bytes
for its callee, which cover the hook of the target's symbol, or the frame the call pushes when the
symbol has no hook. This is proof-only evidence. -/
def _root_.Millipede.Exp.StackHooksSig (frameModel : FrameModel) (hooks : String → Option Nat)
    (stacks : StackEnv fnSigs) (targets : List CallTarget) :
    {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.StackHooksSig frameModel hooks stacks targets ∧ e₂.StackHooksSig frameModel hooks stacks targets
  | _, _, .ite _ e₁ e₂ => e₁.StackHooksSig frameModel hooks stacks targets ∧ e₂.StackHooksSig frameModel hooks stacks targets
  | _, _, .match_ _ eE eO => eE.StackHooksSig frameModel hooks stacks targets ∧ eO.StackHooksSig frameModel hooks stacks targets
  | _, _, .extMut _ _ kont => kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    match hooks name with
    | some s => s ≤ frameModel.frame (frameWords (calleeWords body)) +
        8 * ((8 * ps.length + 8 + r.size + body.ownData + 7) / 8) + body.ownStackBytesSig frameModel stacks
    | none => body.StackHooksSig frameModel hooks stacks targets
  | _, _, .put _ _ _ kont => kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .take (dflt := _) _ _ kont => kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .borrowShr _ body kont => body.StackHooksSig frameModel hooks stacks targets ∧ kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .borrowMut _ body kont => body.StackHooksSig frameModel hooks stacks targets ∧ kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .borrowMut2 _ body kont => body.StackHooksSig frameModel hooks stacks targets ∧ kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .assign _ _ kont => kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .case _ _ eP eQ => eP.StackHooksSig frameModel hooks stacks targets ∧ eQ.StackHooksSig frameModel hooks stacks targets
  | _, _, .callRefB (r := r) name _ body args kont =>
    (match hooks name with
     | some s => s ≤ frameModel.frame (frameWords (calleeWords body)) +
        8 * ((args.ptrBytes + 8 + r.size + body.ownData + 7) / 8) + body.ownStackBytesSig frameModel stacks
     | none => body.StackHooksSig frameModel hooks stacks targets) ∧ kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .loop _ _ _ c body kont =>
    c.StackHooksSig frameModel hooks stacks targets ∧ body.StackHooksSig frameModel hooks stacks targets ∧
      kont.StackHooksSig frameModel hooks stacks targets
  | _, _, .call (ps := ps) (r := r) m _ =>
    match hooks (targets.getD m.idx default).sym with
    | some s => s ≤ stacks.get m
    | none => frameModel.frame (sigFrame (targets.getD m.idx default).conv ps r) ≤ stacks.get m
  | _, _, .callRef (ps := ps) (r := r) m _ kont =>
    (match hooks (targets.getD m.idx default).sym with
     | some s => s ≤ stacks.get m
     | none => frameModel.frame (sigFrame (targets.getD m.idx default).conv ps r) ≤ stacks.get m) ∧
      kont.StackHooksSig frameModel hooks stacks targets
  | _, _, _ => True

/-- The hooked Flat call measure of lowered code is within Core's stack measure with own data under
the callee stacks `stacks`, when every hooked call charges at least its hook and every call by
signature at least its target's hook or frame (`Exp.StackHooksSig`). The proof follows
`lowerM_callBytes`; a hooked call counts its hook, and a call by signature its target's hook or the
frame it pushes. -/
theorem lowerM_callBytesSig (frameModel : FrameModel) (hooks : String → Option Nat)
    {stacks : StackEnv fnSigs} {targets : List CallTarget} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (hS : e.StackHooksSig frameModel hooks stacks targets) :
    ∀ (tm : Tl) (locs : List Loc) (n d : Nat),
      (lowerM (targets := targets) e tm ⟨locs, n, d⟩).callBytesH frameModel hooks ≤
        e.ownStackBytesSig frameModel stacks := by
  induction e <;> intro tm locs n d
  case call ps r req m args =>
    -- the call reaches its target's symbol, whose hook or frame the callee's stack covers
    simp only [Exp.StackHooksSig] at hS
    simp only [lowerM, Exp.ownStackBytesSig, callSigCode]
    generalize targets.getD m.idx default = tg at hS ⊢
    cases hh : hooks tg.sym <;> rw [hh] at hS <;>
      split <;> cases tm <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh] <;> omega
  case callRef ps os r u req m args k ihk =>
    -- the call reaches its target's symbol, whose hook or frame the callee's stack covers, and the
    -- continuation runs in the caller's frame
    simp only [Exp.StackHooksSig] at hS
    obtain ⟨hc, hk⟩ := hS
    have := ihk hk tm.up (.own (n + args.temps (targets.getD m.idx default).conv.wordParam 0) :: locs)
      (n + args.temps (targets.getD m.idx default).conv.wordParam 0 + r.size) d
    simp only [lowerM, Exp.ownStackBytesSig]
    generalize targets.getD m.idx default = tg at hc this ⊢
    cases hh : hooks tg.sym <;> rw [hh] at hc <;>
      split <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh] <;> omega
  case callB ps r name body _ ih =>
    simp only [Exp.StackHooksSig] at hS
    simp only [lowerM, Exp.ownStackBytesSig]
    cases hh : hooks name with
    | some s =>
      -- a hooked call counts its hook, within its Core charge
      rw [hh] at hS
      split <;> cases tm <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh] <;> omega
    | none =>
      -- an unhooked call: the callee's frame and block are within Core's charge on both paths
      rw [hh] at hS
      have := callee_frame_le_sret frameModel body
      have := callFrame_data_le body
      have := ih hS .none (callFrame body).paramLocs ((callFrame body).paramBytes + r.size)
        (callFrame body).paramBytes
      have := ih hS (.word (callFrame body).firstFree) (callFrame body).paramLocs
        ((callFrame body).paramBytes + r.size) (callFrame body).paramBytes
      split
      · rename_i hw
        have := callee_frame_le_word frameModel body (k := FR) (by
          simp only [Exp.wordRet, Bool.and_eq_true] at hw; exact hw.1)
        simp only [hw, ↓reduceIte, slotsIn_paramLocs, Nat.add_zero] at *
        cases tm <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh] at * <;> omega
      · rename_i hw
        simp only [Bool.not_eq_true] at hw
        simp only [hw, Bool.false_eq_true, ↓reduceIte, slotsIn_paramLocs] at *
        cases tm <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh, sretBody] at * <;> omega
  case let_ s _ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.StackHooksSig] at hS
    have h1 := ih₁ hS.1 .none locs (n + s.size) n
    have h1' := ih₁ hS.1 (.word (FR + slotsIn locs)) locs (n + s.size) n
    simp only [lowerM, Exp.ownStackBytesSig]
    split
    · have h2 := ih₂ hS.2 tm.up (.slot n (FR + slotsIn locs) s.slotN :: locs) (n + s.size) d
      split <;> simp only [Stmt.callBytesH, Stmt.callBytesH_of_cb, ldSlots_cb, implies_true] <;> omega
    · have := ih₂ hS.2 tm.up (.own n :: locs) (n + s.size) d
      simp only [Stmt.callBytesH]; omega
  case callRefB ps os r u name _ body args k ihb ihk =>
    -- a hooked callee counts its hook and an unhooked one its frame and block, both within Core's
    -- charge; the continuation runs in the caller's frame
    simp only [Exp.StackHooksSig] at hS
    obtain ⟨hb, hk⟩ := hS
    have := ihk hk tm.up (.own (n + args.temps body.wordParam 0) :: locs)
      (n + args.temps body.wordParam 0 + r.size) d
    have := ihk hk tm.up (.own (n + args.temps body.wordParam 0) :: locs)
      (n + args.temps body.wordParam 0) d
    cases hh : hooks name
    case some s =>
      rw [hh] at hb
      simp only [lowerM, Exp.ownStackBytesSig]
      cases hr : resPtr r <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
        (try split) <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh] at * <;> omega
    rw [hh] at hb
    have hfr : frameModel.frame (max (callOpsR r ps).length
        ((callRefFrame body args).firstFree + body.slotNeed)) ≤
          frameModel.frame (frameWords (calleeWords body)) := frameModel.mono (by
      have := callOpsR_length r ps; have := paramSlotW_ge_length ps
      have := body.slotNeed_le_slotWords; have := rlocs_le body args
      simp only [calleeWords, frameWords, FR, scratchWords] at *; omega)
    have h1 := callRefFrame_data_le body args
    have h2 := ihb hb (callTl r args) (callRefFrame body args).paramLocs
      ((callRefFrame body args).paramBytes + r.size) (callRefFrame body args).paramBytes
    simp only [lowerM, Exp.ownStackBytesSig]
    cases hr : resPtr r <;> simp only [hr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 h2 hfr ⊢ <;>
      (try split) <;>
      simp [Stmt.callBytesH, Stmt.callBytesH_of_cb, hh, sretBody] <;> omega
  case mk c args =>
    simp only [lowerM]
    split
    · rename_i hfc
      rw [Stmt.callBytesH_of_cb fun fm => mkCode?_callBytes fm hfc]; omega
    · (repeat' split) <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb]
  case borrowMut2 t u _ p body k ihb ihk =>
    simp only [Exp.StackHooksSig] at hS
    have := ihb hS.1 (borrowTl2 u t) (.ref (n + 8) :: .ref n :: locs) (n + 16 + u.size) (n + 16)
    have := ihk hS.2 tm.up (.own (n + 16) :: locs) (n + 16 + u.size) d
    simp [lowerM, Exp.ownStackBytesSig, Stmt.callBytesH, Stmt.callBytesH_of_cb, pairStore]; omega
  all_goals (try simp only [Exp.StackHooksSig] at hS)
  all_goals (try simp [lowerM, memArm, slotArm, restArm, Stmt.callBytesH, Stmt.callBytesH_of_cb, Exp.ownStackBytesSig])
  all_goals first | grind | (repeat' split) <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb] <;> grind

end Millipede.Flat

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## Imports within their interfaces' stacks -/

/-- The interface of member `i` of the signatures of interfaces `xs`. -/
def IfaceConv.at : (xs : List IfaceConv) → {s : FSig} → FMem s (IfaceConv.sigs xs) → IfaceConv
  | x :: _, _, .here => x
  | _ :: xs, _, .there i => IfaceConv.at xs i

/-- Imports that meet interfaces `xs` hold, for each interface, an import of its name whose stack
is within the interface's `stackCeil`, which `IfaceConv.stacks` gives it. -/
theorem ImpsIface.stack_le {k : Nat} {imps : List Export} :
    ∀ {xs : List IfaceConv} {sems : Oracle → FEnv (IfaceConv.sigs xs)}, ImpsIface k imps xs sems →
      ∀ {s : FSig} (i : FMem s (IfaceConv.sigs xs)),
        ∃ e ∈ imps, e.name = (IfaceConv.at xs i).decl.name ∧ (e.imp k).stack ≤ (IfaceConv.stacks xs).get i
  | _ :: _, _, ⟨⟨e, he, hn, hI⟩, _⟩, _, .here => ⟨e, he, hn, hI.stack⟩
  | _ :: _, _, ⟨_, h⟩, _, .there i => ImpsIface.stack_le h i

/-! ## Bounds after the passes within bounds before them -/

/-- The open bounds before the passes of the functions of compiled part `P`, with the imports
`imps`, under the x64 Linux frame model. -/
def Part.needsPre (P : Part) (imps : List Export) : List Nat :=
  needsOpen x64Linux.frameModel (imps.map (Export.imp P.k)) P.viewPre

/-- The stack of the export of a compiled module's function `j`, as an import of any module whose
frames start at slot `k`, is within the function's open bound before the passes. The stack the
export records is its open bound after the passes, a whole number of words (`needsOpen_words`),
which the passes keep within the bound before them (`viewP_needsOpen_le`). -/
theorem Part.export_stack_le {P : Part} (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    {imps : List Export} (hlen : imps.length = P.base) {j : Nat} {fn : Lin.Fn}
    (hfn : P.passes.p[j]? = some fn) (k : Nat) :
    (Export.imp k (P.exp imps j fn)).stack ≤ (P.needsPre imps).getD (P.base + j) 0 := by
  have hI : (imps.map (Export.imp P.k)).length = P.base := by simp [hlen]
  have hI8 : ∀ im ∈ imps.map (Export.imp P.k), 8 ∣ im.stack := by
    simp only [List.mem_map]
    rintro _ ⟨e, -, rfl⟩
    exact Export.imp_stack_dvd _ e
  have hfv : (viewP P.out P.passes).funs[P.base + j]? = some fn := by
    simp only [viewP]; rw [view_get]
    split
    · exact absurd ‹_› (Nat.not_lt.2 (Nat.le_add_right _ _))
    · simpa using hfn
  obtain ⟨w, hw⟩ := needsOpen_words (Compile.x64K P.o) (Compile.x64C P.o) hI8
    (by rw [hI]; exact Nat.le_add_right _ _) hfv
  have h1 := viewP_needsOpen_le run hI hfn
  have hw' : (needsOpen P.frameModel (imps.map (Export.imp P.k))
      (viewP P.out P.passes)).getD (P.base + j) 0 = 8 * (w + 1) := hw
  simp only [Export.imp, Part.exp, Part.sig, Part.needsPre]
  rw [hw']
  rw [hw'] at h1
  omega

/-- The open bound of the entry function of a compiled module that holds the root is within its
bound before the passes (`viewP_needsOpen_le`). -/
theorem Part.root_openBound_le {P : Part} (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (htop : P.s.top.isSome = true) {imps : List Export} (hlen : imps.length = P.base) :
    openBound P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (viewP P.out P.passes).main ≤
      (P.needsPre imps).getD (P.base + P.s.fns.length) 0 := by
  have hI : (imps.map (Export.imp P.k)).length = P.base := by simp [hlen]
  obtain ⟨fn, hfn⟩ := Part.top_fn run htop
  rw [Part.view_main run htop]
  exact viewP_needsOpen_le run hI hfn

/-! ## What the body-free build must give -/

/-- The facts about the shape of compiled part `P` of module `m` that the stack bounds read, which
the proof of the body-free build supplies. `fnIdx` is data: the number in the view of the module
(imports first) of the function that a call of each member reaches. The other fields are proof-only:
each import member reaches an import of its interface's name, the module's imports have distinct
names, and, with any imports `imps` whose stacks are whole words, each own member's function and
the entry function have open bounds before the passes within the counts of their bodies with each
callee counted at its own bound. -/
structure BuildIStackFacts (m : ModSrcI) (P : Part) where
  /-- the number in the view of the function that a call of each member reaches -/
  fnIdx : ∀ {s : FSig}, FMem s m.ownSigs → Nat
  /-- an import member reaches the import of its interface's name -/
  imp : ∀ {s : FSig} (i : FMem s m.importSigs), ∃ sg, P.out.imports[fnIdx (m.own.liftImp i)]? = some sg ∧
    sg.name = (IfaceConv.at m.imports i).decl.name
  /-- the module's imports have distinct names -/
  nodup : (P.out.imports.map (·.name)).Nodup
  /-- each own member's function has its bound before the passes within its body's count, each
  callee counted at its function's bound -/
  own : ∀ (imps : List Export), imps.length = P.base → ∀ {s : FSig} (mem : FMem s m.ownSigs)
    (B : BodyAt m.ownSigs s), m.own.body mem = some B →
    (P.needsPre imps).getD (fnIdx mem) 0 ≤ B.body.callStack x64Linux.frameModel
      ((StackEnv.tabulate m.ownSigs fun mem' => (P.needsPre imps).getD (fnIdx mem') 0).pull B.fnRen)
  /-- the entry function's bound before the passes is within the root's count, each callee counted
  at its function's bound -/
  root : ∀ (imps : List Export), imps.length = P.base → ∀ r, m.root = some r →
    (P.needsPre imps).getD (P.base + P.s.fns.length) 0 ≤ r.stackBound x64Linux.frameModel
      (StackEnv.tabulate m.ownSigs fun mem' => (P.needsPre imps).getD (fnIdx mem') 0)

/-- With imports `imps` that meet the module's interfaces, each member's function has its bound
before the passes within the member's `ModSrcI.stacks`. An import member's bound is its import's
stack (`needsOpen_imp`), the one import of the interface's name, which `ImpsIface` bounds by its
`stackCeil`; own members follow by `FLib.need_le_stacks`. -/
theorem BuildIStackFacts.need_le_stacks {m : ModSrcI} {P : Part} (F : BuildIStackFacts m P)
    {imps : List Export} (hlen : imps.length = P.base)
    (hnames : imps.map (·.name) = P.out.imports.map (·.name))
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    (hI : ImpsIface P.k imps m.imports calleeSems) :
    (StackEnv.tabulate m.ownSigs fun mem => (P.needsPre imps).getD (F.fnIdx mem) 0).Le m.stacks := by
  refine FLib.need_le_stacks _ _ m.own _ (fun i => ?_) (F.own imps hlen)
  -- the import the member reaches is the one of its interface's name, by distinct names
  obtain ⟨e, he, hn, hs⟩ := ImpsIface.stack_le hI i
  obtain ⟨sg, hsg, hsn⟩ := F.imp i
  obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem he
  have hgl : g < P.out.imports.length := by
    have := congrArg List.length hnames; simp only [List.length_map] at this; omega
  have hnd : (imps.map (·.name)).Nodup := hnames ▸ F.nodup
  have hgi : F.fnIdx (m.own.liftImp i) = g := by
    have hlt := (List.getElem?_eq_some_iff.1 hsg).1
    have h1 : (imps.map (·.name))[F.fnIdx (m.own.liftImp i)]? = some sg.name := by
      rw [hnames, List.getElem?_map, hsg]; rfl
    have h2 : (imps.map (·.name))[g]? = some imps[g].name := by simp [hg]
    rw [hsn, ← hn] at h1
    exact (List.Nodup.getElem?_inj (by simpa [hnames] using hlt) hnd).1 (h1.trans h2.symm)
  rw [hgi, Part.needsPre, needsOpen_imp _ P.viewPre (im := imps[g].imp P.k) (by simp [hg])]
  exact hs

/-- The stack of the export of a member, compiled as the function `j` that the member reaches,
is within the member's `ModSrcI.stacks`, with imports that meet the module's interfaces. So when
the member's count is within its interface's `stackCeil`, as `ModuleSimI` assumes of an export,
the export's stack is within `stackCeil`. -/
theorem BuildIStackFacts.export_stack_le {m : ModSrcI} {P : Part} (F : BuildIStackFacts m P)
    (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) {imps : List Export} (hlen : imps.length = P.base)
    (hnames : imps.map (·.name) = P.out.imports.map (·.name))
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    (hI : ImpsIface P.k imps m.imports calleeSems) {s : FSig} (mem : FMem s m.ownSigs) {j : Nat}
    (hj : F.fnIdx mem = P.base + j) {fn : Lin.Fn} (hfn : P.passes.p[j]? = some fn) (k : Nat) :
    (Export.imp k (P.exp imps j fn)).stack ≤ m.stacks.get mem := by
  have h := F.need_le_stacks hlen hnames hI _ mem
  simp only [StackEnv.get_tabulate, hj] at h
  exact Nat.le_trans (Part.export_stack_le run hlen hfn k) h

/-- The open bound of the entry function of a compiled module that holds the root `r` is within
`LibRootI.stackBound` of the root under the module's stacks, with imports that meet the module's
interfaces: its bound before the passes is within the root's count with each callee at its
function's bound (`BuildIStackFacts.root`), which grows to the count at `ModSrcI.stacks`. -/
theorem BuildIStackFacts.root_openBound_le {m : ModSrcI} {P : Part} (F : BuildIStackFacts m P)
    (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (htop : P.s.top.isSome = true)
    {imps : List Export} (hlen : imps.length = P.base)
    (hnames : imps.map (·.name) = P.out.imports.map (·.name))
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    (hI : ImpsIface P.k imps m.imports calleeSems) {r : LibRootI m.ownSigs} (hr : m.root = some r) :
    openBound P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (viewP P.out P.passes).main ≤
      r.stackBound x64Linux.frameModel m.stacks := by
  have hle := F.need_le_stacks hlen hnames hI
  have h1 := Exp.ownStackBytesSig_mono x64Linux.frameModel hle r.init
  have h2 := Exp.ownStackBytesSig_mono x64Linux.frameModel hle r.step
  have h3 := F.root imps hlen r hr
  have h4 := Part.root_openBound_le run htop hlen
  simp only [LibRootI.stackBound] at h3 ⊢
  omega

end Millipede.Comp.X64
