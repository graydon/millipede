module

public import Millipede.Link.BuildLIFacts
public import Millipede.Link.StackI

@[expose] public section

/-!
# The stack facts of the build that lowers by signature

`BuildIStackFacts` (Link/StackI) is what the stack bounds of a compiled module read of its build:
the number of the function that a call of each member reaches, that each import member reaches the
import of its interface's name, that the imports have distinct names, and that each own member's
function and the entry function have open bounds before the passes within their Core counts. This
file gives the first three for every successful `Mod.buildL`, and the counts from
`BuildLStack.Statement`, which states them for a module whose calls by body name no member and no
import (`ModSrcI.ByBodyFresh`).

The condition is needed. A call by body hoists a callee under its own name, and the build sends a
call by signature of a member to the first compiled function of the member's symbol
(`Flat.resolveOwn`). When a member's body calls by body a function of another member's symbol, the
calls of that member may reach the callee of the call by body, whose stack is not the member's.

## Theorem map

- `FLib.liftImp_idx`, `FLib.name?_liftImp` and `IfaceConv.getElem?_at` place an import member after
  the own members, at its index among the imports, which `ModSrcI.stackIdx_liftImp` reads.
- `addFnSig_frame_le`, `refMember_frame_le` and `mainL_frame_le`: the frame and block of the
  function compiled for a value member, a reference member and the root are within the frame and
  block that Core counts for them (`Exp.callStack`, `LibRootI.stackBound`).
- `Mod.buildL_buildIStackFacts` is the headline: with `BuildLStack.Statement`, every successful
  build gives `BuildIStackFacts` of the module its front compiled, at the part and the facts of
  `Mod.buildIFacts_of_front`.
-/

namespace Millipede

open Flat

/-! ## Import members -/

/-- An import of a library, as a member, comes after the library's own members, at its index among
the imports. -/
theorem FLib.liftImp_idx {importSigs : List FSig} :
    ∀ {fnSigs : List FSig} (L : FLib importSigs fnSigs) {s : FSig} (i : FMem s importSigs),
      importSigs.length ≤ fnSigs.length ∧ (L.liftImp i).idx = fnSigs.length - importSigs.length + i.idx
  | _, .nil, _, _ => by simp [FLib.liftImp]
  | _, .cons L _ _ _ _, _, i => by
    obtain ⟨h1, h2⟩ := FLib.liftImp_idx L i
    simp only [FLib.liftImp, FMem.idx, List.length_cons, h2]; omega

/-- An import of a library, as a member, has no symbol of the library. -/
theorem FLib.name?_liftImp {importSigs : List FSig} :
    ∀ {fnSigs : List FSig} (L : FLib importSigs fnSigs) {s : FSig} (i : FMem s importSigs),
      L.name? (L.liftImp i) = none
  | _, .nil, _, _ => rfl
  | _, .cons L _ _ _ _, _, i => FLib.name?_liftImp L i

/-- The interface of member `i` of the interfaces' signatures is the interface at its index. -/
theorem _root_.Millipede.Comp.X64.IfaceConv.getElem?_at : ∀ (xs : List IfaceConv) {s : FSig} (i : FMem s (IfaceConv.sigs xs)),
    xs[i.idx]? = some (Comp.X64.IfaceConv.at xs i)
  | _ :: _, _, .here => rfl
  | _ :: xs, _, .there i => by simpa [FMem.idx, Comp.X64.IfaceConv.at] using Comp.X64.IfaceConv.getElem?_at xs i

namespace ModSrcI

/-- The number in the Lin view of module `m`, compiled with the table `tab`, of the function that a
call of member `mem` reaches: an own member's compiled function once own calls are resolved, and an
import's number among the imports. This is data. -/
def stackIdx (m : ModSrcI) (tab : Mod.TableL) {s : FSig} (mem : FMem s m.ownSigs) : Nat :=
  match m.own.name? mem with
  | some _ => (Mod.layoutL m tab).linIdx mem.idx
  | none => mem.idx - (m.ownSigs.length - m.imports.length)

/-- A call of an import member reaches the import at its index. -/
theorem stackIdx_liftImp (m : ModSrcI) (tab : Mod.TableL) {s : FSig} (i : FMem s (IfaceConv.sigs m.imports)) :
    m.stackIdx tab (m.own.liftImp i) = i.idx := by
  obtain ⟨h1, h2⟩ := FLib.liftImp_idx m.own i
  have hl := IfaceConv.sigs_length m.imports
  unfold stackIdx
  rw [FLib.name?_liftImp]
  simp only [h2]; omega

/-- The import that a call of import member `i` reaches, among imports named as the interfaces,
is one of the interface's name. -/
theorem stackIdx_imp (m : ModSrcI) (tab : Mod.TableL) {imports : List Mod.Sig}
    (h : imports.map (·.name) = m.imports.map (·.decl.name)) {s : FSig} (i : FMem s (IfaceConv.sigs m.imports)) :
    ∃ sg, imports[m.stackIdx tab (m.own.liftImp i)]? = some sg ∧ sg.name = (Comp.X64.IfaceConv.at m.imports i).decl.name := by
  rw [stackIdx_liftImp]
  have h2 := congrArg (·[i.idx]?) h
  simp only [List.getElem?_map, Comp.X64.IfaceConv.getElem?_at, Option.map_some] at h2
  cases hx : imports[i.idx]? with
  | none => simp [hx] at h2
  | some sg => simp only [hx, Option.map_some] at h2; exact ⟨sg, rfl, Option.some.inj h2⟩

end ModSrcI

/-! ## Frames and blocks within Core's counts -/

/-- The parameters of a function compiled by its convention take at most a frame slot each. -/
theorem slotsIn_paramLocsSig (cw bw : Nat → Bool) : ∀ (ps : List Ty) (o j : Nat),
    slotsIn (paramLocsSig cw bw ps o j) ≤ ps.length
  | [], _, _ => by simp [paramLocsSig, slotsIn]
  | t :: ts, o, j => by
    simp only [paramLocsSig, slotsIn, List.length_cons]
    generalize (o + if cw j = true then t.size else 8) = o'
    have := slotsIn_paramLocsSig cw bw ts o' (j + 1)
    split <;> (try split) <;> simp only [Loc.nw] <;> omega

/-- A result that the convention of its types returns in words takes at most the frame slots that
Core counts for it. -/
theorem slotN_le_of_ofTypes {ps : List Ty} {r : Ty} (h : (SigConv.ofTypes ps r).retPtr = false) :
    r.slotN ≤ r.slotW := by
  simp only [SigConv.retPtr, SigConv.ofTypes, RetWay.ofValue, refWordRet] at h
  split at h
  · rename_i hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    unfold Ty.slotW slotCap; unfold Ty.slotN at *
    split <;> omega
  · cases h

/-- The frame and block of the function that `addFnSig` compiles for a member of signature `s` with
body `body`, at the convention of its types, are within the frame and own block that
`Exp.callStack` counts for the body. -/
theorem addFnSig_frame_le (frameModel : FrameModel) {fnSigs : List FSig} {s : FSig}
    (body : Exp fnSigs s.params s.ret) :
    frameModel.frame (max (sigOps (SigConv.ofTypes s.params s.ret) s.params).length
        ((fnFrameSig (SigConv.ofTypes s.params s.ret) body).firstFree +
          max (if (SigConv.ofTypes s.params s.ret).retPtr then 1 else s.ret.slotN) body.slotNeed)) +
      8 * (((fnFrameSig (SigConv.ofTypes s.params s.ret) body).data + 7) / 8) ≤
    frameModel.frame (frameWords (calleeWords body)) + body.ownBlock := by
  have hl := paramWords_true_len s.params 0
  have hp := paramSlotW_ge_length s.params
  have hn := body.slotNeed_le_slotWords
  have hs := slotsIn_paramLocsSig (SigConv.ofTypes s.params s.ret).wordParam body.wordParam s.params 0 0
  have hr := @slotN_le_of_ofTypes s.params s.ret
  -- a parameter passed as a word is at most a word
  have hw := ptrFrame_le (SigConv.ofTypes s.params s.ret).wordParam s.params 0 (fun i h => by
    simp only [SigConv.wordParam, SigConv.ofTypes, Nat.zero_add, List.getElem?_map] at h
    by_cases hi : i < s.params.length
    · simp only [List.getElem?_range hi, Option.map_some] at h
      split at h
      · rename_i hw; rcases Ty.wordTy_size (t := s.params.getD i .unit) hw with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
      · cases h
    · simp [hi] at h)
  have hf := frameModel.mono (a := max (sigOps (SigConv.ofTypes s.params s.ret) s.params).length
      ((fnFrameSig (SigConv.ofTypes s.params s.ret) body).firstFree +
        max (if (SigConv.ofTypes s.params s.ret).retPtr then 1 else s.ret.slotN) body.slotNeed))
    (b := frameWords (calleeWords body)) (by
      simp only [calleeWords, frameWords, FR, scratchWords, sigOps, callOpsB, fnFrameSig,
        List.length_append, List.length_replicate] at hl ⊢
      cases hrp : (SigConv.ofTypes s.params s.ret).retPtr <;>
        simp only [ite_true, ite_false, Bool.false_eq_true, List.length_singleton, List.length_nil] <;>
        (try have := hr hrp) <;> omega)
  have hd : 8 * (((fnFrameSig (SigConv.ofTypes s.params s.ret) body).data + 7) / 8) ≤ body.ownBlock := by
    simp only [Exp.ownBlock, fnFrameSig]
    split <;> omega
  omega

/-- The parameters of a reference call take at most a word each in its callee's block, when every
parameter that `wq` keeps by value is at most a word. -/
theorem RArgs.frame_le_length {varTypes : List Ty} (wq : Nat → Bool) :
    ∀ {ps os : List Ty} (args : RArgs varTypes ps os) (j : Nat),
      (∀ i, wq (j + i) = true → (ps.getD i .unit).size ≤ 8) → args.frame wq j ≤ 8 * ps.length
  | _, _, .nil, _, _ => by simp [RArgs.frame]
  | _, _, .own _ as, j, hw => by
    have := as.frame_le_length wq (j + 1) (fun i h => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw (i + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h))
    have h0 := hw 0
    simp only [RArgs.frame, Nat.add_zero, List.getD_cons_zero, List.length_cons] at h0 ⊢
    split <;> simp_all <;> omega
  | _, _, .shr _ as, j, hw => by
    have := as.frame_le_length wq (j + 1) (fun i h => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw (i + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h))
    simp only [RArgs.frame, List.length_cons]; omega
  | _, _, .mut _ as, j, hw => by
    have := as.frame_le_length wq (j + 1) (fun i h => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hw (i + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h))
    simp only [RArgs.frame, List.length_cons]; omega

/-- The frame and block of the function that `Mod.addRefMember` compiles for a reference member of
signature `⟨ps, .pair r (.tup os), req⟩` with body `body` and modes `modes` are within the frame
and own block that `Exp.callStack` counts for the body. -/
theorem refMember_frame_le (frameModel : FrameModel) {fnSigs : List FSig} {ps os : List Ty} {r : Ty}
    (req : Env ps → Prop) (body : Exp fnSigs ps (.pair r (.tup os))) (modes : RModes ps os) :
    frameModel.frame (max (callOpsR r ps).length ((callRefFrame body (varRArgs modes)).firstFree + body.slotNeed)) +
      8 * (((callRefFrame body (varRArgs modes)).paramBytes + r.size + body.ownData + 7) / 8) ≤
    frameModel.frame (frameWords (calleeWords body)) + Exp.ownBlock (s := ⟨ps, .pair r (.tup os), req⟩) body := by
  -- the frame, as a reference call of the body charges it
  have hfr : frameModel.frame (max (callOpsR r ps).length
      ((callRefFrame body (varRArgs modes)).firstFree + body.slotNeed)) ≤
        frameModel.frame (frameWords (calleeWords body)) := frameModel.mono (by
    have := callOpsR_length r ps; have := paramSlotW_ge_length ps
    have := body.slotNeed_le_slotWords; have := rlocs_le body (varRArgs modes)
    simp only [calleeWords, frameWords, FR, scratchWords] at *; omega)
  -- the block: a word per parameter, the result's address and bytes, and the body's data
  have hf := (varRArgs modes).frame_le_length body.wordParam 0 (fun i h => wordParam_size body (by simpa using h))
  have hs := Ty.size_le_pair r (.tup os)
  have hd : 8 * (((callRefFrame body (varRArgs modes)).paramBytes + r.size + body.ownData + 7) / 8) ≤
      Exp.ownBlock (s := ⟨ps, .pair r (.tup os), req⟩) body := by
    simp only [Exp.ownBlock, callRefFrame]
    split <;> omega
  omega

/-- The frame and block of the entry function of root `r` are within the frame and block that
`LibRootI.stackBound` counts for it. -/
theorem mainL_frame_le (frameModel : FrameModel) {ownSigs : List FSig} (r : LibRootI ownSigs) :
    frameModel.frame (FR + max r.init.slotNeed r.step.slotNeed) ≤
      frameModel.frame (frameWords (max r.init.slotWords r.step.slotWords)) :=
  frameModel.mono (by
    have := r.init.slotNeed_le_slotWords; have := r.step.slotNeed_le_slotWords
    simp only [frameWords, FR, scratchWords]; omega)

/-! ## Calls by body -/

/-- The names of the callees that term `e` calls by body, its own calls and those inside the
bodies it calls. This is data. -/
def Exp.byBodyNames {fnSigs : List FSig} : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → List String
  | _, _, .let_ e₁ e₂ => e₁.byBodyNames ++ e₂.byBodyNames
  | _, _, .ite _ e₁ e₂ => e₁.byBodyNames ++ e₂.byBodyNames
  | _, _, .match_ _ eE eO => eE.byBodyNames ++ eO.byBodyNames
  | _, _, .extMut _ _ kont => kont.byBodyNames
  | _, _, .callB name body _ => name :: body.byBodyNames
  | _, _, .put _ _ _ kont => kont.byBodyNames
  | _, _, .take (dflt := _) _ _ kont => kont.byBodyNames
  | _, _, .borrowShr _ body kont => body.byBodyNames ++ kont.byBodyNames
  | _, _, .borrowMut _ body kont => body.byBodyNames ++ kont.byBodyNames
  | _, _, .borrowMut2 _ body kont => body.byBodyNames ++ kont.byBodyNames
  | _, _, .assign _ _ kont => kont.byBodyNames
  | _, _, .case _ _ eP eQ => eP.byBodyNames ++ eQ.byBodyNames
  | _, _, .callRefB name _ body _ kont => name :: (body.byBodyNames ++ kont.byBodyNames)
  | _, _, .loop _ _ _ c body kont => c.byBodyNames ++ body.byBodyNames ++ kont.byBodyNames
  | _, _, .callRef _ _ kont => kont.byBodyNames
  | _, _, _ => []

/-- No call by body in module `m`, in a member's body or in the root, names one of the module's
own functions or imports. This is proof-only. -/
def ModSrcI.ByBodyFresh (m : ModSrcI) : Prop :=
  (∀ {s : FSig} (mem : FMem s m.ownSigs) (B : BodyAt m.ownSigs s), m.own.body mem = some B →
    ∀ n ∈ B.body.byBodyNames, n ∉ m.ownNames ++ m.imports.map (·.decl.name)) ∧
  ∀ r, m.root = some r → ∀ n ∈ r.init.byBodyNames ++ r.step.byBodyNames,
    n ∉ m.ownNames ++ m.imports.map (·.decl.name)

end Millipede

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## The counts of the build -/

/-- The stack counts of compiled part `P` of module `m`, with the function that a call of each
member reaches numbered by `fnIdx`: each own member's function and the entry function have open
bounds before the passes within their Core counts, each callee counted at its function's bound, as
`BuildIStackFacts.own` and `BuildIStackFacts.root` ask. This is proof-only. -/
structure StackCounts (m : ModSrcI) (P : Part) (fnIdx : ∀ {s : FSig}, FMem s m.ownSigs → Nat) : Prop where
  /-- each own member's function is within its body's count -/
  own : ∀ (imps : List Export), imps.length = P.base → ∀ {s : FSig} (mem : FMem s m.ownSigs)
    (B : BodyAt m.ownSigs s), m.own.body mem = some B →
    (P.needsPre imps).getD (fnIdx mem) 0 ≤ B.body.callStack x64Linux.frameModel
      ((StackEnv.tabulate m.ownSigs fun mem' => (P.needsPre imps).getD (fnIdx mem') 0).pull B.fnRen)
  /-- the entry function is within the root's count -/
  root : ∀ (imps : List Export), imps.length = P.base → ∀ r, m.root = some r →
    (P.needsPre imps).getD (P.base + P.s.fns.length) 0 ≤ r.stackBound x64Linux.frameModel
      (StackEnv.tabulate m.ownSigs fun mem' => (P.needsPre imps).getD (fnIdx mem') 0)

/-- The part of a module that passed the front of `Mod.buildL` with the table `tab`, and whose
calls by body name none of its functions and imports, has the stack counts with each member's
function numbered by `ModSrcI.stackIdx`. -/
def BuildLStack.Statement : Prop :=
  ∀ {o : Compile.Options} {m' : ModSrcI} {sigs : String → Option Mod.Sig} {s : Mod.Src} {out₀ : Mod.Out}
    {tab : TableL} (decls : List (String × Mod.Decl)), FrontLShape m' s tab →
    compile (x64Tgt o) o s sigs = .ok out₀ → m'.ByBodyFresh →
    StackCounts m' (Part.ofBuild o s out₀ decls) (m'.stackIdx tab)

/-- Every successful `Mod.buildL` gives, for the module `m'` its front compiled, a compiled part
with the facts `BuildIFacts`, and, when `m'`'s calls by body name none of its functions and
imports, the facts `BuildIStackFacts` of the same part, given `BuildLStack.Statement`. -/
theorem Mod.buildL_buildIStackFacts (hstack : BuildLStack.Statement) {o : Compile.Options} {m : ModSrcI}
    {sigs : String → Option Mod.Sig} {out : Mod.Out} (h : buildL o m sigs = .ok out) :
    ∃ (m' : ModSrcI) (P : Part) (L : BuildILayout m'.ownSigs), (m' = m.optimize (libOptL o) ∨ m' = m) ∧
      BuildIFacts o m' sigs out P L ∧ P.CompiledI ∧ (m'.ByBodyFresh → Nonempty (BuildIStackFacts m' P)) := by
  obtain ⟨-, s, out₀, hf, hc, hcall, rfl⟩ := Mod.buildL_run h
  obtain ⟨m', hm', hf'⟩ := Mod.frontL_ok hf
  obtain ⟨tab, S⟩ := Mod.frontLOf_shape hf'
  obtain ⟨F, C⟩ := Mod.buildIFacts_of_front hm' S hc hcall
  refine ⟨m', _, _, hm', F, C, fun hfresh => ?_⟩
  have K := hstack m.decls S hc hfresh
  exact ⟨{ fnIdx := m'.stackIdx tab
           imp := fun i => m'.stackIdx_imp tab F.importNames i
           nodup := by rw [F.importNames]; exact (List.nodup_append.1 S.nodup).2.1
           own := K.own
           root := K.root }⟩

end Millipede.Comp.X64
