module

public import Millipede.Link.Iface
public import Millipede.Link.FlatOpen
public import Millipede.Compile.LowerSigSim

@[expose] public section

/-!
# An import's interface contract as the hook of a call by signature

A module calls an import by its signature. The lowering passes the C argument words in the call's
argument list from slot `FR` on, the result address first when the result comes back through
memory and then the parameters' words, and the module's open Flat run answers the call with a hook.
The import that the link puts in the callee's place reads its words from a frame that holds them in
C's argument registers (`ArgsAt`). `Imp.bySig` is that import seen by the open Flat run: it moves the
call's words to the registers (`argFrame`) and runs the import there. An import that meets its
interface (`ImpIface`) is then, through `Imp.bySig`, a hook that realizes the interface's meaning
(`SigHookSound`), which is what `lowerCallSig_sound` asks of a call by signature.

The bridge holds for an interface without `&mut` outputs (`IfaceConv.ofValue`) whose parameters are
words or references (`SigKindsRef`, which `SigConv.ofTypes` meets), with at most six argument words,
and whose result comes back in words or through memory, which `RetWay.ofValue` always chooses.

## Theorem map

- `argsAt_argFrame`: the moved words hold up to six C argument words in their registers.
- `argsDenote_of_hold`: argument words that hold an environment by the signature's convention
  denote it under the interface's kinds.
- `refRanges_proj` and `lent_perm`: the interface's lent ranges are the call's lent ranges
  (`sigLent`) in another order, so `lent_mutDisjoint` and the bound of each range follow from
  `RangesApart`.
- `sigWords_cArgs`: the call's words from `FR` are the interface's C argument words.
- `ImpIface.sigHook`: the bridge, from the fields of `ImpIface` at the moved words.
- `RefSigHook.Statement`: the same bridge for an interface with `&mut` outputs (`IfaceConv.ofRef`)
  to the hook that `lowerCallRefSig_sound` takes (`RefSigHookSound`). It is open.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-! ## The import seen by the open Flat run -/

/-- The C argument words `cargs` moved to C's argument registers above `k` preserved register
locations, read as a frame: location `k + x64Args[j]` holds word `j`. The list
`[4, 5, 3, 0, 1, 2]` inverts `Compile.x64Args` on the six registers. This is data. -/
def argFrame (k : Nat) (cargs : List UInt64) : List UInt64 :=
  (List.range (k + 6)).map fun x => cargs.getD ([4, 5, 3, 0, 1, 2].getD (x - k) 0) 0

/-- The moved words hold up to six C argument words in their argument registers. -/
theorem argsAt_argFrame (k : Nat) {cargs : List UInt64} (hl : cargs.length ≤ 6) :
    ArgsAt k cargs (Frame.ofList (argFrame k cargs)) := by
  intro j hj
  have hinv : ∀ j, j < 6 → ([4, 5, 3, 0, 1, 2] : List Nat)[Compile.x64Args[j]?.getD 0]?.getD 0 = j ∧
      Compile.x64Args[j]?.getD 0 < 6 := by decide
  obtain ⟨h1, h2⟩ := hinv j (by omega)
  have hlt : k + Compile.x64Args[j]?.getD 0 < k + 6 := by omega
  simp [argFrame, Frame.ofList, List.getD_eq_getElem?_getD, List.getElem?_range hlt, h1,
    List.getElem?_eq_getElem hj]

/-- Import `im` of a module with `k` preserved register locations as the open Flat run calls it by
signature: the call's words from slot `FR` on are C's argument words, which `im` reads from their
registers (`argFrame`). This is data. -/
def Imp.bySig (k : Nat) (im : Imp) : Imp where
  mean oracle vs := im.mean oracle (argFrame k (vs.drop FR))
  cost oracle vs := im.cost oracle (argFrame k (vs.drop FR))
  stack := im.stack
  pre oracle vs := im.pre oracle (argFrame k (vs.drop FR))
  data vs := im.data (argFrame k (vs.drop FR))
  shared vs := im.shared (argFrame k (vs.drop FR))

/-! ## Arguments -/

/-- The kinds of convention `c` for parameters `ps` are one per parameter, each a word or a
reference, so every parameter takes one argument word. `SigConv.ofTypes` meets it. This is
proof-only evidence. -/
structure SigKindsRef (c : SigConv) (ps : List Ty) : Prop where
  /-- one kind per parameter -/
  length : c.kinds.length = ps.length
  /-- no parameter is a slice -/
  noSlice : ∀ kd ∈ c.kinds, ∀ m, kd ≠ .slice m

theorem paramKind_words (kd : ParamKind) : kd.words = 1 := by cases kd <;> rfl

/-- The arguments hold one word per parameter. -/
theorem ArgsHold.length {wp : Nat → Bool} {h : Heap} : ∀ {ps : List Ty} {penv : Env ps}
    {ws : List UInt64} {j : Nat}, ArgsHold wp h penv ws j → ws.length = ps.length
  | _, .nil, [], _, _ => rfl
  | _, .cons _ _, _ :: _, _, hA => by simp [ArgsHold.length hA.2]
  | _, .nil, _ :: _, _, hA => hA.elim
  | _, .cons _ _, [], _, hA => hA.elim

/-- Argument words that hold an environment by a convention that passes parameter `j + i` as a word
exactly when its kind is `.word` denote it under those kinds, when no kind is a slice. -/
theorem argsDenote_of_hold {wp : Nat → Bool} {h : Heap} :
    ∀ {ps : List Ty} (env : Env ps) (ks : List ParamKind) (ws : List UInt64) (j : Nat),
      ks.length = ps.length → (∀ i (hi : i < ks.length), wp (j + i) = true ↔ ks[i] = .word) →
      (∀ kd ∈ ks, ∀ m, kd ≠ .slice m) →
      (∀ i, wp (j + i) = true → (ps.getD i .unit).wordTy = true) →
      ArgsHold wp h env ws j → ArgsDenote h env ks ws
  | _, .nil, [], [], _, _, _, _, _, _ => by simp [ArgsDenote]
  | _, .cons (t := t) v env, kd :: ks, w :: ws, j, hl, hk, hs, hwt, H => by
    simp only [ArgsHold] at H
    simp only [ArgsDenote, paramKind_words, List.take_one, List.drop_one, List.head?_cons,
      Option.toList_some, List.tail_cons]
    refine ⟨?_, argsDenote_of_hold env ks ws (j + 1) (by simpa using hl)
      (fun i hi => by
        have := hk (i + 1) (by simpa using hi)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this)
      (fun kd' hk' => hs kd' (List.mem_cons_of_mem _ hk'))
      (fun i hi => by
        have := hwt (i + 1) (by rwa [show j + (i + 1) = j + 1 + i by omega])
        simpa using this) H.2⟩
    have hk0 := hk 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hk0
    cases hw : wp j
    · simp only [hw, Bool.false_eq_true, ite_false] at H
      cases kd with
      | word => exact absurd (hk0.2 rfl) (by simp [hw])
      | ref m => exact ⟨_, H.1, rfl⟩
      | slice m => exact absurd rfl (hs _ List.mem_cons_self m)
    · simp only [hw, ite_true] at H
      have hkd := hk0.1 hw
      subst hkd
      exact ⟨by simpa using hwt 0 (by simpa using hw), H.1⟩
  | _, .nil, _ :: _, _, _, hl, _, _, _, _ => by simp at hl
  | _, .cons _ _, [], _, _, hl, _, _, _, _ => by simp at hl
  | _, .nil, [], _ :: _, _, _, _, _, _, H => by simp [ArgsHold] at H
  | _, .cons _ _, _ :: _, [], _, _, _, _, _, H => by simp [ArgsHold] at H

/-- The C words of parameters whose kinds each take one word are the words in reverse. -/
theorem cArgWords_one : ∀ (ks : List ParamKind) (ws : List UInt64), ws.length = ks.length →
    cArgWords ks ws = ws.reverse
  | [], [], _ => rfl
  | k :: ks, w :: ws, hl => by
    simp only [cArgWords, paramKind_words, List.drop_one, List.tail_cons, List.take_one,
      List.head?_cons, Option.toList_some, List.reverse_cons]
    rw [cArgWords_one ks ws (by simpa using hl)]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-- The kinds of a convention that each take one word take as many words as there are kinds. -/
theorem kinds_words_sum : ∀ ks : List ParamKind, (ks.map ParamKind.words).sum = ks.length
  | [] => rfl
  | kd :: ks => by simp [paramKind_words, kinds_words_sum ks, Nat.add_comm]

/-- A convention passes parameter `i` as a word exactly when its kind is `.word`. -/
theorem wordParam_iff (c : SigConv) (i : Nat) (hi : i < c.kinds.length) :
    c.wordParam (0 + i) = true ↔ c.kinds[i] = .word := by
  simp [SigConv.wordParam, List.getElem?_eq_getElem hi]

/-- The call's words from slot `FR` on are the interface's C argument words: the result address
when the result comes back through memory, then the parameters' words, the last parameter's first. -/
theorem sigWords_cArgs {d : IfaceDecl} (hk : SigKindsRef d.conv d.fsig.params) {ws : List UInt64}
    (hl : ws.length = d.fsig.params.length) (rp : UInt64) :
    (sigWords d.conv ws rp).drop FR = (IfaceConv.ofValue d).cArgs ws rp := by
  have hw := cArgWords_one d.conv.kinds ws (by rw [hl, hk.length])
  cases hr : d.conv.ret <;>
    simp [sigWords, IfaceConv.cArgs, IfaceConv.way, IfaceConv.kinds, IfaceConv.ofValue, SigConv.retPtr, hr, hw]

/-! ## Lent ranges -/

theorem refRanges_nil_ws : ∀ (ts : List Ty) (ks : List ParamKind), refRanges ts ks [] = []
  | [], _ => by simp [refRanges]
  | _ :: _, [] => by simp [refRanges]
  | _ :: ts, kd :: ks => by cases kd <;> simp [refRanges, ParamKind.range, refRanges_nil_ws ts ks]

/-- The interface's ranges of reference parameters, without their write flags, are the copies the
call by signature passes by address. -/
theorem refRanges_proj {wp : Nat → Bool} :
    ∀ (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) (j : Nat),
      ks.length = ps.length → (∀ i (hi : i < ks.length), wp (j + i) = true ↔ ks[i] = .word) →
      (∀ kd ∈ ks, ∀ m, kd ≠ .slice m) →
      (refRanges ps ks ws).map (fun r => (r.1, r.2.1)) = copyRanges wp ps ws j
  | [], [], _, _, _, _, _ => by simp [refRanges, copyRanges]
  | t :: ts, kd :: ks, [], j, _, _, _ => by
    cases kd <;> simp [refRanges, copyRanges, ParamKind.range, refRanges_nil_ws]
  | t :: ts, kd :: ks, w :: ws, j, hl, hk, hs => by
    have ih := refRanges_proj ts ks ws (j + 1) (by simpa using hl)
      (fun i hi => by
        have := hk (i + 1) (by simpa using hi)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this)
      (fun kd' hk' => hs kd' (List.mem_cons_of_mem _ hk'))
    have hk0 := hk 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hk0
    simp only [refRanges, copyRanges, paramKind_words, List.take_one, List.drop_one,
      List.head?_cons, Option.toList_some, List.tail_cons, List.map_append, ih]
    cases hw : wp j
    · cases kd with
      | word => exact absurd (hk0.2 rfl) (by simp [hw])
      | ref m => simp [ParamKind.range]
      | slice m => exact absurd rfl (hs _ List.mem_cons_self m)
    · rw [hk0.1 hw]; simp [ParamKind.range]
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

/-- The interface's lent ranges of a call, without their write flags, are the call's lent ranges
by signature in another order: the result's range comes last rather than first. -/
theorem lent_perm {d : IfaceDecl} (hk : SigKindsRef d.conv d.fsig.params) (ws : List UInt64)
    (rp : UInt64) :
    (((IfaceConv.ofValue d).lent ws rp).map (fun r => (r.1, r.2.1))).Perm
      (sigLent d.conv d.fsig.params d.fsig.ret ws rp) := by
  simp only [IfaceConv.lent, sigLent, List.map_append]
  rw [show (IfaceConv.ofValue d).params = d.fsig.params from rfl,
    show (IfaceConv.ofValue d).kinds = d.conv.kinds from rfl, refRanges_proj d.fsig.params d.conv.kinds ws 0 hk.length (wordParam_iff d.conv) hk.noSlice]
  have hres : ((IfaceConv.ofValue d).resRange rp).map (fun r => (r.1, r.2.1)) =
      if d.conv.retPtr then [(rp.toNat, d.fsig.ret.size)] else [] := by
    cases hc : d.conv.ret <;>
      simp [IfaceConv.resRange, IfaceConv.way, IfaceConv.ofValue, SigConv.retPtr, hc]
  rw [hres]
  exact List.perm_append_comm

/-- Every range the interface lends at a call is one the call by signature lends. -/
theorem mem_sigLent_of_lent {d : IfaceDecl} (hk : SigKindsRef d.conv d.fsig.params)
    {ws : List UInt64} {rp : UInt64} {b n : Nat} {m : Bool}
    (hm : (b, n, m) ∈ (IfaceConv.ofValue d).lent ws rp) :
    (b, n) ∈ sigLent d.conv d.fsig.params d.fsig.ret ws rp :=
  (lent_perm hk ws rp).subset (List.mem_map_of_mem (f := fun r => (r.1, r.2.1)) hm)

/-- Lent ranges of a call by signature that are apart make the interface's writable lent ranges
apart. -/
theorem lent_mutDisjoint {d : IfaceDecl} (hk : SigKindsRef d.conv d.fsig.params)
    {ws : List UInt64} {rp : UInt64} (hR : Flat.RangesApart (sigLent d.conv d.fsig.params d.fsig.ret ws rp)) :
    MutDisjoint ((IfaceConv.ofValue d).lent ws rp) := by
  have hp := ((lent_perm hk ws rp).pairwise_iff
    (R := fun x y : Nat × Nat => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1)
    (fun h => h.symm)).2 hR.1
  rw [List.pairwise_map] at hp
  exact hp.imp fun hd _ z hz1 hz2 => by
    simp only [InR] at hz1 hz2; omega

/-! ## The hook -/

/-- An import that meets an interface without `&mut` outputs, whose parameters are words or
references, with at most six argument words, and whose result comes back in words or through
memory, realizes the interface's meaning within the interface's charge as the hook through which
the module's open Flat run calls it by signature (`Imp.bySig`).

The proof reads the call's words from `FR` as the interface's C argument words (`sigWords_cArgs`),
which the moved frame holds in their registers (`argsAt_argFrame`). The call's words denote the
environment (`argsDenote_of_hold`) and its lent ranges are the interface's (`lent_perm`), which
gives the interface's entry there, and the fields of `ImpIface` at that entry give the hook's. -/
theorem ImpIface.sigHook {k : Nat} {d : IfaceDecl}
    {sem : Oracle → Env d.fsig.params → World → d.fsig.ret.carrier × World}
    {charge : CallCost d.fsig.params} {stack : Nat} {im : Imp}
    (hI : ImpIface k (IfaceConv.ofValue d) sem charge stack im)
    (hkinds : SigKindsRef d.conv d.fsig.params) (hfits : d.conv.Fits d.fsig.params d.fsig.ret)
    (hret : d.conv.ret ≠ .none)
    (hsix : (if d.conv.retPtr then 1 else 0) + d.fsig.params.length ≤ 6) (oracle : Oracle) :
    SigHookSound d.conv d.fsig.req (sem oracle) charge ((im.bySig k).hook oracle) := by
  intro penv ws rp h w hA hwf hreq hw hR
  have hl : ws.length = d.fsig.params.length := ArgsHold.length hA
  -- the call's words denote the environment under the interface's kinds
  have hden : ArgsDenote h penv d.conv.kinds ws :=
    argsDenote_of_hold penv _ ws 0 hkinds.length (wordParam_iff d.conv) hkinds.noSlice
      (fun i hi => hfits.words i (by simpa using hi)) hA
  have htake : ws.take (IfaceConv.ofValue d).words = ws := by
    apply List.take_of_length_le
    simp only [IfaceConv.words, IfaceConv.kinds, IfaceConv.ofValue, kinds_words_sum, hkinds.length, hl,
      Nat.le_refl]
  -- the moved frame holds the C argument words in their registers
  have hc := sigWords_cArgs hkinds hl rp
  have hargs : ArgsAt k ((IfaceConv.ofValue d).cArgs ws rp)
      (Frame.ofList (argFrame k ((sigWords d.conv ws rp).drop FR))) := by
    rw [hc]
    refine argsAt_argFrame k ?_
    rw [← hc]
    simp only [sigWords, List.drop_append, List.length_replicate, Nat.sub_self, List.drop_zero]
    split <;> simp_all <;> omega
  have entry : IfaceEntry k (IfaceConv.ofValue d) ws rp h
      (argFrame k ((sigWords d.conv ws rp).drop FR)) penv :=
    { args := hargs
      denotes := by rw [htake]; exact hden
      disjoint := by rw [htake]; exact lent_mutDisjoint hkinds hR
      noWrap := fun b n m hm => hR.2 _ (mem_sigLent_of_lent hkinds (by rwa [htake] at hm))
      wf := hwf
      req := hreq }
  have hcore := hI.core oracle ws rp h w _ penv entry hw
  rw [htake] at hcore
  refine
    { pre := hI.pre oracle ws rp h w _ penv entry
      world := hcore.world
      cost := hI.cost oracle ws rp h w _ penv entry
      keeps := ?_
      result := ?_ }
  · -- bytes outside the call's lent ranges are outside the interface's writable ones
    intro hrun a ha hout
    refine hcore.keeps hrun (UInt64.ofNat a) fun b n hm hin => ?_
    rw [UInt64.toNat_ofNat_of_lt' ha] at hin
    exact hout _ (mem_sigLent_of_lent hkinds hm) hin
  · -- the result in words or at the result address
    intro hrun
    have hR' := hcore.rets hrun
    cases hc : d.conv.ret with
    | none => exact absurd hc hret
    | words =>
      simp only [IfaceConv.RetAt, IfaceConv.way, IfaceConv.ofValue, hc] at hR'
      simpa [SigRetAt, SigConv.retPtr, hc, Imp.hook, Imp.bySig] using hR'
    | ptr =>
      simp only [IfaceConv.RetAt, IfaceConv.way, IfaceConv.ofValue, hc] at hR'
      obtain ⟨hr1, B, hB, hrd⟩ := hR'
      simp only [SigRetAt, SigConv.retPtr, hc]
      exact ⟨hr1, hrd ▸ hB⟩

/-! ## Reference arguments -/

/-- The final values `outs` of the `&mut` parameters of modes `modes` keep full the cells that their
values in `penv` have full, as `RModes.FinalAt` asks besides the bytes. This is proof-only. -/
def _root_.Millipede.RModes.KeepsFull :
    {ps os : List Ty} → RModes ps os → Env ps → (Ty.tup os).carrier → Prop
  | _, _, .nil, _, _ => True
  | _, _, .own m, env, outs => m.KeepsFull env.tail outs
  | _, _, .shr m, env, outs => m.KeepsFull env.tail outs
  | _, _, .mut m, env, outs =>
    (∀ n, OccsFull n (Data.occs env.head) → OccsFull n (Data.occs outs.1)) ∧ m.KeepsFull env.tail outs.2

/-- An import that meets an interface with `&mut` outputs of modes `modes`, whose parameters are
words or references of the kinds the modes give, with at most six argument words and a result in
words or through memory, realizes the interface's meaning within its charge as the hook through
which the module's open Flat run calls it by signature, when the meaning keeps full the cells of
each `&mut` value. The bytes of the outputs come from `IfaceAnswers.writes` and the lent ranges are
the modes' (`RModes.mutRanges`, `RModes.shrRanges`) in another order, as in `ImpIface.sigHook`.
`ImpIface` says nothing of the cells a final value keeps full, so the meaning must give it. A shared
slice is left out because `ParamDenotes` reads a slice from two words while its kind takes one, so
no entry of the interface holds one. It is open. -/
def RefSigHook.Statement : Prop :=
  ∀ (k : Nat) (d : IfaceDecl) {r : Ty} {os : List Ty} (modes : RModes d.fsig.params os)
    (hret : d.fsig.ret = .pair r (.tup os))
    (sem : Oracle → Env d.fsig.params → World → d.fsig.ret.carrier × World)
    (charge : CallCost d.fsig.params) (stack : Nat) (im : Imp),
    ImpIface k (IfaceConv.ofRef d modes hret) sem charge stack im →
    SigKindsRef d.conv d.fsig.params → d.conv.kinds = modes.convKinds d.conv.wordParam 0 →
    d.conv.Fits d.fsig.params r → d.conv.ret ≠ .none →
    (if d.conv.retPtr then 1 else 0) + d.fsig.params.length ≤ 6 →
    (∀ oracle penv w, modes.KeepsFull penv (cast (congrArg Ty.carrier hret) (sem oracle penv w).1).2) →
    ∀ oracle, RefSigHookSound d.conv modes d.fsig.req
      (fun penv w => let o := sem oracle penv w; (cast (congrArg Ty.carrier hret) o.1, o.2)) charge
      ((im.bySig k).hook oracle)

end Millipede.Comp.X64
