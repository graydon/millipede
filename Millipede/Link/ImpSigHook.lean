module

public import Millipede.Link.Iface
public import Millipede.Link.FnSigEntry
public import Millipede.Link.SrcImps
public import Millipede.Link.SrcOpen
public import Millipede.Compile.LowerSigSim

@[expose] public section

/-!
# An import's interface contract as the hook of a call by signature

A module calls an import by its signature: the lowering passes the parameters' words in the
scratch slots from `FR`, after the result address when the result comes back through memory, and
the module's open Flat run answers the call with the import seen before register allocation,
`im.before E`, whose entry map `E` moves those words to C's argument registers. This file shows
that an import meeting its interface (`ImpIface`) is, through that hook, a callee that realizes the
interface's meaning (`SigHookSound`), which is what the lowering's simulation of a call by signature
asks (`CallSigOk`).

The bridge holds for an interface without `&mut` outputs (`IfaceConv.ofValue`), whose parameters are
words or references (`SigKindsRef`, which `SigConv.ofTypes` meets), with at most six argument words,
and whose result comes back in words or through memory. A result address that the caller passes
must be aligned for the interface's entry (`IfaceEntry.resAligned`), and `SigHookSound` does not
promise that, so the general form `ImpIface.sigHookAligned` concludes `SigHookSoundAligned`, which
adds the alignment of the result address, and `ImpIface.sigHook` gives `SigHookSound` itself for a
result in words.

Theorem map:
- `argsDenote_of_hold`: argument words that hold an environment by the signature's convention
  denote it under the interface's kinds.
- `refRanges_proj` and `lent_perm`: the interface's lent ranges are the call's lent ranges
  (`sigLent`) in another order, so `lent_mutDisjoint` and the bound of each range follow from
  `RangesApart`.
- `sigArgs_cArgs`: the call's scratch words from `FR` are the interface's C argument words, so a
  frame holding them in the argument registers agrees with the call's frame under the pins.
- `ImpIface.sigHookAligned`, from the fields of `ImpIface` at that frame, moved by `Imp.ReadsAt`;
  `ImpIface.sigHook` for a result in words.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The kinds of convention `c` for parameters `ps` are one per parameter, each a word or a
reference, so every parameter takes one argument word. `SigConv.ofTypes` meets it. This is
proof-only evidence. -/
structure SigKindsRef (c : SigConv) (ps : List Ty) : Prop where
  /-- one kind per parameter -/
  length : c.kinds.length = ps.length
  /-- no parameter is a slice -/
  noSlice : ∀ kd ∈ c.kinds, ∀ m, kd ≠ .slice m

/-- How the module's open run reaches import `im` of a call with `q` argument words: the entry map
`E` pins each of the call's scratch slots from `FR` to C's argument register of the same number
above slot `k`, and the import reads its words only at `E`'s locations and returns `n` words. The
compile's entry maps and `ImpShape.readsAt` give this of every import. This is proof-only
evidence. -/
structure ImpAtEntry (k q : Nat) (E : RegAlloc.LocMap) (n : Nat) (im : Imp) : Prop where
  /-- each pair of the entry map pins a scratch slot to its argument register -/
  pins : ∀ p ∈ E, EntryPin k q p
  /-- the import reads only the words at the entry map's locations -/
  reads : im.ReadsAt E n

/-- `SigHookSound` with the result address aligned for the result type when the result comes back
through memory: the hook realizes the meaning from every such entry. This is proof-only evidence. -/
def SigHookSoundAligned (c : SigConv) {ps : List Ty} {r : Ty} (req : Env ps → Prop)
    (sem : Env ps → World → r.carrier × World) (bound : CallCost ps) (hk : CallHook) : Prop :=
  ∀ (penv : Env ps) (ws : List UInt64) (rp : UInt64) (h : Heap) (w : World),
    ArgsHold c.wordParam h penv ws 0 → penv.wf → req penv → w.halted = false →
    Flat.RangesApart (sigLent c ps r ws rp) → (c.retPtr = true → Aligned r rp.toNat) →
    SigHookAnswers c r hk (sem penv w) (min (bound.atArgs penv) bound.ceil) (sigLent c ps r ws rp) rp
      (sigWords c ws rp) h w

/-- For a convention that returns no result through memory, the aligned form is the plain one. -/
theorem SigHookSoundAligned.toSound {c : SigConv} {ps : List Ty} {r : Ty} {req : Env ps → Prop}
    {sem : Env ps → World → r.carrier × World} {bound : CallCost ps} {hk : CallHook}
    (h : SigHookSoundAligned c req sem bound hk) (hret : c.retPtr = false) :
    SigHookSound c req sem bound hk :=
  fun penv ws rp hp w hA hwf hq hw hR => h penv ws rp hp w hA hwf hq hw hR (by simp [hret])

/-! ## Arguments -/

theorem paramKind_words (kd : ParamKind) : kd.words = 1 := by cases kd <;> rfl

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
    · simp only [hw, ite_false, Bool.false_eq_true] at H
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

/-! ## Lent ranges -/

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
where
  refRanges_nil_ws : ∀ (ts : List Ty) (ks : List ParamKind), refRanges ts ks [] = [] := by
    intro ts ks
    induction ts generalizing ks with
    | nil => simp [refRanges]
    | cons t ts ih => cases ks with
      | nil => simp [refRanges]
      | cons kd ks => cases kd <;> simp [refRanges, ParamKind.range, ih]

/-- The kinds of a convention that each take one word take as many words as there are kinds. -/
theorem kinds_words_sum : ∀ ks : List ParamKind, (ks.map ParamKind.words).sum = ks.length
  | [] => rfl
  | kd :: ks => by simp [paramKind_words, kinds_words_sum ks, Nat.add_comm]

/-- A convention passes parameter `i` as a word exactly when its kind is `.word`. -/
theorem wordParam_iff (c : SigConv) (i : Nat) (hi : i < c.kinds.length) :
    c.wordParam (0 + i) = true ↔ c.kinds[i] = .word := by
  simp [SigConv.wordParam, List.getElem?_eq_getElem hi]

/-- The interface's lent ranges of a call, without their write flags, are the call's lent ranges
by signature in another order: the result's range comes last rather than first. -/
theorem lent_perm {d : IfaceDecl} (hk : SigKindsRef d.conv d.fsig.params) (ws : List UInt64)
    (rp : UInt64) :
    (((IfaceConv.ofValue d).lent ws rp).map (fun r => (r.1, r.2.1))).Perm
      (sigLent d.conv d.fsig.params d.fsig.ret ws rp) := by
  simp only [IfaceConv.lent, sigLent, List.map_append]
  have hrr : (refRanges (IfaceConv.ofValue d).params (IfaceConv.ofValue d).kinds ws).map
      (fun r => (r.1, r.2.1)) = copyRanges d.conv.wordParam d.fsig.params ws 0 :=
    refRanges_proj d.fsig.params d.conv.kinds ws 0 hk.length (wordParam_iff d.conv) hk.noSlice
  rw [hrr]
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

/-! ## Argument words -/

/-- Reading a list's words by index over its length gives the list back. -/
theorem map_range_getD (L : List UInt64) :
    (List.range L.length).map (fun i => L.getD i 0) = L := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

/-- The words of a call by signature in its scratch slots from `FR`, in slot order, are the
interface's C argument words. -/
theorem sigArgs_cArgs {d : IfaceDecl} (hk : SigKindsRef d.conv d.fsig.params) {ws : List UInt64}
    (hl : ws.length = d.fsig.params.length) (rp : UInt64) :
    (slotArgs (Frame.ofList (sigWords d.conv ws rp))
      ((if d.conv.retPtr then 1 else 0) + d.fsig.params.length)).reverse =
      (IfaceConv.ofValue d).cArgs ws rp := by
  have hc : (IfaceConv.ofValue d).cArgs ws rp = (if d.conv.retPtr then [rp] else []) ++ ws.reverse := by
    have hw := cArgWords_one d.conv.kinds ws (by rw [hl, hk.length])
    cases hr : d.conv.ret <;>
      simp [IfaceConv.cArgs, IfaceConv.way, IfaceConv.kinds, IfaceConv.ofValue, SigConv.retPtr, hr, hw]
  rw [hc]
  have hlen : ((if d.conv.retPtr then [rp] else []) ++ ws.reverse).length =
      (if d.conv.retPtr then 1 else 0) + d.fsig.params.length := by
    split <;> simp [hl] <;> omega
  rw [← hlen]
  conv => rhs; rw [← map_range_getD ((if d.conv.retPtr then [rp] else []) ++ ws.reverse)]
  simp only [slotArgs, List.map_reverse, List.reverse_reverse]
  apply List.map_congr_left
  intro i _
  simp only [sigWords, Frame.ofList]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

/-! ## The hook -/

/-- An import that meets an interface without `&mut` outputs, whose parameters are words or
references and whose result comes back in words or through memory, realizes the interface's
meaning as the hook through which the module's open run calls it (`im.before E`), at every entry
whose result address is aligned, when the entry map pins the call's at most six argument words to
C's registers and the import reads only there. The interface's charge and the hook's bound are the
same.

The proof builds a frame `vs'` that holds the call's words in C's argument registers
(`argsAt_list`, `sigArgs_cArgs`), which agrees with the call's words under the pins, so the import
behaves at the moved words as at `vs'` (`Imp.ReadsAt`). The call's words denote the environment
(`argsDenote_of_hold`) and its lent ranges are the interface's (`lent_perm`), which gives the
interface's entry at `vs'`, and the fields of `ImpIface` there give the hook's. -/
theorem ImpIface.sigHookAligned {k n : Nat} {E : RegAlloc.LocMap} {d : IfaceDecl}
    {sem : Oracle → Env d.fsig.params → World → d.fsig.ret.carrier × World}
    {charge : CallCost d.fsig.params} {stack : Nat} {im : Imp}
    (hI : ImpIface k (IfaceConv.ofValue d) sem charge stack im)
    (hkinds : SigKindsRef d.conv d.fsig.params) (hfits : d.conv.Fits d.fsig.params d.fsig.ret)
    (hret : d.conv.ret ≠ .none)
    (hsix : (if d.conv.retPtr then 1 else 0) + d.fsig.params.length ≤ 6)
    (hE : ImpAtEntry k ((if d.conv.retPtr then 1 else 0) + d.fsig.params.length) E n im)
    (oracle : Oracle) :
    SigHookSoundAligned d.conv d.fsig.req (sem oracle) charge ((im.before E).hook oracle) := by
  intro penv ws rp h w hA hwf hreq hw hR hal
  have hl : ws.length = d.fsig.params.length := Flat.ArgsHold.length hA
  -- the call's words denote the environment under the interface's kinds
  have hden : ArgsDenote h penv d.conv.kinds ws :=
    argsDenote_of_hold penv _ ws 0 hkinds.length (wordParam_iff d.conv) hkinds.noSlice
      (fun i hi => hfits.words i (by simpa using hi)) hA
  have htake : ws.take (IfaceConv.ofValue d).words = ws := by
    apply List.take_of_length_le
    simp only [IfaceConv.words, IfaceConv.kinds, IfaceConv.ofValue, kinds_words_sum, hkinds.length, hl,
      Nat.le_refl]
  -- a frame holding the call's words in C's argument registers agrees with the call's words
  obtain ⟨vs', hvs⟩ := argsAt_list k ((IfaceConv.ofValue d).cArgs ws rp) (by
    rw [← sigArgs_cArgs hkinds hl rp]; simpa [slotArgs_length] using hsix)
  have hLA : LocsAgree E (movedArgs E (sigWords d.conv ws rp)) vs' :=
    movedArgs_agree (agree_slotArgs hE.pins (by rw [sigArgs_cArgs hkinds hl rp]; exact hvs))
  have hLA' : LocsAgree E vs' (movedArgs E (sigWords d.conv ws rp)) := fun p hp => (hLA p hp).symm
  have entry : IfaceEntry k (IfaceConv.ofValue d) ws rp h vs' penv :=
    { args := hvs
      denotes := by rw [htake]; exact hden
      disjoint := by rw [htake]; exact lent_mutDisjoint hkinds hR
      noWrap := fun b n m hm => hR.2 _ (mem_sigLent_of_lent hkinds (by rwa [htake] at hm))
      resAligned := fun hp => hal (by
        simpa [SigConv.retPtr, IfaceConv.way, IfaceConv.ofValue] using hp)
      wf := hwf
      req := hreq }
  have hmean := hE.reads.mean oracle _ _ h w hLA
  have hcore := hI.core oracle ws rp h w vs' penv entry hw
  rw [htake] at hcore
  refine
    { pre := hE.reads.pre oracle _ _ h w hLA' (hI.pre oracle ws rp h w vs' penv entry)
      world := by simp only [Imp.hook, Imp.before, hmean]; exact hcore.world
      cost := by
        simp only [Imp.hook, Imp.before]
        rw [hE.reads.cost oracle _ _ h w hLA]
        exact hI.cost oracle ws rp h w vs' penv entry
      keeps := ?_
      result := ?_ }
  · -- bytes outside the call's lent ranges are outside the interface's writable ones
    intro hrun a ha hout
    simp only [Imp.hook, Imp.before, hmean] at hrun ⊢
    refine hcore.keeps hrun (UInt64.ofNat a) fun b n hm hin => ?_
    rw [UInt64.toNat_ofNat_of_lt' ha] at hin
    exact hout _ (mem_sigLent_of_lent hkinds hm) hin
  · -- the result in words or at the result address
    intro hrun
    simp only [Imp.hook, Imp.before, hmean] at hrun ⊢
    have hR' := hcore.rets hrun
    cases hc : d.conv.ret with
    | none => exact absurd hc hret
    | words =>
      simp only [IfaceConv.RetAt, IfaceConv.way, IfaceConv.ofValue, hc] at hR'
      simpa [SigRetAt, SigConv.retPtr, hc] using hR'
    | ptr =>
      simp only [IfaceConv.RetAt, IfaceConv.way, IfaceConv.ofValue, hc] at hR'
      obtain ⟨hr1, B, hB, hrd⟩ := hR'
      simp only [SigRetAt, SigConv.retPtr, hc]
      exact ⟨hr1, hrd ▸ hB⟩

/-- An import that meets an interface without `&mut` outputs, whose parameters are words or
references and whose result comes back in words, realizes the interface's meaning as the hook
through which the module's open run calls it, within the interface's charge. This is what
`CallSigOk` asks of an import's call by signature. It is `ImpIface.sigHookAligned`, whose alignment
premise is empty for a result in words. -/
theorem ImpIface.sigHook {k n : Nat} {E : RegAlloc.LocMap} {d : IfaceDecl}
    {sem : Oracle → Env d.fsig.params → World → d.fsig.ret.carrier × World}
    {charge : CallCost d.fsig.params} {stack : Nat} {im : Imp}
    (hI : ImpIface k (IfaceConv.ofValue d) sem charge stack im)
    (hkinds : SigKindsRef d.conv d.fsig.params) (hfits : d.conv.Fits d.fsig.params d.fsig.ret)
    (hret : d.conv.ret = .words) (hsix : d.fsig.params.length ≤ 6)
    (hE : ImpAtEntry k d.fsig.params.length E n im) (oracle : Oracle) :
    SigHookSound d.conv d.fsig.req (sem oracle) charge ((im.before E).hook oracle) := by
  have hp : d.conv.retPtr = false := by simp [SigConv.retPtr, hret]
  exact (ImpIface.sigHookAligned hI hkinds hfits (by simp [hret]) (by simpa [hp] using hsix)
    (by simpa [hp] using hE) oracle).toSound hp

end Millipede.Comp.X64
