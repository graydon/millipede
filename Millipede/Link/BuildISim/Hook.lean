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

The bridge holds for an interface without `&mut` outputs (`IfaceConv.ofValue`) whose convention is
the one its types give (`SigConv.ofTypes`), so that every parameter is a word or a reference
(`SigKindsRef`), with at most six argument words, and whose result comes back in words or through
memory, which `RetWay.ofValue` always chooses. It holds as well for an interface with `&mut` outputs
(`IfaceConv.ofRef`) whose kinds are those of its modes, as the hook that `lowerCallRefSig_sound`
takes (`RefSigHookSound`), when no parameter is a slice and the meaning keeps full the cells of each
`&mut` value. The caller's contract gives a slice's whole referent but not that its value is a view
of the cells its length word counts, which the interface's entry asks.

## Theorem map

- `SigKindsRef.of_kinds`: the convention the types give has one word or reference per parameter.
- `argsAt_argFrame`: the moved words hold up to six C argument words in their registers.
- `argsDenote_of_hold`: argument words that hold an environment by the signature's convention
  denote it under the interface's kinds; with `sigWords_cArgs` and `argsAt_argFrame` it gives
  `sigEntry_args`, the argument part of the interface's entry.
- `refRanges_proj` and `lent_perm`: the interface's lent ranges are the call's lent ranges
  (`sigLent`) in another order, so `lent_mutDisjoint` and the bound of each range follow from
  `RangesApart`.
- `keeps_of_iface` and `sigRetAt_of_retAt`: the interface's kept bytes and result are the hook's.
- `ImpIface.sigHook`: the bridge, from the fields of `ImpIface` at the moved words.
- `refRanges_perm_modes` and `lent_perm_ref`: with `&mut` outputs, the interface's lent ranges are
  the call's writable ranges and shared referents, tagged, in another order, so `mutDisjoint_tagged`
  gives the interface's apartness from `RefRangesApart`.
- `finalAt_of_outs`: the interface's outputs are the final values `RModes.FinalAt` asks for.
- `refSigHook`: the bridge for an interface with `&mut` outputs.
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

/-- The convention that the types give a function whose parameters are all passed by value has one
kind per parameter, each a word or a reference. -/
theorem SigKindsRef.of_kinds {c : SigConv} {ps : List Ty} {r : Ty}
    (h : c.kinds = (SigConv.ofTypes ps r).kinds) : SigKindsRef c ps where
  length := by simp [h, SigConv.ofTypes]
  noSlice := by
    intro kd hk m
    simp only [h, SigConv.ofTypes, List.mem_map, List.mem_range] at hk
    obtain ⟨j, -, rfl⟩ := hk
    split <;> simp

theorem paramKind_words (kd : ParamKind) : kd.words = 1 := by cases kd <;> rfl

/-- The arguments hold one word per parameter. -/
theorem ArgsHold.length {wp : Nat → Bool} {h : Heap} : ∀ {ps : List Ty} {penv : Env ps}
    {ws : List UInt64} {j : Nat}, ArgsHold wp h penv ws j → ws.length = ps.length
  | _, .nil, [], _, _ => rfl
  | _, .cons _ _, _ :: _, _, hA => by simp [ArgsHold.length hA.2]
  | _, .nil, _ :: _, _, hA => hA.elim
  | _, .cons _ _, [], _, hA => hA.elim

/-- Argument words that hold an environment by a convention that passes parameter `j + i` as a word
exactly when its kind is `.word` denote it under those kinds after any word `prev`, when no kind is
a slice. -/
theorem argsDenote_of_hold {wp : Nat → Bool} {h : Heap} :
    ∀ {ps : List Ty} (env : Env ps) (ks : List ParamKind) (ws : List UInt64) (j : Nat) (prev : UInt64),
      ks.length = ps.length → (∀ i (hi : i < ks.length), wp (j + i) = true ↔ ks[i] = .word) →
      (∀ kd ∈ ks, ∀ m, kd ≠ .slice m) →
      (∀ i, wp (j + i) = true → (ps.getD i .unit).wordTy = true) →
      ArgsHold wp h env ws j → ArgsDenote h env ks ws prev
  | _, .nil, [], [], _, _, _, _, _, _, _ => trivial
  | _, .cons (t := t) v env, kd :: ks, w :: ws, j, _, hl, hk, hs, hwt, H => by
    simp only [ArgsHold] at H
    refine ⟨?_, argsDenote_of_hold env ks ws (j + 1) w (by simpa using hl)
      (fun i hi => by
        have := hk (i + 1) (by simpa using hi)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this)
      (fun kd' hk' => hs kd' (List.mem_cons_of_mem _ hk'))
      (fun i hi => by
        have := hwt (i + 1) (by rwa [show j + (i + 1) = j + 1 + i by omega])
        simpa using this) H.2⟩
    -- the first parameter: a word holds its value, a reference its referent's bytes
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
  | _, .nil, _ :: _, _, _, _, hl, _, _, _, _ => by simp at hl
  | _, .cons _ _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | _, .nil, [], _ :: _, _, _, _, _, _, _, H => by simp [ArgsHold] at H
  | _, .cons _ _, _ :: _, [], _, _, _, _, _, _, H => by simp [ArgsHold] at H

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

/-- The call's words from slot `FR` are the interface's C argument words: the result address
when the result comes back through memory, then the parameters' words, the last parameter's first. -/
theorem sigWords_cArgs {x : IfaceConv} (hk : SigKindsRef x.decl.conv x.params) {ws : List UInt64}
    (hl : ws.length = x.params.length) (rp : UInt64) :
    (sigWords x.decl.conv ws rp).drop FR = x.cArgs ws rp := by
  have hw := cArgWords_one x.kinds ws (by rw [hl, hk.length])
  cases hr : x.decl.conv.ret <;>
    simp [sigWords, IfaceConv.cArgs, IfaceConv.way, IfaceConv.kinds, SigConv.retPtr, hr, hw]

/-- At a call by signature whose argument words hold an environment, the interface's entry reads
all of them, they denote the environment, and the moved frame holds the C argument words in their
registers. This is the part of `IfaceEntry` that does not depend on the lent ranges. -/
theorem sigEntry_args {k : Nat} {x : IfaceConv} {r : Ty} (hkinds : SigKindsRef x.decl.conv x.params)
    (hfits : x.decl.conv.Fits x.params r)
    (hsix : (if x.decl.conv.retPtr then 1 else 0) + x.params.length ≤ 6)
    {penv : Env x.params} {ws : List UInt64} {h : Heap} (rp : UInt64)
    (hA : ArgsHold x.decl.conv.wordParam h penv ws 0) :
    ws.take x.words = ws ∧ ArgsDenote h penv x.kinds ws 0 ∧
      ArgsAt k (x.cArgs ws rp) (Frame.ofList (argFrame k ((sigWords x.decl.conv ws rp).drop FR))) := by
  have hl : ws.length = x.params.length := ArgsHold.length hA
  have hc := sigWords_cArgs hkinds hl rp
  refine ⟨List.take_of_length_le ?_, argsDenote_of_hold penv _ ws 0 0 hkinds.length
    (wordParam_iff x.decl.conv) hkinds.noSlice (fun i hi => hfits.words i (by simpa using hi)) hA, ?_⟩
  · simp only [IfaceConv.words, kinds_words_sum, hkinds.length, hl, Nat.le_refl]
  · rw [hc]
    refine argsAt_argFrame k ?_
    rw [← hc]
    simp only [sigWords, List.drop_append, List.length_replicate, Nat.sub_self, List.drop_zero]
    split <;> simp_all <;> omega

/-! ## Lent ranges -/

/-- The interface's ranges of reference parameters, without their write flags, are the copies the
call by signature passes by address. -/
theorem refRanges_proj {wp : Nat → Bool} :
    ∀ (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) (j : Nat) (prev : UInt64),
      ks.length = ps.length → (∀ i (hi : i < ks.length), wp (j + i) = true ↔ ks[i] = .word) →
      (∀ kd ∈ ks, ∀ m, kd ≠ .slice m) →
      (refRanges ps ks ws prev).map (fun r => (r.1, r.2.1)) = copyRanges wp ps ws j
  | [], [], _, _, _, _, _, _ => by simp [refRanges, copyRanges]
  | t :: ts, kd :: ks, [], j, _, _, _, _ => by simp [refRanges, copyRanges]
  | t :: ts, kd :: ks, w :: ws, j, _, hl, hk, hs => by
    have ih := refRanges_proj ts ks ws (j + 1) w (by simpa using hl)
      (fun i hi => by
        have := hk (i + 1) (by simpa using hi)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this)
      (fun kd' hk' => hs kd' (List.mem_cons_of_mem _ hk'))
    have hk0 := hk 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hk0
    simp only [refRanges, copyRanges, List.map_append, ih]
    cases hw : wp j
    · cases kd with
      | word => exact absurd (hk0.2 rfl) (by simp [hw])
      | ref m => simp [ParamKind.range, ParamKind.argWords]
      | slice m => exact absurd rfl (hs _ List.mem_cons_self m)
    · rw [hk0.1 hw]; simp [ParamKind.range]
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl

/-- The interface's lent ranges of a call, without their write flags, are the call's lent ranges
by signature in another order: the result's range comes last rather than first. -/
theorem lent_perm {d : IfaceDecl} (hk : SigKindsRef d.conv d.fsig.params) (ws : List UInt64)
    (rp : UInt64) :
    (((IfaceConv.ofValue d).lent ws rp).map (fun r => (r.1, r.2.1))).Perm
      (sigLent d.conv d.fsig.params d.fsig.ret ws rp) := by
  simp only [IfaceConv.lent, sigLent, List.map_append]
  rw [show (IfaceConv.ofValue d).params = d.fsig.params from rfl,
    show (IfaceConv.ofValue d).kinds = d.conv.kinds from rfl,
    refRanges_proj d.fsig.params d.conv.kinds ws 0 0 hk.length (wordParam_iff d.conv) hk.noSlice]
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

/-! ## Keeps and result -/

/-- An outcome that keeps every byte outside the interface's writable lent ranges keeps every byte
outside the ranges `lent`, when each writable lent range of the interface is one of `lent`. -/
theorem keeps_of_iface {x : IfaceConv} {ws : List UInt64} {rp : UInt64} {h : Heap} {o : Outcome}
    {lent : List (Nat × Nat)}
    (hk : o.world.halted = false → ∀ a : UInt64,
      (∀ b n, (b, n, true) ∈ x.lent ws rp → ¬ InR b n a.toNat) → o.bytes a = h a)
    (hsub : ∀ b n, (b, n, true) ∈ x.lent ws rp → (b, n) ∈ lent) :
    o.world.halted = false → ∀ a, a < 2 ^ 64 → (∀ y ∈ lent, ¬ InR y.1 y.2 a) →
      o.bytes (UInt64.ofNat a) = h (UInt64.ofNat a) :=
  fun hrun a ha hout => hk hrun _ fun b n hm hin => by
    rw [UInt64.toNat_ofNat_of_lt' ha] at hin
    exact hout _ (hsub b n hm) hin

/-- An outcome that holds a declared result as the interface's convention returns it holds it as the
call by signature reads it, when the result comes back in words or through memory. -/
theorem sigRetAt_of_retAt {x : IfaceConv} (hret : x.decl.conv.ret ≠ .none) {v : x.res.carrier}
    {rp : UInt64} {o : Outcome} (hR : x.RetAt v rp o) :
    SigRetAt x.decl.conv x.res v rp ⟨o.rets, o.bytes, o.world⟩ := by
  cases hc : x.decl.conv.ret with
  | none => exact absurd hc hret
  | words =>
    simp only [IfaceConv.RetAt, IfaceConv.way, hc] at hR
    simpa [SigRetAt, SigConv.retPtr, hc] using hR
  | ptr =>
    simp only [IfaceConv.RetAt, IfaceConv.way, hc] at hR
    obtain ⟨hr1, B, hB, hrd⟩ := hR
    simp only [SigRetAt, SigConv.retPtr, hc]
    exact ⟨hr1, hrd ▸ hB⟩

/-! ## The hook -/

/-- An import that meets an interface without `&mut` outputs, whose convention is the one its types
give (`SigConv.ofTypes`), with at most six argument words, and whose result comes back in words or through
memory, realizes the interface's meaning within the interface's charge as the hook through which
the module's open Flat run calls it by signature (`Imp.bySig`).

The proof reads the entry's arguments with `sigEntry_args`; the call's lent ranges are the
interface's (`lent_perm`), which gives the interface's entry there, and the fields of `ImpIface` at
that entry give the hook's. -/
theorem ImpIface.sigHook {k : Nat} {d : IfaceDecl}
    {sem : Oracle → Env d.fsig.params → World → d.fsig.ret.carrier × World}
    {charge : CallCost d.fsig.params} {stack : Nat} {im : Imp}
    (hI : ImpIface k (IfaceConv.ofValue d) sem charge stack im)
    (hconv : d.conv.kinds = (SigConv.ofTypes d.fsig.params d.fsig.ret).kinds) (hfits : d.conv.Fits d.fsig.params d.fsig.ret)
    (hret : d.conv.ret ≠ .none)
    (hsix : (if d.conv.retPtr then 1 else 0) + d.fsig.params.length ≤ 6) (oracle : Oracle) :
    SigHookSound d.conv d.fsig.req (sem oracle) charge ((im.bySig k).hook oracle) := by
  have hkinds := SigKindsRef.of_kinds hconv
  intro penv ws rp h w hA hwf hreq hw hR
  obtain ⟨htake, hden, hargs⟩ := sigEntry_args (x := IfaceConv.ofValue d) (k := k) hkinds hfits hsix rp hA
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
  exact
    { pre := hI.pre oracle ws rp h w _ penv entry
      world := hcore.world
      cost := hI.cost oracle ws rp h w _ penv entry
      keeps := keeps_of_iface hcore.keeps fun _ _ hm => mem_sigLent_of_lent hkinds hm
      result := fun hrun => sigRetAt_of_retAt hret (hcore.rets hrun) }

/-! ## Reference arguments -/

/-- Ranges, each an address and a size, tagged with whether the callee may write them. This is
data. -/
def tagRanges (writable : Bool) (rs : List (Nat × Nat)) : List (Nat × Nat × Bool) :=
  rs.map fun r => (r.1, r.2, writable)

/-- The kind of a reference parameter that is not a slice is a reference, and its referent lends
all its bytes whatever the length before it. -/
theorem ofRef_noSlice {t : Ty} {m : Bool} (h : ∀ m', ParamKind.ofRef t m ≠ .slice m') :
    ParamKind.ofRef t m = .ref m ∧ ∀ len, t.lenBytes len = t.size := by
  unfold ParamKind.ofRef at h ⊢
  unfold Ty.lenBytes
  split <;> simp_all

/-- The interface's ranges of the parameters of modes `modes`, when no kind is a slice, are the
call's writable ranges (`RModes.mutRanges`) tagged writable and its shared referents
(`RModes.shrRanges`) tagged read-only, in another order. -/
theorem refRanges_perm_modes {wp : Nat → Bool} : ∀ {ps os : List Ty} (modes : RModes ps os)
    (penv : Env ps) (ws : List UInt64) (j len len' : Nat) (prev : UInt64),
    ws.length = ps.length → (∀ kd ∈ modes.convKinds wp j, ∀ m, kd ≠ .slice m) →
    (refRanges ps (modes.convKinds wp j) ws prev).Perm
      (tagRanges true (modes.mutRanges wp penv ws j len) ++ tagRanges false (modes.shrRanges penv ws len'))
  | _, _, .nil, _, [], _, _, _, _, _, _ => by
    simp [refRanges, RModes.mutRanges, RModes.shrRanges, tagRanges]
  | _, _, .own (t := t) m, penv, w :: ws, j, _, _, _, hl, hs => by
    have ih := refRanges_perm_modes m penv.tail ws (j + 1) (t.num penv.head) (t.num penv.head) w
      (by simpa using hl) fun kd hk => hs kd (List.mem_cons_of_mem _ hk)
    cases hw : wp j <;>
      simpa [refRanges, RModes.mutRanges, RModes.shrRanges, RModes.convKinds, ParamKind.range,
        ParamKind.argWords, ParamKind.isMut, tagRanges, hw] using ih
  | _, _, .shr (t := t) m, penv, w :: ws, j, _, len', _, hl, hs => by
    have ih := refRanges_perm_modes m penv.tail ws (j + 1) 0 0 w
      (by simpa using hl) fun kd hk => hs kd (List.mem_cons_of_mem _ hk)
    obtain ⟨hk, hb⟩ := ofRef_noSlice (hs _ List.mem_cons_self)
    simp only [RModes.convKinds, hk, refRanges, RModes.mutRanges, RModes.shrRanges, hb, tagRanges,
      ParamKind.range, ParamKind.argWords, ParamKind.isMut, List.map_cons, Option.map_some,
      Option.toList_some, List.singleton_append] at ih ⊢
    exact (ih.cons _).trans List.perm_middle.symm
  | _, _, .mut (t := t) m, penv, w :: ws, j, len, _, _, hl, hs => by
    have ih := refRanges_perm_modes m penv.tail ws (j + 1) 0 0 w
      (by simpa using hl) fun kd hk => hs kd (List.mem_cons_of_mem _ hk)
    obtain ⟨hk, hb⟩ := ofRef_noSlice (hs _ List.mem_cons_self)
    simp only [RModes.convKinds, hk, refRanges, RModes.mutRanges, RModes.shrRanges, hb, tagRanges,
      ParamKind.range, ParamKind.argWords, ParamKind.isMut, List.map_cons, Option.map_some,
      Option.toList_some, List.cons_append] at ih ⊢
    exact ih.cons _
  | _, _, .nil, _, _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _, _, .own _, _, [], _, _, _, _, hl, _ => by simp at hl
  | _, _, .shr _, _, [], _, _, _, _, hl, _ => by simp at hl
  | _, _, .mut _, _, [], _, _, _, _, hl, _ => by simp at hl

/-- Writable ranges apart from each other and from the read-only ones, tagged and listed together,
are apart as `MutDisjoint` asks. -/
theorem mutDisjoint_tagged {lent shared : List (Nat × Nat)} (hR : RefRangesApart lent shared) :
    MutDisjoint (tagRanges true lent ++ tagRanges false shared) := by
  simp only [MutDisjoint, tagRanges, List.pairwise_append, List.pairwise_map, List.mem_map]
  refine ⟨hR.1.imp fun hx _ => hx, ?_, ?_⟩
  · exact List.pairwise_of_forall fun _ _ h => by simp at h
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
    exact hR.2.1 x hx y hy

/-- The interface's lent ranges at a call with reference arguments are, in another order, the
call's writable ranges (`refLent`) tagged writable and its shared referents tagged read-only, when no
kind is a slice. -/
theorem lent_perm_ref {d : IfaceDecl} {r : Ty} {os : List Ty} {modes : RModes d.fsig.params os}
    {hret : d.fsig.ret = .pair r (.tup os)} (hkconv : d.conv.kinds = modes.convKinds d.conv.wordParam 0)
    (hns : ∀ kd ∈ d.conv.kinds, ∀ m, kd ≠ .slice m) {penv : Env d.fsig.params} {ws : List UInt64}
    (rp : UInt64) (hl : ws.length = d.fsig.params.length) :
    ((IfaceConv.ofRef d modes hret).lent ws rp).Perm
      (tagRanges true (refLent d.conv modes r penv ws rp) ++ tagRanges false (modes.shrRanges penv ws 0)) := by
  have hp := refRanges_perm_modes modes penv ws 0 0 0 0 hl (hkconv ▸ hns)
  have hres : (IfaceConv.ofRef d modes hret).resRange rp =
      tagRanges true (if d.conv.retPtr then [(rp.toNat, r.size)] else []) := by
    cases hc : d.conv.ret <;>
      simp [IfaceConv.resRange, IfaceConv.way, IfaceConv.ofRef, SigConv.retPtr, hc, tagRanges]
  rw [IfaceConv.lent, hres]
  simp only [IfaceConv.params, IfaceConv.kinds, IfaceConv.ofRef, refLent, hkconv, tagRanges,
    List.map_append] at hp ⊢
  exact List.perm_iff_count.2 fun a => by
    have := hp.count_eq a
    simp only [List.count_append] at this ⊢
    omega

/-- The final values `outs` of the `&mut` parameters of modes `modes` keep full the cells that their
values in `penv` have full, as `RModes.FinalAt` asks besides the bytes. This is proof-only. -/
def _root_.Millipede.RModes.KeepsFull :
    {ps os : List Ty} → RModes ps os → Env ps → (Ty.tup os).carrier → Prop
  | _, _, .nil, _, _ => True
  | _, _, .own m, env, outs => m.KeepsFull env.tail outs
  | _, _, .shr m, env, outs => m.KeepsFull env.tail outs
  | _, _, .mut m, env, outs =>
    (∀ n, OccsFull n (Data.occs env.head) → OccsFull n (Data.occs outs.1)) ∧ m.KeepsFull env.tail outs.2

/-- Memory that holds the interface's outputs of modes `modes` holds the final values at the
`&mut` referents as `RModes.FinalAt` asks, when the final values keep full the cells their values
had full and no kind is a slice. -/
theorem finalAt_of_outs {wp : Nat → Bool} {h : Heap} : ∀ {ps os : List Ty} (modes : RModes ps os)
    (penv : Env ps) (outs : (Ty.tup os).carrier) (ws : List UInt64) (j : Nat) (prev : UInt64),
    ws.length = ps.length → (∀ kd ∈ modes.convKinds wp j, ∀ m, kd ≠ .slice m) →
    modes.KeepsFull penv outs →
    OutsDenote h (mutParams ps (IfaceConv.maskKinds (modes.convKinds wp j) (modes.kinds.map (· == .mut)))
      ws prev) os outs →
    modes.FinalAt h penv outs ws
  | _, _, .nil, _, _, [], _, _, _, _, _, _ => trivial
  | _, _, .own m, penv, outs, w :: ws, j, _, hl, hs, hf, hO => by
    simp only [RModes.convKinds, RModes.kinds, List.map_cons, IfaceConv.maskKinds, mutParams,
      IfaceConv.readOnly_isMut, reduceCtorEq, beq_iff_eq, ite_false, Bool.false_eq_true,
      List.nil_append] at hO
    exact finalAt_of_outs m penv.tail outs ws (j + 1) w (by simpa using hl)
      (fun kd hk => hs kd (List.mem_cons_of_mem _ hk)) hf hO
  | _, _, .shr m, penv, outs, w :: ws, j, _, hl, hs, hf, hO => by
    simp only [RModes.convKinds, RModes.kinds, List.map_cons, IfaceConv.maskKinds, mutParams,
      IfaceConv.readOnly_isMut, reduceCtorEq, beq_iff_eq, ite_false, Bool.false_eq_true,
      List.nil_append] at hO
    exact finalAt_of_outs m penv.tail outs ws (j + 1) w (by simpa using hl)
      (fun kd hk => hs kd (List.mem_cons_of_mem _ hk)) hf hO
  | _, _, .mut (t := t) m, penv, outs, w :: ws, j, _, hl, hs, hf, hO => by
    obtain ⟨hk, -⟩ := ofRef_noSlice (hs _ List.mem_cons_self)
    simp only [RModes.convKinds, RModes.kinds, List.map_cons, IfaceConv.maskKinds, mutParams, hk,
      beq_self_eq_true, ite_true, ParamKind.isMut, ParamKind.argWords, List.singleton_append] at hO
    obtain ⟨⟨B, hB, hrd⟩, hO⟩ := hO
    exact ⟨hrd ▸ hB, hf.1, finalAt_of_outs m penv.tail outs.2 ws (j + 1) w (by simpa using hl)
      (fun kd hk => hs kd (List.mem_cons_of_mem _ hk)) hf.2 hO⟩
  | _, _, .nil, _, _, _ :: _, _, _, hl, _, _, _ => by simp at hl
  | _, _, .own _, _, _, [], _, _, hl, _, _, _ => by simp at hl
  | _, _, .shr _, _, _, [], _, _, hl, _, _, _ => by simp at hl
  | _, _, .mut _, _, _, [], _, _, hl, _, _, _ => by simp at hl

/-- An import that meets an interface with `&mut` outputs of modes `modes`, whose parameters are
words or references of the kinds the modes give, with at most six argument words and a result in
words or through memory, realizes the interface's meaning within its charge as the hook through
which the module's open Flat run calls it by signature, when the meaning keeps full the cells of
each `&mut` value (`RModes.KeepsFull`), which `ImpIface` does not state.

The proof reads the entry's arguments with `sigEntry_args`. The interface's lent ranges are the
call's writable ranges and shared referents in another order (`lent_perm_ref`), so the call's
apartness gives the interface's entry, and `ImpIface` at that entry gives the hook's answers, the
outputs through `finalAt_of_outs`. -/
theorem refSigHook {k : Nat} {d : IfaceDecl} {r : Ty} {os : List Ty} {modes : RModes d.fsig.params os}
    {hret : d.fsig.ret = .pair r (.tup os)}
    {sem : Oracle → Env d.fsig.params → World → d.fsig.ret.carrier × World}
    {charge : CallCost d.fsig.params} {stack : Nat} {im : Imp}
    (hI : ImpIface k (IfaceConv.ofRef d modes hret) sem charge stack im)
    (hkinds : SigKindsRef d.conv d.fsig.params)
    (hkconv : d.conv.kinds = modes.convKinds d.conv.wordParam 0)
    (hfits : d.conv.Fits d.fsig.params r) (hretn : d.conv.ret ≠ .none)
    (hsix : (if d.conv.retPtr then 1 else 0) + d.fsig.params.length ≤ 6)
    (hfull : ∀ oracle penv w, modes.KeepsFull penv (cast (congrArg Ty.carrier hret) (sem oracle penv w).1).2)
    (oracle : Oracle) :
    RefSigHookSound d.conv modes d.fsig.req
      (fun penv w => let o := sem oracle penv w; (cast (congrArg Ty.carrier hret) o.1, o.2)) charge
      ((im.bySig k).hook oracle) := by
  intro penv ws rp h w hA hwf hreq hw hR
  have hl : ws.length = d.fsig.params.length := ArgsHold.length hA
  obtain ⟨htake, hden, hargs⟩ :=
    sigEntry_args (x := IfaceConv.ofRef d modes hret) (k := k) hkinds hfits hsix rp hA
  have hp := lent_perm_ref (hret := hret) (penv := penv) hkconv hkinds.noSlice rp hl
  -- a writable range the interface lends is one the call lends, and every lent range is the call's
  have hsub : ∀ b n m, (b, n, m) ∈ (IfaceConv.ofRef d modes hret).lent ws rp →
      (m = true → (b, n) ∈ refLent d.conv modes r penv ws rp) ∧
        (b, n) ∈ refLent d.conv modes r penv ws rp ++ modes.shrRanges penv ws 0 := by
    intro b n m hm
    have hm' := hp.subset hm
    simp only [tagRanges, List.mem_append, List.mem_map, Prod.mk.injEq] at hm'
    rcases hm' with ⟨y, hy, he⟩ | ⟨y, hy, he⟩ <;> obtain ⟨rfl, rfl, rfl⟩ := he <;> simp [hy]
  -- the interface's entry
  have entry : IfaceEntry k (IfaceConv.ofRef d modes hret) ws rp h
      (argFrame k ((sigWords d.conv ws rp).drop FR)) penv :=
    { args := hargs
      denotes := by rw [htake]; exact hden
      disjoint := by
        rw [htake]
        exact (hp.pairwise_iff fun hxy hm a ha hb =>
          hxy (by rw [Bool.or_comm]; exact hm) a hb ha).2 (mutDisjoint_tagged hR)
      noWrap := fun b n m hm => hR.2.2 _ (hsub b n m (by rwa [htake] at hm)).2
      wf := hwf
      req := hreq }
  have hcore := hI.core oracle ws rp h w _ penv entry hw
  rw [htake] at hcore
  exact
    { pre := hI.pre oracle ws rp h w _ penv entry
      world := hcore.world
      cost := hI.cost oracle ws rp h w _ penv entry
      keeps := keeps_of_iface hcore.keeps fun b n hm => (hsub b n true hm).1 rfl
      result := fun hrun => sigRetAt_of_retAt hretn (hcore.rets hrun)
      outs := fun hrun => finalAt_of_outs modes penv _ ws 0 0 hl (hkconv ▸ hkinds.noSlice)
        (hfull oracle penv w) (by
          have := hcore.writes hrun
          simp only [IfaceConv.outKinds, IfaceConv.kinds, IfaceConv.ofRef, hkconv] at this
          exact this) }

end Millipede.Comp.X64
