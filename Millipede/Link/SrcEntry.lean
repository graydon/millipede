module

public import Millipede.Link.SrcEntryRel
public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# The entry of an export

An export is entered with its argument words rather than from a caller's frame, so the lowering's
simulation of a call, which builds the callee's hypotheses `MHyp` from the caller's, does not apply
to it. This module builds those hypotheses directly from the facts that hold at the entry, for
every parameter kind: the safety of the body, which the safety precondition `SafePre` gives, and the
layout of the lent ranges, which the source precondition `SrcPre` gives. The entry frame holds the region base in slot `BP`, zeros in the other fixed
slots, and the words of the parameters kept in frame slots from slot `FR` on, last first, which is
the frame that a call's `callOps` builds. The other parameters are in the callee's region at the
base, where the entry stub has placed them, and the referents of references and slices lie where the
caller lent them, below the base.

Theorem map:
- `ExportEntry.mhyp`: the entry's facts `ExportEntry` give `MHyp` at the entry, for every
  environment the argument words denote. The layout comes from `lay_kind` (fed by
  `MutDisjoint.mutSep` and `ExportEntry.below`), the frame relation from `fenvRel_kind`, the memory
  relation from `menvRel_kind`, the span bound from `above_kind` and `ArgsDenote.ranges_in`, and
  the body's safety from `ExportEntry.safe`.
- `ExportEntry.msim`: with `lowerM_sound`, the lowered body run from the entry state simulates the
  body's Core execution in that environment.
- `entry_writeBack`: when the body returns in a split tail mode, each component it leaves at a
  reference or slice parameter is in memory at that parameter's address, from
  `kindSI_getD_lent` and `slotW_kind_slot?`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The entry frame of an export called with region base `base` and slot words `ws`: the base in
slot `BP`, zeros in the other fixed slots, and the slot words from slot `FR` on, last word first, as
a call's `callOps` lays them out. This is data. -/
def exportFrame (base : UInt64) (ws : List UInt64) : Frame :=
  Frame.ofList (base :: (List.replicate (FR - 1) 0 ++ ws.reverse))

/-- The static facts about an export's body, with parameters of kinds `ks` of which `wp` marks the
ones kept in frame slots, that its lowering's hypotheses need in the tail mode `tmc` in which it is
compiled. This is proof-only evidence. -/
structure ExportStatic {ps : List Ty} {r : Ty} (body : Exp [] ps r) (ks : List ParamKind)
    (wp : Nat → Bool) (tmc : Tl) : Prop where
  /-- the body can produce its value in tail mode `tmc` -/
  conf : body.Conf tmc = true
  /-- the tail mode fits the parameters' locations and writable flags -/
  tmOk : tmc.Ok (kindW ks) (slotW wp (kindLocs ps ks 0) 0)
  /-- the tail mode writes no variable in place -/
  vars : tmc.vars = []
  /-- the result's destination fits in the result's size -/
  dsz : tmc.dsz r ≤ r.size
  /-- the body writes only its writable parameters -/
  restr : body.Restr (kindW ks)
  /-- the body's building blocks are lawful -/
  lawful : body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : body.Frozen
  /-- the memory lowering accepts the body -/
  memOk : body.memOk = true
  /-- the body never takes the address of a parameter kept in a frame slot -/
  noAddr : ∀ i, ((slotW wp (kindLocs ps ks 0) 0).getD i default).isSlot = true → body.noAddr i = true
  /-- the body uses every slice parameter only through its elements -/
  views : ∀ i m, ks.getD i .word = .slice m → body.VSafe i tmc = true

/-- The place of an export's entry in its run, for a data region at `D`: the region base `bp` lies
in the span with room for the frame and the memory the body needs above it, the data region starts
inside the span, and the world has not halted. This is proof-only evidence. -/
structure ExportRoom (run : RunSetting) {ps : List Ty} {r : Ty} (body : Exp [] ps r)
    (ks : List ParamKind) (D : UInt64) (bp : Nat) (w : World) : Prop where
  /-- the frame starts inside the span -/
  lo : run.span.lo ≤ bp
  /-- the frame and the memory the body needs above it end inside the span -/
  room : bp + (kindFrame ps ks + r.size) + body.memNeed ≤ run.span.hi
  /-- the data region, where lent ranges lie, starts inside the span -/
  dataLo : run.span.lo ≤ D.toNat
  /-- the program has not halted -/
  notHalted : w.halted = false

/-- The facts at the entry of the export `src`, entered with argument words `vs` and memory `h` in
world `w`, with region base `bp` and word-parameter predicate `wp`, in a program whose data region
is the `M` bytes at `D`. This is proof-only evidence. -/
structure ExportEntry (run : RunSetting) (src : ExportSrc) (D : UInt64) (M : Nat)
    (vs : List UInt64) (h : Heap) (w : World) (tmc : Tl) (wp : Nat → Bool) (bp : Nat) : Prop where
  /-- the `&mut` ranges are apart from each other and from every other lent range -/
  disjoint : MutDisjoint (refRanges src.fn.params src.kinds (vs.take src.words))
  /-- every lent range ends at or below the base `bp` of the callee's scratch memory -/
  below : ∀ r ∈ refRanges src.fn.params src.kinds (vs.take src.words), r.1 + r.2.1 ≤ bp
  /-- the body's static facts -/
  static : ExportStatic src.fn.body src.kinds wp tmc
  /-- the frame's place in the run -/
  room : ExportRoom run src.fn.body src.kinds D bp w
  /-- the entry stub has placed the parameters not kept in frame slots -/
  stub : StubPlaced h bp wp src.fn.params src.kinds (vs.take src.words) 0 0

/-- An export entered with the entry facts `ExportEntry` has the lowering's hypotheses `MHyp` at the
entry frame for every environment its argument words denote and from which its body is safe,
whatever its parameters' kinds. The layout follows from the disjointness of `&mut` ranges and from
the lent ranges lying below the base, and the frame and memory relations from the denotation and
the stub's placement. -/
theorem ExportEntry.mhyp (run : RunSetting) {src : ExportSrc} {D : UInt64} {M : Nat}
    {vs : List UInt64} {h : Heap} {w : World} {tmc : Tl} {wp : Nat → Bool} {bp : Nat}
    (E : ExportEntry run src D M vs h w tmc wp bp)
    (env : Env src.fn.params) (hd : ArgsDenote D M h env src.kinds (vs.take src.words))
    (hsafe : src.fn.body.safe run.oracle .nil env w) :
    MHyp run src.fn.body tmc
      (exportShape src.fn.params src.fn.ret src.kinds wp (vs.take src.words) bp)
      (kindFrame src.fn.params src.kinds) env
      (exportFrame (UInt64.ofNat bp) (slotWords wp src.kinds (vs.take src.words) 0)) h w := by
  have hst := E.static; have hroom := E.room
  have hlo := hroom.lo; have hrm := hroom.room; have hhi := run.span.hi_lt
  have hfit := ArgsDenote.kindsFit env _ _ hd
  -- the layout: `&mut` ranges are apart and every lent range lies below the base
  have hlay0 := lay_kind wp bp src.fn.params src.kinds (vs.take src.words) 0 0 hfit
    (fun r hr => E.below r hr) E.disjoint.mutSep
  simp only [Nat.zero_add] at hlay0
  refine ⟨hst.conf, hst.tmOk, hst.restr, hst.lawful, hst.frozen,
    HoleAv.none_of (kindSI_hole _ _ _ _ _), hlay0.mono (Nat.le_add_right _ _), ?_,
    hlay0.away (Nat.le_refl _), ?_, ?_,
    menvRel_kind wp bp env _ _ 0 0 hd E.stub,
    hsafe, hroom.notHalted, by
      simp only [exportShape]; omega, vs_kind fun i m hm => hst.views i m hm,
    ⟨slotsOk_kind _ _ _ _ _, fenvRel_kind wp _ bp env _ _ 0 0 hd fun i _ => ?_, fun i hi =>
      ⟨hst.noAddr i hi, by rw [hst.vars]; exact List.not_mem_nil⟩⟩, hlo,
    above_kind hlo _ _ _ 0 hfit fun r hr =>
      Nat.le_trans hroom.dataLo (ArgsDenote.ranges_in env _ _ hd r hr).1⟩
  · have := hst.dsz; simp only [exportShape]; omega
  · simp only [exportShape]; unfold UInt64.size at hhi ⊢; omega
  · rfl
  · -- the slot words sit from slot `FR` on
    exact entryFrame_slot _ _ i

/-- The lowered body of an export, run from its entry frame and memory with the entry facts
`ExportEntry`, simulates the body's Core execution in every environment the words
denote and from which the body is safe: it returns, or halts, in the world of the Core execution, with the result where the tail
mode `tmc` puts it, in every run setting whose hooks fit the body's calls. This is `lowerM_sound`
applied to `ExportEntry.mhyp`. -/
theorem ExportEntry.msim (run : RunSetting) {src : ExportSrc} {D : UInt64} {M : Nat}
    {vs : List UInt64} {h : Heap} {w : World} {tmc : Tl} {wp : Nat → Bool} {bp : Nat}
    (E : ExportEntry run src D M vs h w tmc wp bp)
    (env : Env src.fn.params) (hd : ArgsDenote D M h env src.kinds (vs.take src.words))
    (hsafe : src.fn.body.safe run.oracle .nil env w) (hok : src.fn.body.HookOk run) (k : List Kont) (c : Nat) :
    let shape := exportShape src.fn.params src.fn.ret src.kinds wp (vs.take src.words) bp
    MSim run ⟨lowerM src.fn.body tmc (shape.code (kindFrame src.fn.params src.kinds)), k,
        exportFrame (UInt64.ofNat bp) (slotWords wp src.kinds (vs.take src.words) 0), h, w, c⟩ k
      (TQ tmc bp (kindFrame src.fn.params src.kinds) shape.locations shape.slotInfo src.fn.ret)
      (Prot bp shape.frameBytes (kindFrame src.fn.params src.kinds) (tmc.dsz src.fn.ret)
        src.fn.params shape.slotInfo shape.writable)
      (src.fn.body.exec run.oracle .nil run.costModel .nil tmc.hb env w)
      (SProt shape.locations shape.writable) :=
  (lowerM_sound run src.fn.body E.static.memOk hok).app (ExportEntry.mhyp run E env hd hsafe) k c

/-- The argument words from parameter `i` on, of parameters of kinds `ks` whose argument words are
`ws`. Their head is parameter `i`'s first word. This is data. -/
def kindRest : List ParamKind → List UInt64 → Nat → List UInt64
  | _, ws, 0 => ws
  | k :: ks, ws, i + 1 => kindRest ks (ws.drop k.words) i
  | [], _, _ + 1 => []

/-- A reference or slice parameter's run-time facts at the entry are those of its kind, read from
its own argument words. -/
theorem kindSI_getD_lent (bp : Nat) :
    ∀ (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) (o i : Nat), KindsFit ps ks ws →
      ks.getD i .word ≠ .word →
      (kindSI bp ps ks ws o).getD i default = (ks.getD i .word).si bp (ps.getD i .unit) (kindRest ks ws i) 0
  | [], [], _, _, _, _, hk => by simp at hk
  | [], _ :: _, _, _, _, hf, _ => hf.elim
  | _ :: _, [], _, _, _, hf, _ => hf.elim
  | t :: ts, k :: ks, ws, o, 0, _, hk => by
    cases k <;> simp_all [kindSI, kindRest, ParamKind.si]
  | t :: ts, k :: ks, ws, o, i + 1, hf, hk => by
    simpa [kindSI, kindRest] using kindSI_getD_lent bp ts ks (ws.drop k.words) (o + k.bytes t) i hf.2
      (by simpa using hk)

/-- A reference or slice parameter is never a slot-resident variable, so its component of a result
is read from memory. -/
theorem slotW_kind_slot? (wp : Nat → Bool) :
    ∀ (ps : List Ty) (ks : List ParamKind) (o j i : Nat), ks.getD i .word ≠ .word →
      ((slotW wp (kindLocs ps ks o) j).getD i default).slot? = none
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | t :: ts, k :: ks, o, j, 0, hk => by
    cases k <;> simp at hk <;> (simp only [kindLocs, slotW, ParamKind.loc]; split <;> rfl)
  | t :: ts, k :: ks, o, j, i + 1, hk => by
    simpa [kindLocs, slotW] using slotW_kind_slot? wp ts ks (o + k.bytes t) (j + 1) i (by simpa using hk)

/-- When an export's lowered body returns in a split tail mode, which leaves components of its
result in place, every component placed at a reference or slice parameter is in memory at the
address that parameter's first argument word holds, over the parameter's extent. So a `&mut`
argument's bytes hold what the Core function hands back through it. This reads `TQ` at the
export's shape through `kindSI_getD_lent` and `slotW_kind_slot?`. -/
theorem entry_writeBack {ps : List Ty} {t : Ty} {ks : List ParamKind} {wp : Nat → Bool}
    {ws : List UInt64} {bp d f0 : Nat} {cs : List (Nat × Nat × Nat)} {v : t.carrier} {f : Frame}
    {m : Heap} (hfit : KindsFit ps ks ws)
    (hq : TQ (.split f0 cs) bp d (slotW wp (kindLocs ps ks 0) 0) (kindSI bp ps ks ws 0) t v f m) :
    ∃ bs, Data.reprBytes v bs ∧ ∀ c ∈ cs, ks.getD c.1 .word ≠ .word →
      let s := (ks.getD c.1 .word).si bp (ps.getD c.1 .unit) (kindRest ks ws c.1) 0
      slice bs c.2.1 (s.lim c.2.2) = rd m s.A (s.lim c.2.2) := by
  obtain ⟨bs, hb, -, hc⟩ := hq
  refine ⟨bs, hb, fun c hcs hk => ?_⟩
  have h1 := hc c hcs
  rw [CompAt.mem (slotW_kind_slot? wp ps ks 0 0 c.1 hk), kindSI_getD_lent bp ps ks ws 0 c.1 hfit hk,
    rdS_none (by cases e : ks.getD c.1 .word <;> simp_all [ParamKind.si])] at h1
  exact h1

end Millipede.Comp.X64
