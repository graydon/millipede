module

public import Millipede.Link.SrcRoot
public import Millipede.Compile.LowerPadCanon

@[expose] public section

/-!
# The exit stores of an export by value through the result pointer

An export whose parameters are words and whose result comes back through the result pointer is
compiled as the callee of a plain call: it saves the pointer, runs its body and copies the
result through the pointer, which it returns in `RA`. The module front appends the stores that zero
the result's padding through `RA`, so the export leaves the encoding of its result in its caller's
memory. `PadExitVal.Statement` says what that code does, run from the function's own block with
the result range in a block its caller lends.

Theorem map:
- `ValSretEntry.resIn` puts the result range in a lent block apart from the root block.
- `rootSretHyp`: `MHyp` at the root block once the parameters' words are moved down over the result
  pointer, as `rootHyp` gives it for a result in words.
- `valSretBody_sim`: the callee code `sretBody` ends with the pointer in `RA` and the result's bytes
  at it, by `lowerM_sound` from `rootSretHyp` for the body.
- `padExitVal` proves `PadExitVal.Statement` from `valSretBody_sim`, `padStores_run` for the stores
  and `zeroRes_enc` for the bytes they leave.
-/

namespace Millipede.Flat

/-- The code of an export by value whose result goes through the result pointer: the callee code
that a plain call makes, then the stores that zero the result's padding through `RA`. -/
def valExportCode {ps : List Ty} {r : Ty} (body : Exp [] ps r) : Stmt :=
  .seq (.block BP)
    (.seq (sretBody ps.length ((callFrame body).paramBytes - 8) (callFrame body).paramBytes r.size
        (lowerM body (calleeTm body) (calleeCode body)))
      (seqAll (padStores (Shape.padBits r.data.shape) (.slot RA))))

/-- The facts at the entry of an export by value `body` whose result goes through the result
pointer, run from the root block of `start` with the blocks `lent` lent by the caller, frame `G`
holding the result pointer in slot `FR` and the parameters' words after it, environment `env` and
world `w`. This is proof-only evidence. -/
structure ValSretEntry (run : RunSetting) {ps : List Ty} {r : Ty} (body : Exp [] ps r) (start : Start)
    (lent : List Block) (env : Env ps) (G : Frame) (w : World) : Prop where
  /-- every parameter is passed as a word in a frame slot -/
  words : ∀ j, body.wordParam j = true ∨ ps.length ≤ j
  /-- the result goes through the result pointer -/
  sret : body.wordRet = false
  /-- the memory lowering accepts the body -/
  memOk : body.memOk = true
  /-- the run's hooks fit the body's calls -/
  hookOk : body.HookOk run
  /-- the body writes only its parameters -/
  restr : body.Restr (allW ps)
  /-- the body's building blocks are lawful -/
  lawful : body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : body.Frozen
  /-- the body is safe from this environment and world -/
  safe : body.safe run.oracle .nil env w
  /-- the program has not halted -/
  notHalted : w.halted = false
  /-- the root block is the function's own block -/
  size : start.root.size = (callFrame body).data
  /-- the root block and the lent blocks are apart and do not wrap -/
  sep : (Blocks.lending start lent).Sep
  /-- the result range lies in one lent block -/
  covers : ∃ blk ∈ lent, blk.base.toNat ≤ (G FR).toNat ∧
    (G FR).toNat + r.size ≤ blk.base.toNat + blk.size
  /-- the frame holds the parameters' words after the result pointer -/
  frame : EnvWords (shiftFrame ps.length G) env
  /-- a result type with padding is built with its padding at fixed offsets -/
  padOk : (∃ b ∈ Shape.padBits r.data.shape, b = true) → r.Built ∧ r.data.shape.padStatic = true

/-- The export by value `valExportCode body`, entered with the facts `ValSretEntry`, runs while the
live blocks stay apart to a state in the Core run's world at most the Core run's steps later.
Unless that world has halted, the state is back at the continuation, the result pointer is in `RA`,
the result range represents the result and holds its encoding when the result type is built with
padding at fixed offsets, and every byte of a lent block outside the result range is unchanged.
`padExitVal` proves it. -/
def PadExitVal.Statement : Prop :=
  ∀ (run : RunSetting) {ps : List Ty} {r : Ty} (body : Exp [] ps r) (start : Start) (lent : List Block)
    (env : Env ps) (G : Frame) (w : World) (k : List Kont) (c : Nat),
    ValSretEntry run body start lent env G w →
    let out := body.exec run.oracle .nil run.costModel .nil (calleeTm body).hb env w
    ReachLG run ⟨valExportCode body, k, G, start.heap, w, c, Blocks.lending start lent⟩ fun s' =>
      s'.world = out.world ∧ s'.clock ≤ c + out.steps ∧
      (out.world.halted = true ∨
        (s'.cur = .skip ∧ s'.kont = k ∧ s'.frame RA = G FR ∧
          Data.reprBytes out.val (rd s'.mem (G FR).toNat r.size) ∧
          (r.Built → r.data.shape.padStatic = true → rd s'.mem (G FR).toNat r.size = Data.encodeBytes out.val) ∧
          (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
            ¬ InR (G FR).toNat r.size a → s'.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
          s'.blocks.lent = lent))

/-- The result range of an export entered as `ValSretEntry` says lies in a lent block, which the
blocks' separation keeps apart from the function's own block. -/
theorem ValSretEntry.resIn {run : RunSetting} {ps : List Ty} {r : Ty} {body : Exp [] ps r} {start : Start}
    {lent : List Block} {env : Env ps} {G : Frame} {w : World} (E : ValSretEntry run body start lent env G w) :
    (Blocks.lending start lent).Covers (G FR).toNat ((G FR).toNat + r.size) ∧
      Disj start.root.base.toNat start.root.size (G FR).toNat r.size := by
  obtain ⟨blk, hb, h1, h2⟩ := E.covers
  have hap := (List.pairwise_cons.1 E.sep.1).1 blk (by simp [Blocks.lending, Blocks.start, hb])
  refine ⟨⟨blk, by simp [Blocks.reach, Blocks.live, Blocks.lending, Blocks.start, hb], h1, h2⟩, ?_⟩
  simp only [Block.Apart, Blocks.lending, Blocks.start] at hap; unfold Disj; omega

/-- `MHyp` holds at the root block for an export entered as `ValSretEntry` says, once the entry has
put the block's base in `BP` and moved the parameters' words down over the result pointer, with
the result written at the destination after the parameters' words, in any memory `h`. The proof
follows `rootHyp` with the tail mode that writes the result to memory. -/
theorem rootSretHyp {run : RunSetting} {ps : List Ty} {r : Ty} {body : Exp [] ps r} {start : Start}
    {lent : List Block} {env : Env ps} {G : Frame} {w : World} (E : ValSretEntry run body start lent env G w)
    (h : Heap) :
    MHyp run (Blocks.lending start lent) body .none (rootShape body start.root.base.toNat)
      (callFrame body).paramBytes env (shiftFrame ps.length (G.set BP start.root.base)) h w := by
  have hw0 : ∀ i, body.wordParam (0 + i) = true ∨ ps.length ≤ i := fun i => by simpa using E.words i
  have hwp : ∀ i, body.wordParam (0 + i) = true → (ps.getD i .unit).wordTy = true := fun i hi => by
    simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at hi
    exact hi.1.2
  have hcs : (Blocks.lending start lent).cur.size = (callFrame body).data := E.size
  have hbase : (Blocks.lending start lent).cur.base.toNat = start.root.base.toNat := rfl
  have hpb : (callFrame body).paramBytes = ptrFrame body.wordParam ps 0 + 8 := by simp [E.sret]
  have hdata : (callFrame body).data = (callFrame body).paramBytes + r.size + body.ownData := rfl
  have hlay0 := Lay.paramLocs body.wordParam start.root.base.toNat ps 0 0 0 (allW ps)
    (by rw [tempBytes_words ps 0 hw0]; unfold Disj; omega)
  simp only [Nat.zero_add] at hlay0
  have hlive := rootLive (bl := Blocks.lending start lent) ps 0 0 ((callFrame body).paramBytes + r.size)
    hw0 (by omega) (by rw [hcs]; omega)
  exact { conf := by simp
          tmOk := trivial
          restr := E.restr, lawful := E.lawful, frozen := E.frozen
          hole := HoleAv.none_of (paramS_hole _ _ _ _ _ _)
          lay := hlay0.mono (by simp only [rootShape]; omega)
          dn := by simp only [rootShape, Tl.dsz]; omega
          away := by
            simp only [rootShape, Tl.dsz, E.sret, Bool.false_eq_true, ite_false]
            exact Lay.away (bl := Blocks.lending start lent) hbase (by omega) (by rw [hcs]; omega)
              hlay0 (rootLive (bl := Blocks.lending start lent) ps 0 0 (ptrFrame body.wordParam ps 0) hw0
                (by omega) (by rw [hcs]; omega))
          base := hbase
          sep := E.sep
          bpOk := by
            rw [shiftFrame_set_BP]; simp only [rootShape, Frame.set_same, UInt64.ofNat_toNat]
          envRel := rootMEnv env 0 0 hw0 hwp
          safe := E.safe
          notHalted := E.notHalted
          room := by
            simp only [rootShape]; rw [hcs]; simp only [E.sret, Bool.false_eq_true, ite_false]; omega
          vs := VS.of_none (paramS_ext _ _ _ _ _ _)
          sl := ⟨SlotsOk.paramLocs _ _ _ _,
            rootFEnv env 0 0 hw0 hwp (by rw [shiftFrame_set_BP]; exact EnvWords.set_BP env E.frame),
            fun i hi => ⟨by have := paramLocs_slot _ _ _ _ i hi
                            simp only [Exp.wordParam, Nat.zero_add, Bool.and_eq_true] at this
                            exact this.2, List.not_mem_nil⟩⟩
          live := by simpa [rootShape, Blocks.lending, Blocks.start] using hlive }

/-- The callee code `sretBody` of an export entered as `ValSretEntry` says, run in the root block
from the frame with the block's base in `BP`, ends with the result pointer in `RA` and the result's
bytes at the pointer, and keeps every byte outside the root block and the result range. It saves
the pointer after the parameters' words, moves the words down over it, runs the body
(`lowerM_sound` from `rootSretHyp`), then loads the pointer back into `RA` and copies the result
through it. -/
theorem valSretBody_sim {run : RunSetting} {ps : List Ty} {r : Ty} {body : Exp [] ps r} {start : Start}
    {lent : List Block} {env : Env ps} {G : Frame} {w : World} (E : ValSretEntry run body start lent env G w)
    (K : List Kont) (c : Nat) :
    MSimAt run (Blocks.lending start lent)
      ⟨sretBody ps.length ((callFrame body).paramBytes - 8) (callFrame body).paramBytes r.size
          (lowerM body .none (calleeCode body)), K, G.set BP start.root.base, start.heap, w, c, Blocks.any⟩ K
      (fun v f' m => Data.reprBytes v (rd m (G FR).toNat r.size) ∧ f' RA = G FR)
      (fun a => ¬ InR start.root.base.toNat start.root.size a ∧ ¬ InR (G FR).toNat r.size a)
      (body.exec run.oracle .nil run.costModel .nil Tl.none.hb env w) := by
  -- the block's bounds, the result range's, and the saved pointer's place
  have hw := E.notHalted
  have hsep := E.sep
  have hpB : (callFrame body).paramBytes = ptrFrame body.wordParam ps 0 + 8 := by simp [E.sret]
  have hdata : (callFrame body).data = (callFrame body).paramBytes + r.size + body.ownData := rfl
  have hsz : (Blocks.lending start lent).cur.size = (callFrame body).data := E.size
  have hbase : (Blocks.lending start lent).cur.base.toNat = start.root.base.toNat := rfl
  have hcb : start.root.base.toNat + start.root.size < 2 ^ 64 :=
    hsep.2 _ (Blocks.lending start lent).cur_mem_reach
  obtain ⟨hPcov, hPapart⟩ := E.resIn
  have hP64 : (G FR).toNat + r.size ≤ 2 ^ 64 := hPcov.le hsep
  have hcovB : ∀ x y, start.root.base.toNat ≤ x → y ≤ start.root.base.toNat + (callFrame body).data →
      (Blocks.lending start lent).Covers x y := fun x y h1 h2 =>
    Blocks.Covers.cur (by rw [hbase]; omega) (by rw [hsz, hbase]; omega)
  have hsz' : start.root.size = (callFrame body).data := E.size
  have Hc := rootSretHyp E
  have ihb := lowerM_sound run body E.memOk E.hookOk
  have hFB : (G.set BP start.root.base) BP = UInt64.ofNat start.root.base.toNat := by
    rw [Frame.set_same, UInt64.ofNat_toNat]
  have hFP : (G.set BP start.root.base) FR = UInt64.ofNat (G FR).toNat := by
    rw [Frame.set_ne _ _ (by decide), UInt64.ofNat_toNat]
  have hPG : UInt64.ofNat (G FR).toNat = G FR := UInt64.ofNat_toNat
  generalize (G FR).toNat = P at hPcov hPapart hP64 hFP hPG ⊢
  generalize G.set BP start.root.base = F at hFB hFP Hc ⊢
  generalize start.heap = h at Hc ⊢
  rw [hsz'] at hPapart hcb
  generalize start.root.base.toNat = Bn at hcb hPapart hcovB hFB Hc ⊢
  -- the saved pointer
  let h₂ := wr h (Bn + ((callFrame body).paramBytes - 8)) (natBytes 8 (UInt64.ofNat P).toNat)
  have hst : Runs run (Blocks.lending start lent)
      (.store .w64 (.slot BP) (UInt64.ofNat ((callFrame body).paramBytes - 8)) (.slot FR)) F h F h₂ :=
    Runs.congr (Runs.store _ _ _ _ _ _ (acc_off (b := 8) (bp := Bn)
      (o := (callFrame body).paramBytes - 8) (hcovB _ _ (by omega) (by omega))
      (by show _ < 2 ^ 64; omega) hFB))
      rfl (by simp only [eval_slot, hFB, hFP, ofNat_add_ofNat]; rw [store64_eq])
  have hshB : ∀ (n : Nat) (G : Frame), shiftFrame n G BP = G BP := fun n G => by
    simp only [shiftFrame]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [BP, FR]))]
  -- a byte outside the root block, or of the saved pointer, is protected in the body's frame
  have hprot : ∀ a, (a < Bn ∨ Bn + (callFrame body).data ≤ a ∨
      InR (Bn + ((callFrame body).paramBytes - 8)) 8 a) →
      Prot Bn (rootShape body Bn).frameBytes (Blocks.lending start lent).cur.size (callFrame body).paramBytes
        (Tl.dsz r .none) ps (rootShape body Bn).slotInfo (rootShape body Bn).writable a := fun a ha => by
    simp only [Prot, rootShape, hsz, Tl.dsz]
    simp only [InR] at ha
    simp only [E.sret, Bool.false_eq_true, ite_false] at ha hpB hdata ⊢
    refine ⟨by omega, fun e => by simp only [InR] at e; omega, fun e => ?_⟩
    rcases InW.paramS_ge body.wordParam e with e | e
    · rw [tempBytes_words ps 0 fun i => by simpa using E.words i] at e; omega
    · omega
  let epi : Stmt := .seq (.load .w64 RA (.slot BP) (UInt64.ofNat ((callFrame body).paramBytes - 8)))
    (copyB (.slot BP) (callFrame body).paramBytes (.slot RA) 0 r.size)
  refine MSimAt.runs hw hst rfl (fun a ha hl => wr_out (by rw [natBytes_length]; show _ ≤ 2 ^ 64; omega)
    (hl.lt64 hsep) (by rw [natBytes_length]; have := ha.1; simp only [InR] at this; omega)) ?_
  refine MSimAt.reach hw (shiftDown_reaches FR _ F h₂) (hshB _ _) (fun _ _ _ => rfl)
    (fun _ _ h => h.elim) ?_
  -- the body, then the epilogue
  refine MSimAt.seq_intro hw ((MSimAt.bindK (ihb.app (Hc h₂) (.seq epi :: K) c) (fun _ => rfl)
    (fun a ha => ⟨hprot a (by have := ha.1; simp only [InR] at this; omega), ha⟩) ?_
    (pf₂ := fun _ => False)
    (r₂ := (⟨(body.exec run.oracle .nil run.costModel .nil Tl.none.hb env w).val,
      (body.exec run.oracle .nil run.costModel .nil Tl.none.hb env w).world, 0⟩ : Out r.carrier))).of_eq
    rfl rfl (by simp))
  intro fb mb hfb hv hm hh
  -- the epilogue: load the saved pointer, copy the result through it
  have hfbB : fb BP = UInt64.ofNat Bn := by rw [hfb]; exact (hshB ps.length F).trans hFB
  have hptr : mb.load .w64 (fb BP + UInt64.ofNat ((callFrame body).paramBytes - 8)) = UInt64.ofNat P := by
    rw [hfbB, ofNat_add_ofNat, load64_eq, rd_congr (h := h₂) fun i hi =>
      hm _ (hprot _ (Or.inr (Or.inr (by simp only [InR]; omega)))) (hcovB _ _ (by omega) (by omega))]
    have := rd_wr h (Bn + ((callFrame body).paramBytes - 8)) (natBytes 8 (UInt64.ofNat P).toNat)
      (by rw [natBytes_length]; show _ ≤ 2 ^ 64; omega)
    rw [natBytes_length] at this
    rw [this, decodeLE_natBytes8]
  obtain ⟨fe, hfe, hre⟩ := copyB_runs (run := run) (bl := Blocks.lending start lent) (.slot BP) (.slot RA)
    (by decide) (by decide) r.size (callFrame body).paramBytes 0 Bn P
    (fb.set RA (mb.load .w64 (fb BP + UInt64.ofNat ((callFrame body).paramBytes - 8)))) mb
    (by simp only [eval_slot]; rw [Frame.set_ne _ _ (by decide)]; exact hfbB)
    (by simp only [eval_slot, Frame.set_same]; exact hptr)
    (by show _ ≤ 2 ^ 64; omega) (by show _ ≤ 2 ^ 64; omega) (by unfold Disj at hPapart; omega)
    (hcovB _ _ (by omega) (by omega)) (by simpa using hPcov)
  refine MSimAt.done hh (Runs.seq (Runs.load _ _ _ _ _ _ (acc_off (b := 8) (bp := Bn)
    (o := (callFrame body).paramBytes - 8) (hcovB _ _ (by omega) (by omega))
    (by show _ < 2 ^ 64; omega) hfbB)) hre) rfl rfl ?_ ⟨?_, ?_⟩ ?_
  · rw [hfe BP (by decide), Frame.set_ne _ _ (by decide)]
  · have := rd_wr mb (P + 0) (rd mb (Bn + (callFrame body).paramBytes) r.size)
      (by simp only [rd_length]; show _ ≤ 2 ^ 64; omega)
    rw [rd_length, Nat.add_zero] at this; rw [Nat.add_zero, this]
    simpa [TQ, rootShape] using hv
  · rw [hfe RA (by decide), Frame.set_same, hptr, hPG]
  · intro a ha hl
    have h2 := ha.2; unfold InR at h2
    exact wr_out (by rw [rd_length]; show _ ≤ 2 ^ 64; omega) (hl.lt64 hsep) (by rw [rd_length]; omega)

/-- `PadExitVal.Statement` holds. After the entry's `.block BP`, the callee code runs by
`valSretBody_sim` with the stores as its continuation, and the stores, which zero exactly the
flagged bytes of the result range (`padStores_run`), leave the result's encoding there
(`zeroRes_enc`) and every other byte as the callee code left it. -/
theorem padExitVal : PadExitVal.Statement := by
  intro run ps r body start lent env G w k c E
  dsimp only
  have hw := E.notHalted
  unfold valExportCode
  rw [show calleeTm body = .none by simp [calleeTm, E.sret]]
  obtain ⟨hPcov, -⟩ := E.resIn
  have hP64 : (G FR).toNat + r.size ≤ 2 ^ 64 := hPcov.le E.sep
  have hsz : r.size = (Data.shape r.carrier).size := rfl
  -- the entry: `.seq`, `.block BP`, the `.skip` that resumes, then the `.seq` of the code and the stores
  refine ReachLG.step' hw ?_; simp only [exec1]
  refine ReachLG.step' hw ?_; simp only [exec1]
  refine ReachLG.step' hw ?_; simp only [exec1]
  refine ReachLG.step' hw ?_; simp only [exec1]
  refine (valSretBody_sim E (.seq (seqAll (padStores (Shape.padBits r.data.shape) (.slot RA))) :: k) c
    _ rfl rfl rfl).bind fun s' ⟨hwd, hcl, hrest⟩ => ?_
  rcases hrest with hh | ⟨hsk, hk, -, -, ⟨hrep, hRA⟩, hkeep, -, hcur, hsav, hln⟩
  · exact ReachLG.refl ⟨hwd, hcl, Or.inl hh⟩
  obtain ⟨cur, kont, fr, mem, wo, cl, bls⟩ := s'
  simp only at hsk hk hwd hcl hln hcur hsav hrep hRA hkeep
  subst hsk hk
  -- the stores through `RA`, which zero exactly the result's flagged bytes
  obtain ⟨f', m', R⟩ := padStores_run (run := run) (bl := bls) (base := .slot RA)
    (bits := Shape.padBits r.data.shape) (by decide) (f := fr) (h := mem)
    (by simp only [eval_slot]; rw [hRA, UInt64.ofNat_toNat])
    (by rw [Shape.padBits_length, ← hsz]; exact hPcov.congr hcur hsav hln)
    (by rwa [Shape.padBits_length, ← hsz])
  obtain ⟨hrep', henc⟩ := zeroRes_enc R.zero (fun _ _ => Iff.rfl) hP64 hrep E.padOk
  cases hw' : wo.halted
  · refine ReachLG.step' hw' ?_
    simp only [exec1]
    refine (R.seqAll.run bls rfl rfl rfl k wo cl hw').mono fun s'' e => ?_
    subst e
    refine ⟨hwd, hcl, Or.inr ⟨rfl, rfl, (R.frame RA (by decide)).trans hRA, hrep', henc,
      fun a ha hroot hres => ?_, hln⟩⟩
    -- a byte outside the root block and the result range: not zeroed, and kept by the callee code
    obtain ⟨-, hz⟩ := R.zero a (ha.lt64 E.sep)
    show m' _ = _
    rw [hz fun hf => hres (by have := flagsAt_lt hf; rw [Shape.padBits_length, ← hsz] at this; exact this)]
    exact hkeep a ⟨hroot, hres⟩ ha
  · exact ReachLG.refl ⟨hwd, hcl, Or.inl (by rw [← hwd]; exact hw')⟩

end Millipede.Flat
