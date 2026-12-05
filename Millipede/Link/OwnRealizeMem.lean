module

public import Millipede.Link.OwnRealize

@[expose] public section

/-!
# The callee's side of a call by signature whose result comes back in memory

A function compiled by its convention whose result comes back through memory receives the result
address in the first argument word. Its code saves that address after the parameters' bytes, moves
the parameters' words down to the slots the entry expects, runs the entry and the body, which
computes the result at the destination after the parameters' bytes, and then loads the address back
and copies the result's bytes through it (`sretBody`).

Theorem map:
- `ArgsHold.congr`: argument words hold their environment in every memory that agrees on the copies.
- `sretBody_simG`: the code `sretBody` around a body that leaves a value's bytes at the destination
  copies them to the result address, keeping every byte the caller keeps.
- `fnSigNone_sim`: the entry code and the lowered body in tail mode `none` simulate the body,
  keeping the caller's bytes outside the copies and the saved result address. It is `fnSigWord_sim`'s
  proof with the destination after the parameters' bytes.
- `fnSigMem_sim`: the callee's code after `.block BP` for a convention that returns the result in
  memory, from `sretBody_simG` and `fnSigNone_sim`.
- `sigRetAt_retPtr`: bytes at the result address that represent the value give the `SigRetAt` of a
  result in memory.
-/

namespace Millipede.Flat

/-- Argument words that hold an environment in memory `h` hold it in every memory `h'` that agrees
with `h` on the copies passed by address. -/
theorem ArgsHold.congr {wp : Nat → Bool} {h h' : Heap} : ∀ {ps : List Ty} {penv : Env ps}
    {ws : List UInt64} {j : Nat}, ArgsHold wp h penv ws j →
    (∀ x ∈ copyRanges wp ps ws j, ∀ i, i < x.2 → h' (UInt64.ofNat (x.1 + i)) = h (UInt64.ofNat (x.1 + i))) →
    ArgsHold wp h' penv ws j
  | [], .nil, [], _, _, _ => trivial
  | _ :: _, .cons _ _, [], _, hA, _ => hA.elim
  | [], .nil, _ :: _, _, hA, _ => hA.elim
  | t :: ts, .cons v env, w :: ws, j, ⟨hv, hA⟩, hc => by
    refine ⟨?_, ArgsHold.congr hA fun x hx => hc x (by simp [copyRanges, hx])⟩
    by_cases hw : wp j
    · simpa [hw] using hv
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      rw [rd_congr (h := h) fun i hi => hc (w.toNat, t.size) (by simp [copyRanges, hw]) i hi]
      exact hv

/-- The code `sretBody` run in the block `bc` from a frame `F` with the result address `P` in slot
`FR` ends with `P` in `RA` and, at `P`, the bytes of the value that the code `B` leaves at offset
`res` of the block, and it keeps every byte `keep` marks. The code saves `P` at offset `save`,
moves the `q` words above `FR` down by one, runs `B` (`hbody`, which must keep the saved address
too), then loads `P` back into `RA` and copies the value's bytes through it. The result range lies
in a reachable block apart from the running block, and `keep` marks no byte of it or of the saved
address. -/
theorem sretBody_simG {run : RunSetting} {t : Ty} {B : Stmt} {q save res P : Nat}
    {Q₁ : t.carrier → Frame → Heap → Prop} {keep pf : Nat → Prop} {bc : Blocks} {F : Frame}
    {h : Heap} {w : World} {K : List Kont} {cl : Nat} {R : Out t.carrier}
    (hnh : w.halted = false) (hsep : bc.Sep)
    (hFB : F BP = bc.cur.base) (hFP : F FR = UInt64.ofNat P)
    (hsave : save + 8 ≤ bc.cur.size) (hres : res + t.size ≤ bc.cur.size)
    (hPcov : bc.Covers P (P + t.size))
    (hPapart : P + t.size ≤ bc.cur.base.toNat ∨ bc.cur.base.toNat + bc.cur.size ≤ P)
    (hkeep : ∀ a, keep a → InLive bc a → ¬ InR P t.size a ∧ ¬ InR (bc.cur.base.toNat + save) 8 a)
    (hQ : ∀ v f m, Q₁ v f m → Data.reprBytes v (rd m (bc.cur.base.toNat + res) t.size))
    (hbody : MSimAt run bc
      ⟨B, .seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat save))
          (copyB (.slot BP) res (.slot RA) 0 t.size)) :: K,
        shiftFrame q F, wr h (bc.cur.base.toNat + save) (natBytes 8 (UInt64.ofNat P).toNat),
        w, cl, Blocks.any⟩
      (.seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat save))
          (copyB (.slot BP) res (.slot RA) 0 t.size)) :: K)
      Q₁ (fun a => keep a ∨ InR (bc.cur.base.toNat + save) 8 a) R pf) :
    MSimAt run bc ⟨sretBody q save res t.size B, K, F, h, w, cl, Blocks.any⟩ K
      (fun v f' m => Data.reprBytes v (rd m P t.size) ∧ f' RA = UInt64.ofNat P)
      keep R (fun _ => False) := by
  -- the block's bounds and the result range's
  have hcb : bc.cur.base.toNat + bc.cur.size < 2 ^ 64 := hsep.2 _ bc.cur_mem_reach
  have hP64 : P + t.size < 2 ^ 64 := by
    obtain ⟨blk, hb, -, h2⟩ := hPcov; have := hsep.2 _ hb; omega
  have hcovB : ∀ x y, bc.cur.base.toNat ≤ x → y ≤ bc.cur.base.toNat + bc.cur.size →
      bc.Covers x y := fun x y h1 h2 => Blocks.Covers.cur h1 h2
  have hFB' : F BP = UInt64.ofNat bc.cur.base.toNat := by rw [hFB, UInt64.ofNat_toNat]
  generalize bc.cur.size = Sz at hcb hPapart hcovB hsave hres
  generalize bc.cur.base.toNat = Bn at hcb hPapart hkeep hbody hcovB hFB' hQ ⊢
  -- the saved address
  let h₂ := wr h (Bn + save) (natBytes 8 (UInt64.ofNat P).toNat)
  have hst : Runs run bc (.store .w64 (.slot BP) (UInt64.ofNat save) (.slot FR)) F h F h₂ :=
    Runs.congr (Runs.store _ _ _ _ _ _ (acc_off (b := 8) (bp := Bn) (o := save)
      (hcovB _ _ (by omega) (by omega)) (by show _ < 2 ^ 64; omega) hFB'))
      rfl (by simp only [eval_slot, hFB', hFP, ofNat_add_ofNat]; rw [store64_eq])
  have hshB : ∀ (n : Nat) (G : Frame), shiftFrame n G BP = G BP := fun n G => by
    simp only [shiftFrame]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [BP, FR]))]
  refine MSimAt.runs hnh hst rfl (fun a ha hl => wr_out (by rw [natBytes_length]; show _ ≤ 2 ^ 64; omega)
    (hl.lt64 hsep) (by rw [natBytes_length]; have := (hkeep a ha hl).2; unfold InR at this; omega)) ?_
  refine MSimAt.reach hnh (shiftDown_reaches FR _ F h₂) (hshB _ _) (fun _ _ _ => rfl)
    (fun _ _ h => h.elim) ?_
  -- the body, then the epilogue
  refine MSimAt.seq_intro hnh ((MSimAt.bindKF hbody (fun _ => rfl) (fun a ha => ⟨Or.inl ha, ha⟩)
    (fun _ h => h.elim) ?_ (pf₂ := fun _ => False)
    (r₂ := (⟨R.val, R.world, 0⟩ : Out t.carrier))).of_eq rfl rfl (by simp))
  intro fb mb hfb hpf hv hm hh
  -- the epilogue: load the saved address, copy the value through it
  have hfbB : fb BP = UInt64.ofNat Bn := hfb.trans ((hshB q F).trans hFB')
  have hptr : mb.load .w64 (fb BP + UInt64.ofNat save) = UInt64.ofNat P := by
    rw [hfbB, ofNat_add_ofNat, load64_eq, rd_congr (h := h₂) fun i hi =>
      hm _ (Or.inr (by unfold InR; omega)) (hcovB _ _ (by omega) (by omega))]
    have := rd_wr h (Bn + save) (natBytes 8 (UInt64.ofNat P).toNat)
      (by rw [natBytes_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    rw [natBytes_length] at this
    rw [this, decodeLE_natBytes8]
  obtain ⟨fe, hfe, hre⟩ := copyB_runs (run := run) (bl := bc)
    (.slot BP) (.slot RA) (by decide) (by decide) t.size res 0 Bn P
    (fb.set RA (mb.load .w64 (fb BP + UInt64.ofNat save))) mb
    (by simp only [eval_slot]; rw [Frame.set_ne _ _ (by decide)]; exact hfbB)
    (by simp only [eval_slot, Frame.set_same]; exact hptr)
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega)) (by omega)
    (hcovB _ _ (by omega) (by omega)) (by simpa using hPcov)
  refine MSimAt.done hh (Runs.seq (Runs.load _ _ _ _ _ _ (acc_off (b := 8) (bp := Bn)
    (o := save) (hcovB _ _ (by omega) (by omega))
    (by first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega)) hfbB)) hre) rfl rfl ?_ ⟨?_, ?_⟩ ?_
  · rw [hfe BP (by decide), Frame.set_ne _ _ (by decide)]
  · have := rd_wr mb (P + 0) (rd mb (Bn + res) t.size)
      (by simp only [rd_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
    rw [rd_length] at this
    simp only [Nat.add_zero] at this ⊢; rw [this]
    exact hQ _ _ _ hv
  · rw [hfe RA (by decide), Frame.set_same, hptr]
  · intro a ha hl
    have := (hkeep a ha hl).1
    unfold InR at this
    exact wr_out (by rw [rd_length]; first | (show _ ≤ 2 ^ 64; omega) | (show _ < 2 ^ 64; omega))
      (hl.lt64 hsep) (by rw [rd_length]; omega)

/-- The entry code and the lowered body of a function compiled by its convention, whose result
comes back in memory, simulate the body when the body computes its result at the destination after
the parameters' bytes. From a pushed block and frame at which the argument words hold the
parameters (`SigEntryAt`), they reach the body's Core result with its bytes at the destination, and
they keep every byte of the caller's blocks outside the copies passed by address and the 8 bytes
before the destination, where the result address is saved.

The proof is `fnSigWord_sim`'s in tail mode `none`. The entry writes only the parameters' bytes
(`entryMem_out`), which lie below the saved address, and the body protects the saved address,
which lies below its watermark, outside its destination and outside every parameter's storage
(`inW_sigParams`). -/
theorem fnSigNone_sim {run : RunSetting} {bl : Blocks} {c : SigConv} {ps : List Ty} {r : Ty}
    {body : Exp fnSigs ps r} {penv : Env ps} {ws : List UInt64} {G : Frame} {h : Heap} {w : World}
    {cs : Callees fnSigs} (O : SigBodyOk c body .none) (hrp : c.retPtr = true)
    (E : SigEntryAt run bl c body penv ws G h w cs) (hmem : body.memOk = true)
    (hk : body.HookOkR run cs) (K : List Kont) (cl : Nat) :
    MSimAt run (bl.push (fnFrameSig c body).data)
      ⟨.seq (paramEntry c.wordParam body.wordParam ps 0 0)
          (lowerM body .none
            ⟨(fnFrameSig c body).paramLocs, (fnFrameSig c body).paramBytes + r.size,
              (fnFrameSig c body).paramBytes⟩ cs.targets),
        K, G, h, w, cl, Blocks.any⟩ K
      (fun v _ m => Data.reprBytes v
        (rd m ((bl.calleeBase (fnFrameSig c body).data).toNat + (fnFrameSig c body).paramBytes) r.size))
      (fun a => CallerOut bl (copyRanges c.wordParam ps ws 0) a ∨
        InR ((bl.calleeBase (fnFrameSig c body).data).toNat + ((fnFrameSig c body).paramBytes - 8)) 8 a)
      (body.exec run.oracle cs.sems run.costModel cs.costs .copy penv w) := by
  -- the callee's block and the parameters' bytes in it
  have hb : (bl.push (fnFrameSig c body).data).cur.base.toNat = (bl.calleeBase (fnFrameSig c body).data).toNat := by
    simp [Blocks.push]
  have hsz : (bl.push (fnFrameSig c body).data).cur.size = (fnFrameSig c body).data := by simp [Blocks.push]
  have hpb : (fnFrameSig c body).paramBytes = ptrFrame c.wordParam ps 0 + 8 := by
    simp [fnFrameSig, hrp]
  have hdd : (fnFrameSig c body).data = (fnFrameSig c body).paramBytes + r.size + body.ownData := rfl
  have hpf : ptrFrame c.wordParam ps 0 ≤ (fnFrameSig c body).data := by rw [hdd, hpb]; omega
  obtain ⟨hcov, hle⟩ := Blocks.cov_cur hb E.sep (Nat.le_refl _)
  rw [hsz] at hcov hle
  have hlt := E.sep.2 _ List.mem_cons_self
  rw [hb, hsz] at hlt
  have hGB : (G BP).toNat = (bl.calleeBase (fnFrameSig c body).data).toNat := by rw [E.bp]; exact hb
  have hGB' : G BP = UInt64.ofNat (bl.calleeBase (fnFrameSig c body).data).toNat := by
    rw [E.bp, ← hb, UInt64.ofNat_toNat]
  have hwt : ∀ i, c.wordParam (0 + i) = true → (ps.getD i .unit).wordTy = true :=
    fun i hi => O.fits.words i (by simpa using hi)
  -- the entry's memory is the entry code's
  obtain ⟨G₁, hr₁, hout₁, -⟩ := paramEntry_reaches (run := run) (bl := bl.push (fnFrameSig c body).data)
    c.wordParam body.wordParam ps 0 0 G h hwt
    (by rw [hGB]; exact hcov.mono (by omega) (by omega)) (by rw [hGB]; omega)
  obtain ⟨G', h', hr, H⟩ := fnSigEntry_mhyp O E
  obtain ⟨rfl, rfl⟩ := Reaches.unique (paramEntry_callFree _ _ ps 0 0) E.sep E.notHalted hr₁ hr
  have hsound := lowerM_soundR run body hmem hk .none _ _ penv K G₁
    (entryMem c.wordParam body.wordParam (G BP) G ps 0 0 h) w cl _ H
  refine MSimAt.reach E.notHalted hr₁ (hout₁ BP (Or.inl (by decide))) (fun a ha hl => ?_)
    (fun _ _ h => h.elim) (hsound.weaken (fun a ha => ?_) (fun _ h => h.elim))
  · -- the entry writes only the parameters' bytes in the callee's block
    rcases ha with ha | ha
    · have ho := outside_callee E.sep ha.1
      exact entryMem_out c.wordParam body.wordParam G _ hGB' h ps penv ws 0 0 h E.args E.arrived hwt (by omega) a
        (hl.lt64 E.sep) (by omega)
    · unfold InR at ha
      exact entryMem_out c.wordParam body.wordParam G _ hGB' h ps penv ws 0 0 h E.args E.arrived hwt (by omega) a
        (hl.lt64 E.sep) (by omega)
  · -- a caller's byte outside the copies, or the saved address, is protected in the callee's frame
    rcases ha with ⟨hl, hout⟩ | ha
    · have ho := outside_callee E.sep hl
      simp only [Prot, FrameShape.sigCallee, Blocks.push, Tl.dsz, InR]
      refine ⟨by omega, by omega, fun hw' => ?_⟩
      rcases inW_sigParams _ ps ws 0 0 a _ hw' with h1 | ⟨y, hy, hy'⟩
      · omega
      · exact hout y hy hy'
    · unfold InR at ha
      simp only [Prot, FrameShape.sigCallee, Blocks.push, Tl.dsz, InR]
      refine ⟨by omega, by omega, fun hw' => ?_⟩
      rcases inW_sigParams _ ps ws 0 0 a _ hw' with h1 | ⟨y, hy, hy'⟩
      · omega
      · have := Blocks.Covers.out_callee E.sep (E.live y hy)
        unfold InR at hy'; omega

/-- The code of a function compiled by its convention whose result comes back in memory, from the
`.block BP` that starts it to its end, simulates the body and hands the result back through the
result address. From the callee's pushed block and a frame `F` with the result address `P` in slot
`FR`, whose words above `FR` moved down by one hold the parameters (`SigEntryAt`), it reaches the
body's Core result with the value's bytes at `P` and `P` in `RA`, and it keeps every byte of the
caller's blocks outside the copies passed by address and the result's bytes, when the result's
bytes lie in the caller's blocks.

The code is `sretBody` around the entry and the body (`sretBody_simG`). The saved address lies in
the callee's block, so the copies, which lie in the caller's blocks, still hold the parameters
after it is saved (`ArgsHold.congr`), and the entry and the body run by `fnSigNone_sim`. -/
theorem fnSigMem_sim {run : RunSetting} {bl : Blocks} {c : SigConv} {ps : List Ty} {r : Ty}
    {body : Exp fnSigs ps r} {penv : Env ps} {ws : List UInt64} {F : Frame} {h : Heap} {w : World}
    {cs : Callees fnSigs} {P : Nat} (O : SigBodyOk c body .none) (hrp : c.retPtr = true)
    (E : SigEntryAt run bl c body penv ws (shiftFrame ps.length F) h w cs)
    (hFP : F FR = UInt64.ofNat P) (hPcov : bl.Covers P (P + r.size))
    (hmem : body.memOk = true) (hk : body.HookOkR run cs) (K : List Kont) (cl : Nat) :
    MSimAt run (bl.push (fnFrameSig c body).data)
      ⟨sretBody ps.length ((fnFrameSig c body).paramBytes - 8) (fnFrameSig c body).paramBytes r.size
          (.seq (paramEntry c.wordParam body.wordParam ps 0 0)
            (lowerM body .none
              ⟨(fnFrameSig c body).paramLocs, (fnFrameSig c body).paramBytes + r.size,
                (fnFrameSig c body).paramBytes⟩ cs.targets)),
        K, F, h, w, cl, Blocks.any⟩ K
      (fun v f' m => Data.reprBytes v (rd m P r.size) ∧ f' RA = UInt64.ofNat P)
      (fun a => CallerOut bl (copyRanges c.wordParam ps ws 0) a ∧ ¬ InR P r.size a)
      (body.exec run.oracle cs.sems run.costModel cs.costs .copy penv w) := by
  -- the callee's block, the saved address and the result's bytes
  have hb : (bl.push (fnFrameSig c body).data).cur.base.toNat = (bl.calleeBase (fnFrameSig c body).data).toNat := by
    simp [Blocks.push]
  have hsz : (bl.push (fnFrameSig c body).data).cur.size = (fnFrameSig c body).data := by simp [Blocks.push]
  have hpb : (fnFrameSig c body).paramBytes = ptrFrame c.wordParam ps 0 + 8 := by
    simp [fnFrameSig, hrp]
  have hdd : (fnFrameSig c body).data = (fnFrameSig c body).paramBytes + r.size + body.ownData := rfl
  have hlt := E.sep.2 _ List.mem_cons_self
  rw [hb, hsz] at hlt
  have hshB : shiftFrame ps.length F BP = F BP := by
    simp only [shiftFrame]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [BP, FR]))]
  have hPo := Blocks.Covers.out_callee E.sep hPcov
  -- the copies still hold the parameters once the address is saved
  have E₂ : SigEntryAt run bl c body penv ws (shiftFrame ps.length F)
      (wr h ((bl.push (fnFrameSig c body).data).cur.base.toNat + ((fnFrameSig c body).paramBytes - 8))
        (natBytes 8 (UInt64.ofNat P).toNat)) w cs :=
    { E with
      args := ArgsHold.congr E.args fun x hx i hi => by
        have ho := Blocks.Covers.out_callee E.sep (E.live x hx)
        have hx64 := E.apart.2 x hx
        exact wr_out (by rw [natBytes_length]; show _ ≤ 2 ^ 64; omega) (by show _ < 2 ^ 64; omega)
          (by rw [natBytes_length, hb]; omega) }
  refine sretBody_simG (pf := fun _ => False) E.notHalted E.sep (hshB ▸ E.bp) hFP (by rw [hsz, hdd, hpb]; omega)
    (by rw [hsz, hdd]; omega) (hPcov.push _) (by rw [hb, hsz]; exact hPo)
    (fun a ha hl => ⟨ha.2, by have := outside_callee E.sep ha.1.1; unfold InR; rw [hb]; omega⟩)
    (fun v f m hq => by rw [hb]; exact hq) ?_
  have hs := fnSigNone_sim O hrp E₂ hmem hk
    (.seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat ((fnFrameSig c body).paramBytes - 8)))
      (copyB (.slot BP) (fnFrameSig c body).paramBytes (.slot RA) 0 r.size)) :: K) cl
  rw [← hb] at hs
  exact hs.weaken fun a ha => ha.elim (fun h1 => Or.inl h1.1) Or.inr

/-- Bytes at the result address that represent the value give, with the result address as the one
returned word, the `SigRetAt` of a call by signature whose convention returns the result in memory. -/
theorem sigRetAt_retPtr {c : SigConv} {r : Ty} {v : r.carrier} {rp : UInt64} {rets : List UInt64}
    {m : Heap} {w : World} (hc : c.retPtr = true) (hl : rets = [rp])
    (hv : Data.reprBytes v (rd m rp.toNat r.size)) :
    SigRetAt c r v rp ⟨rets, m, w⟩ := by
  simp only [SigRetAt, hc, ↓reduceIte]
  exact ⟨hl, hv⟩

end Millipede.Flat
