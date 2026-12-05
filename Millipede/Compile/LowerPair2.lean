module

public import Millipede.Compile.LowerGuard

@[expose] public section

/-!
# Facts about pairs and the two elements `p[i], p[j]`

A pair's components are represented at the offsets of its two fields (`pair_repr`). Bytes that
represent two components, written over the two elements `p[i], p[j]` and nowhere else, represent
the environment in which the place holds the pair (`place_set_pair2`); the two writes do not
overlap because of the obligation `i ≠ j`. The two-place borrow uses both facts.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

section
variable {run : RunSetting} {bl : Blocks}

theorem fieldOffset_zero (fs : List Shape) : Shape.fieldOffset fs 0 = 0 := by
  cases fs with
  | nil => rfl
  | cons s ss => simp [Shape.fieldOffset, Shape.prodOffsets, alignUp_zero]

/-- The components of a represented pair. -/
theorem pair_repr {u t : Ty} (x : (Ty.pair u t).carrier) (bs : List UInt8)
    (h : Data.reprBytes x bs) :
    Data.reprBytes x.1 (slice bs 0 u.size) ∧ Data.reprBytes x.2 (slice bs (sndOff u t) t.size) := by
  obtain ⟨_, hr⟩ := h
  have h0 := Fields.reprAt_field [⟨Prod.fst⟩, ⟨Prod.snd⟩] x bs hr 0 (by simp)
  have h1 := Fields.reprAt_field [⟨Prod.fst⟩, ⟨Prod.snd⟩] x bs hr 1 (by simp)
  refine ⟨?_, h1⟩
  rw [fieldOffset_zero] at h0; exact h0

theorem fst_le (u t : Ty) : u.size ≤ (Ty.pair u t).size := by
  have := Shape.fieldOffset_add_size_le [Data.shape u.carrier, Data.shape t.carrier] 0 (by simp)
  rw [fieldOffset_zero, Nat.zero_add] at this; exact this

theorem vset_getElem {α : Type} {N : Nat} (w : Vector α N) (a k : Nat) (x : α) (ha : a < N)
    (hk : k < N) : (vset w a x)[k] = if a = k then x else w[k] := by
  simp only [vset, ha, dite_true]; exact Vector.getElem_set ha hk

theorem elem_bound {k N sz : Nat} (hk : k < N) : k * sz + sz ≤ N * sz := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk

/-- Writing `p[i], p[j]`: bytes that represent the two components, written over the two elements
and nowhere else, represent the environment in which the place holds the pair. -/
theorem place_set_pair2 {varTypes : List Ty} {t : Ty} {N : Nat} [Inhabited t.carrier]
    (p : Place varTypes (.arr t N)) (i j : Atom varTypes .usize) {locs : List Loc} {S : List SI} {W : List Bool}
    {n bp : Nat} {env : Env varTypes}
    {h : Heap} (hc : p.contig = true) (hL : p.Lawful) (hok : (Place.pair2 p i j).ok env)
    (henv : MEnvRel h bp env locs S) (hl : Lay bp n varTypes locs S W) (hW : W.getD p.root false = true)
    (hns : (locs.getD p.root default).isSlot = false)
    (hb : bl.cur.base.toNat = bp) (hn : n ≤ bl.cur.size) (hab : LiveS bl (bp + n) varTypes S)
    (h' : Heap) (v : (Ty.pair t t).carrier)
    (hout : ∀ a, InLive bl a → a < bp + n ∨ bp + bl.cur.size ≤ a →
      ¬ (placeA p S env + (i.denote env).toNat * t.size ≤ a ∧
        a < placeA p S env + (i.denote env).toNat * t.size + t.size) →
      ¬ (placeA p S env + (j.denote env).toNat * t.size ≤ a ∧
        a < placeA p S env + (j.denote env).toNat * t.size + t.size) →
      h' (UInt64.ofNat a) = h (UInt64.ofNat a))
    (hvi : Data.reprBytes v.1 (rd h' (placeA p S env + (i.denote env).toNat * t.size) t.size))
    (hvj : Data.reprBytes v.2 (rd h' (placeA p S env + (j.denote env).toNat * t.size) t.size)) :
    MEnvRel h' bp ((Place.pair2 p i j).set env v) locs S := by
  simp only [Place.ok] at hok
  obtain ⟨hok, hi, hj, hij⟩ := hok
  have hg := place_get p hc hL hok henv hl (fun H hH => by
    rw [(hl.root p).2.2.1 hW] at hH; cases hH) (extOk_parent_arr p henv hl) hns
  show MEnvRel h' bp (p.set env (vset (vset (p.get env) (i.denote env).toNat v.1)
    (j.denote env).toNat v.2)) locs S
  generalize (i.denote env).toNat = a at *
  generalize (j.denote env).toNat = b at *
  have hsz : (Ty.arr t N).size = N * t.size := rfl
  have hia := elem_bound (sz := t.size) hi
  have hbb := elem_bound (sz := t.size) hj
  refine place_set p hc hL hok henv hl hW hb hn hab (extOk_parent_arr p henv hl) hns h' _
    (fun x hlx hx hn => hout x hlx hx (by unfold InR at hn; omega) (by unfold InR at hn; omega))
    ⟨rd_length _ _ _, fun k hk => ?_⟩
  show Data.reprBytes _ (slice (rd h' (placeA p S env) (N * t.size)) (k * t.size) t.size)
  have hkb := elem_bound (sz := t.size) hk
  rw [← rd_slice _ _ _ _ _ hkb, vset_getElem _ _ _ _ hj hk, vset_getElem _ _ _ _ hi hk]
  split
  · rename_i e; subst e; exact hvj
  split
  · rename_i _ e; subst e; exact hvi
  rename_i hbk hak
  have e1 : rd h' (placeA p S env + k * t.size) t.size =
      rd h (placeA p S env + k * t.size) t.size := rd_congr fun x hx => by
    have hT := LiveS.trackRoot hab hl hb p (place_in p hc hL hok henv hl (extOk_parent_arr p henv hl)
      (show InR (placeA p S env) (N * t.size) (placeA p S env + k * t.size + x) by unfold InR; omega))
    refine hout _ hT.1 hT.2 ?_ ?_
    · have := elem_disj (sz := t.size) (x := k * t.size + x) (Ne.symm hak) (by omega) (by omega)
      omega
    · have := elem_disj (sz := t.size) (x := k * t.size + x) (Ne.symm hbk) (by omega) (by omega)
      omega
  rw [e1, rd_slice _ _ (N * t.size) _ _ hkb]
  exact hg.2 k hk

end

end Millipede.Flat
