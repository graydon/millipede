module

public import Millipede.Compile.LowerCtPrimitives

/-!
# Constant-time pair-execution lemmas for atoms, places, and returns

This module proves `PairReaches` and `PairEnds` for `atomSrc`, `atomOperand`, `resolvePlace`, and
`emitReturn` under `CtInv`, and establishes agreement of public values and reference addresses
between the two runs.
-/

namespace Millipede.LowerCt

open Millipede
open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.LabelSound
open Millipede.Lower
open Millipede.Lower.Sim
open Millipede.Flat

/-! ## `CtInv` structural agreement -/

mutual
/-- If `t.isSecret = false`, `ValAgree t v₁ v₂` implies `v₁ = v₂`. -/
public theorem valAgree_eq_of_not_secret :
    ∀ (t : LabelTree) (v₁ v₂ : Val), t.isSecret = false → ValAgree t v₁ v₂ → v₁ = v₂
  | .leaf s, v₁, v₂, hs, ha => by
    simp only [LabelTree.isSecret] at hs
    exact ha hs
  | .node s fs, v₁, v₂, hs, ha => by
    have hall : LabelTree.allSecret (.node s fs) = false := by
      -- If `isSecret = false`, not all fields are secret
      cases s with
      | true => simp [LabelTree.isSecret] at hs
      | false =>
        simp only [LabelTree.isSecret, Bool.false_or] at hs
        cases fs with
        | nil => simp [LabelTree.allSecret]
        | cons f fs' =>
          simp only [LabelTree.allSecret, Bool.and_eq_false_iff, Bool.not_false,
            List.isEmpty_cons, Bool.false_and, Bool.false_or]
          simp only [LabelTree.anySecretList, Bool.or_eq_false_iff] at hs
          exact .inr (by simp [LabelTree.allSecretList, not_allSecret_of_not_isSecret f hs.1])
    have ha' := ha hall
    cases v₁ with
    | agg es₁ =>
      cases v₂ with
      | agg es₂ =>
        simp only [ValAgree] at ha'
        congr 1
        exact valAgreeList_eq_of_not_secret fs es₁ es₂ (by
          cases s <;> simp [LabelTree.isSecret] at hs ⊢; exact hs) ha'
      | _ => exact ha'
    | _ => exact ha'
where
  private theorem not_allSecret_of_not_isSecret :
      ∀ (t : LabelTree), t.isSecret = false → t.allSecret = false
    | .leaf s, h => by simpa [LabelTree.isSecret, LabelTree.allSecret] using h
    | .node s fs, h => by
      cases s with
      | true => simp [LabelTree.isSecret] at h
      | false =>
        cases fs with
        | nil => simp [LabelTree.allSecret]
        | cons f fs' =>
          simp only [LabelTree.isSecret, Bool.false_or, LabelTree.anySecretList,
            Bool.or_eq_false_iff] at h
          simp [LabelTree.allSecret, LabelTree.allSecretList, not_allSecret_of_not_isSecret f h.1]

/-- If no tree in `fs` is secret, `ValAgreeList fs es₁ es₂` implies `es₁ = es₂`. -/
public theorem valAgreeList_eq_of_not_secret :
    ∀ (fs : List LabelTree) (es₁ es₂ : List Val),
      LabelTree.anySecretList fs = false → ValAgreeList fs es₁ es₂ → es₁ = es₂
  | [], es₁, es₂, _, ha => ha
  | _ :: _, [], es₂, _, ha => ha
  | _ :: _, _ :: _, [], _, ha => ha
  | f :: fs, e₁ :: es₁, e₂ :: es₂, hs, ha => by
    simp only [LabelTree.anySecretList, Bool.or_eq_false_iff] at hs
    obtain ⟨h1, h2⟩ := ha
    rw [valAgree_eq_of_not_secret f e₁ e₂ hs.1 h1,
      valAgreeList_eq_of_not_secret fs es₁ es₂ hs.2 h2]
end

public theorem CtInv.cellsOf_eq {run₁ run₂ : Lower.Sim.Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) :
    cellsOf run₁ scope = cellsOf run₂ scope := by
  have hda : run₁.dataAddr = run₂.dataAddr := by
    rw [← ct.inv₁.dataAddr, ← ct.inv₂.dataAddr, ct.dataAddrEq]
  simp only [cellsOf, hda, ct.targetsEq]

public theorem CtInv.homeIn_eq {run₁ run₂ : Lower.Sim.Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂) :
    homeIn run₁ scope = homeIn run₂ scope := by
  funext p
  simp only [homeIn, ct.cellsOf_eq]

public theorem CtInv.cell_val_eq {run₁ run₂ : Lower.Sim.Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    {idx : Nat} {c : LabelCheck.Cell} (hc : cells[idx]? = some c)
    (hpub : c.ref = true ∨ (c.ref = false ∧ c.label.isSecret = false)) :
    st₁.cells[idx]? = st₂.cells[idx]? := by
  rcases hpub with href | ⟨hnref, hnsec⟩
  · exact ct.refAgree idx c hc href
  · have hlen₁ : idx < st₁.cells.length := by
      rw [ct.rel.holds₁.length]; exact (List.getElem?_eq_some_iff.1 hc).1
    have hlen₂ : idx < st₂.cells.length := by
      rw [ct.rel.holds₂.length]; exact (List.getElem?_eq_some_iff.1 hc).1
    have hv₁ : st₁.cells[idx]? = some st₁.cells[idx] := List.getElem?_eq_getElem hlen₁
    have hv₂ : st₂.cells[idx]? = some st₂.cells[idx] := List.getElem?_eq_getElem hlen₂
    have hag := (ct.rel.same idx c hc).2 hnref st₁.cells[idx] st₂.cells[idx] hv₁ hv₂
    rw [hv₁, hv₂, valAgree_eq_of_not_secret c.label st₁.cells[idx] st₂.cells[idx] hnsec hag]

/-! ## `atomSrc` and `atomOperand` -/

public theorem atomSrc_leakFree {scope : Lower.Scope} {a : Atom} {alloc after : Alloc}
    {code : Flat.Stmt} {src : Src} {ty : Ty}
    (hlow : atomSrc scope a alloc = .ok ((code, src, ty), after)) :
    stmtLeakFree code = true := by
  cases a with
  | lit s_ty _ =>
    simp only [atomSrc] at hlow
    by_cases hw : scope.width.bytes < s_ty.bytes scope.width
    · simp only [hw, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; rfl
    · simp only [hw, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; rfl
  | unit => obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hlow; rfl
  | var idx =>
    simp only [atomSrc, varSrc] at hlow
    cases hvar : scope.vars[idx]? with
    | none => simp [hvar, M.refuse_ok] at hlow
    | some v =>
      simp only [hvar] at hlow
      cases hv : v.home with
      | none =>
        simp only [hv, M.pure_ok, Prod.mk.injEq] at hlow
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; rfl
      | slot n =>
        simp only [hv] at hlow
        by_cases hwide : Lower.Ty.isWide scope.width v.ty
        · simp only [hwide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; rfl
        · simp only [hwide, Bool.false_eq_true, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; rfl
      | frame off =>
        simp only [hv, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hlow
        obtain ⟨t, a₁, _, ⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; rfl

public theorem atomSrc_memFree {scope : Lower.Scope} {a : Atom} {alloc after : Alloc}
    {code : Flat.Stmt} {src : Src} {ty : Ty} {w : Nat} {ctx : Flat.Ctx w}
    {st st' : Flat.State w} {mem : Memory}
    (hlow : atomSrc scope a alloc = .ok ((code, src, ty), after))
    (reach : Lower.Sim.Reaches ctx code st st') :
    Lower.Sim.Reaches ctx code { st with mem } { st' with mem } := by
  have hsk : code = .skip → Lower.Sim.Reaches ctx code { st with mem } { st' with mem } := by
    rintro rfl; rw [reach.skip_inv]; exact Lower.Sim.Reaches.skip _
  cases a with
  | lit s_ty _ =>
    simp only [atomSrc] at hlow
    by_cases hw : scope.width.bytes < s_ty.bytes scope.width
    · simp only [hw, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; exact hsk rfl
    · simp only [hw, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; exact hsk rfl
  | unit => obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hlow; exact hsk rfl
  | var idx =>
    simp only [atomSrc, varSrc] at hlow
    cases hvar : scope.vars[idx]? with
    | none => simp [hvar, M.refuse_ok] at hlow
    | some v =>
      simp only [hvar] at hlow
      cases hv : v.home with
      | none =>
        simp only [hv, M.pure_ok, Prod.mk.injEq] at hlow
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; exact hsk rfl
      | slot n =>
        simp only [hv] at hlow
        by_cases hwide : Lower.Ty.isWide scope.width v.ty
        · simp only [hwide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; exact hsk rfl
        · simp only [hwide, Bool.false_eq_true, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hlow
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hlow; exact hsk rfl
      | frame off =>
        simp only [hv, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hlow
        obtain ⟨t, a₁, _, ⟨rfl, rfl, rfl⟩, rfl⟩ := hlow
        obtain ⟨f, hf⟩ := reach
        rcases f with _ | f
        · simp [Flat.exec] at hf
        · simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at hf
          subst hf; exact ⟨1, by simp [Flat.exec, Flat.execSimple]⟩

/-- `atomSrc` emits only leak-free statements, so it always satisfies `PairReaches` when
`atomSrc_found` holds on both runs. -/
public theorem atomSrc_pairReaches {run₁ run₂ : Lower.Sim.Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc after : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {a : Atom}
    {code : Flat.Stmt} {src : Src} {ty : Ty} {v₁ v₂ : Val}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hlow : atomSrc scope a alloc = .ok ((code, src, ty), after))
    (hv₁ : a.eval .w64 st₁.cells = some v₁)
    (hv₂ : a.eval .w64 st₂.cells = some v₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂' ∧
      AtomFound run₁ scope alloc after code fst₁ fst₁' ty v₁ src ∧
      AtomFound run₂ scope alloc after code fst₂ fst₂' ty v₂ src := by
  obtain ⟨fst₁', f₁⟩ := atomSrc_found ct.inv₁ hlow hv₁
  obtain ⟨fst₂', f₂⟩ := atomSrc_found ct.inv₂ hlow hv₂
  exact ⟨fst₁', fst₂', .of_leakFree (atomSrc_leakFree hlow) (ct.ctx₁ ▸ f₁.reach) (ct.ctx₂ ▸ f₂.reach),
    f₁, f₂⟩

public theorem atomOperand_mem_slots_eq {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc mid : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ m₁ m₂ : Flat.State 64}
    {a : Atom} {c₁ : Flat.Stmt} {addr off : Nat} {ty : Ty}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hsrc : atomSrc scope a alloc = .ok ((c₁, .mem addr off, ty), mid))
    (r₁ : Reaches lctx₁.ctx c₁ fst₁ m₁) (r₂ : Reaches lctx₂.ctx c₁ fst₂ m₂) :
    m₁.frame.slots addr = m₂.frame.slots addr := by
  cases a with
  | lit s_ty _ =>
    simp only [atomSrc] at hsrc
    by_cases hw : scope.width.bytes < s_ty.bytes scope.width <;> simp [hw, M.pure_ok] at hsrc
  | unit => simp [atomSrc, M.pure_ok] at hsrc
  | var idx =>
    simp only [atomSrc, varSrc] at hsrc
    cases hvar : scope.vars[idx]? with
    | none => simp [hvar, M.refuse_ok] at hsrc
    | some v =>
      simp only [hvar] at hsrc
      cases hv : v.home with
      | none => simp [hv, M.pure_ok] at hsrc
      | slot n =>
        simp only [hv] at hsrc
        by_cases hwide : Lower.Ty.isWide scope.width v.ty
        · simp only [hwide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hsrc
          cases hty : v.ty <;> simp [hty] at hsrc
        · simp only [hwide, Bool.false_eq_true, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hsrc
          cases hty : v.ty <;> simp [hty] at hsrc
      | frame off' =>
        simp only [hv, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hsrc
        obtain ⟨t', a', ⟨rfl, rfl⟩, ⟨rfl, hmem_eq, rfl⟩, rfl⟩ := hsrc
        have haddr_eq : addr = alloc.nextSlot := by cases hmem_eq; rfl
        obtain ⟨fn₁, hfn₁⟩ := r₁; obtain ⟨fn₂, hfn₂⟩ := r₂
        cases fn₁ with | zero => simp [Flat.exec] at hfn₁ | succ _ =>
        cases fn₂ with | zero => simp [Flat.exec] at hfn₂ | succ _ =>
        simp only [Flat.exec, Flat.execSimple] at hfn₁ hfn₂
        have hm₁_eq := Flat.Outcome.normal.inj hfn₁
        have hm₂_eq := Flat.Outcome.normal.inj hfn₂
        have hset : ∀ (f : Frame 64) k v, (f.set k v).slots k = v := fun f k v => by
          simp [Frame.set_slots]
        rw [← hm₁_eq, ← hm₂_eq, haddr_eq]; dsimp only
        erw [hset, hset, ct.dataAddrEq]

/-- `atomOperand` preserves leakage traces when `a` is either a public atom or a reference/slice
variable whose memory address is deterministic, and returns equal words when `a` is public. -/
public theorem atomOperand_pairReaches {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {a : Atom}
    {code : Flat.Stmt} {op : Flat.Operand} {v₁ v₂ : Val}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hlow : atomOperand scope a alloc = .ok ((code, op), after))
    (hv₁ : a.eval .w64 st₁.cells = some v₁)
    (hv₂ : a.eval .w64 st₂.cells = some v₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂' ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ n, fst₁'.frame.slots n = fst₁.frame.slots n ∨ alloc.nextSlot ≤ n) ∧
      (∀ n, fst₂'.frame.slots n = fst₂.frame.slots n ∨ alloc.nextSlot ≤ n) := by
  simp only [atomOperand, M.bind_ok] at hlow
  obtain ⟨⟨c₁, src, ty⟩, mid, hsrc, htail⟩ := hlow
  obtain ⟨m₁, m₂, p₁, f₁, f₂⟩ := atomSrc_pairReaches ct hsrc hv₁ hv₂
  cases src with
  | word w =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 htail
    exact ⟨m₁, m₂, p₁, f₁.fresh, f₂.fresh,
      fun n => by by_cases h : n < alloc.nextSlot; exact .inl (f₁.fresh.slots n h); exact .inr (by omega),
      fun n => by by_cases h : n < alloc.nextSlot; exact .inl (f₂.fresh.slots n h); exact .inr (by omega)⟩
  | mem addr off =>
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at htail
    obtain ⟨t, a₁, hfst, loadCode, a₂, hcopy, ⟨hcode, hop⟩, hafter⟩ := htail
    subst hcode hop hafter
    have hag : m₁.frame.slots addr = m₂.frame.slots addr :=
      atomOperand_mem_slots_eq ct hsrc (ct.ctx₁ ▸ f₁.reach) (ct.ctx₂ ▸ f₂.reach)
    have hfits : destFits .w64 ty (.slot t) = true := by
      obtain ⟨wb, a', hwb, _⟩ := by simpa [copy, M.bind_ok] using hcopy
      cases hty : ty with
      | scalar s =>
        have : Lower.Ty.isWord .w64 (.scalar s) = true := by cases s <;> decide
        simpa [destFits] using this
      | ref _ _ => simp [destFits, Lower.Ty.isWord]
      | _ => simp [hty, wordBytes, M.refuse_ok] at hwb
    have hg := grows_atomSrc scope a alloc _ _ hsrc
    have ha₁_next : t < a₁.nextSlot := by rw [hfst.1, hfst.2]; simp [freshSlot]
    have ha₁_le : alloc.nextSlot ≤ mid.nextSlot := hg.slots
    have ha₁_mid : mid.nextSlot ≤ a₁.nextSlot := by rw [hfst.2]; simp [freshSlot]
    have hm₁_below : ∀ n ∈ srcSlots (.mem addr off), n < a₁.nextSlot := by
      intro n hn; simp only [srcSlots, List.mem_singleton] at hn; subst hn
      have := f₁.below n (by simp [srcSlots]); omega
    have hm₂_below : ∀ n ∈ srcSlots (.mem addr off), n < a₁.nextSlot := by
      intro n hn; simp only [srcSlots, List.mem_singleton] at hn; subst hn
      have := f₂.below n (by simp [srcSlots]); omega
    have rdy₁ : CopyReady (width := .w64) (homeIn run₁ scope) alloc a₁ m₁ ty v₁ (.mem addr off) (.slot t) :=
      { grows := by omega
        holds := f₁.holds
        srcBelow := hm₁_below
        destBelow := fun n hn => by simp [destReads] at hn
        fits := hfits
        room := nofun
        pairApart := ⟨nofun, nofun, nofun⟩
        memApart := nofun }
    have rdy₂ : CopyReady (width := .w64) (homeIn run₂ scope) alloc a₁ m₂ ty v₂ (.mem addr off) (.slot t) :=
      { grows := by omega
        holds := f₂.holds
        srcBelow := hm₂_below
        destBelow := fun n hn => by simp [destReads] at hn
        fits := hfits
        room := nofun
        pairApart := ⟨nofun, nofun, nofun⟩
        memApart := nofun }
    have hcopy' : copy .w64 ty (.mem addr off) (.slot t) a₁ = .ok (loadCode, a₂) := by
      rwa [← ct.inv₁.scopeWidth]
    obtain ⟨m₁', m₂', c₁, c₂, hc₁, hc₂, p₂, st₁', st₂'⟩ :=
      copy_pairReaches (lctx₁ := lctx₁) (lctx₂ := lctx₂)
        rdy₁ rdy₂ hcopy' (fun _ _ h => by cases h; exact hag) nofun
    have hw_eq : a₁.work = a₂.work := by
      obtain ⟨wb, a', hwb, w, a'', hw, hcode⟩ := by simpa [copy, M.bind_ok] using hcopy'
      have hwb_vals : (wb = 1 ∨ wb = 2 ∨ wb = 4 ∨ wb = 8) ∧ a₁.work = a'.work := by
        cases ty <;> simp [wordBytes, M.pure_ok, M.refuse_ok] at hwb
        · obtain ⟨rfl, rfl⟩ := hwb
          refine ⟨?_, rfl⟩
          rename_i s; cases s <;> simp [Scalar.bytes, Core.Width.bytes] <;> decide
        · obtain ⟨rfl, rfl⟩ := hwb; exact ⟨by simp [Core.Width.bytes]; decide, rfl⟩
      have hw₂ : a'.work = a''.work := by
        rcases hwb_vals.1 with rfl | rfl | rfl | rfl <;>
          (simp only [accessOf, M.pure_ok] at hw; exact congrArg Alloc.work hw.2)
      have hw₃ : a''.work = a₂.work := by
        split at hcode <;> (obtain ⟨_, rfl⟩ := M.pure_ok.1 hcode; rfl)
      omega
    have hc0₁ : c₁ = 0 := by omega
    have hc0₂ : c₂ = 0 := by omega
    simp only [hc0₁, hc0₂, Nat.add_zero] at p₂
    obtain ⟨w₁, hof₁, _⟩ := st₁'
    obtain ⟨w₂, hof₂, _⟩ := st₂'
    have hof₁' : OnlyFresh alloc m₁ m₁' :=
      { dataAddr := hof₁.dataAddr, mem := hof₁.mem, world := hof₁.world, cost := hof₁.cost
        slots := fun n hn => by
          rw [hof₁.slots n hn, Frame.set_slots, if_neg (by omega)] }
    have hof₂' : OnlyFresh alloc m₂ m₂' :=
      { dataAddr := hof₂.dataAddr, mem := hof₂.mem, world := hof₂.world, cost := hof₂.cost
        slots := fun n hn => by
          rw [hof₂.slots n hn, Frame.set_slots, if_neg (by omega)] }
    exact ⟨m₁', m₂', PairReaches.seq p₁ p₂,
      f₁.fresh.trans hof₁', f₂.fresh.trans hof₂',
      fun n => by
        by_cases h : n < alloc.nextSlot
        · exact .inl ((hof₁'.slots n h).trans (f₁.fresh.slots n h))
        · exact .inr (by omega),
      fun n => by
        by_cases h : n < alloc.nextSlot
        · exact .inl ((hof₂'.slots n h).trans (f₂.fresh.slots n h))
        · exact .inr (by omega)⟩
  | none | pair _ | wide _ _ => exact (M.refuse_ok.1 htail).elim

/-- If `atomLabel cells a = .ok l` with `l.isSecret = false`, then `atomOperand` produces equal
operands in both runs. -/
public theorem atomOperand_public_eval {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {a : Atom}
    {code : Flat.Stmt} {op : Flat.Operand} {v₁ v₂ : Val} {l : LabelTree}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hpub : atomLabel cells a = .ok l) (hnsec : l.isSecret = false)
    (hlow : atomOperand scope a alloc = .ok ((code, op), after))
    (hv₁ : a.eval .w64 st₁.cells = some v₁)
    (hv₂ : a.eval .w64 st₂.cells = some v₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ code fst₁ fst₂ fst₁' fst₂' ∧
      op.eval fst₁'.frame = op.eval fst₂'.frame ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' := by
  obtain ⟨fst₁', fst₂', hp, of₁, of₂, hs₁, hs₂⟩ := atomOperand_pairReaches ct hlow hv₁ hv₂
  refine ⟨fst₁', fst₂', hp, ?_, of₁, of₂⟩
  have hlow' := hlow
  simp only [atomOperand, M.bind_ok] at hlow'
  obtain ⟨⟨c₁, src, ty⟩, mid, hsrc, htail⟩ := hlow'
  cases a with
  | lit s_ty _ =>
    simp only [atomSrc] at hsrc
    by_cases hw : scope.width.bytes < s_ty.bytes scope.width
    · simp only [hw, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hsrc
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hsrc; simp [M.refuse_ok] at htail
    · simp only [hw, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hsrc
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hsrc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 htail; rfl
  | unit =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hsrc; simp [M.refuse_ok] at htail
  | var idx =>
    simp only [atomLabel] at hpub
    cases hcell : cells[idx]? with
    | none => simp [hcell, LabelCheck.refuse] at hpub
    | some cell =>
      simp only [hcell] at hpub
      by_cases href : cell.ref
      · simp [href, LabelCheck.refuse] at hpub
      · simp only [href, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hpub
        subst hpub
        have hval_eq := ct.cell_val_eq hcell (.inr ⟨by simpa using href, hnsec⟩)
        simp only [Atom.eval] at hv₁ hv₂
        rw [hval_eq, hv₂] at hv₁; obtain rfl := Option.some.inj hv₁
        cases hv₂' : v₂ with
        | scalar s n =>
          have hev₁ : Atom.eval .w64 st₁.cells (.var idx) = some (.scalar s n) := by
            simp [Atom.eval, hval_eq, hv₂, hv₂']
          have hev₂ : Atom.eval .w64 st₂.cells (.var idx) = some (.scalar s n) := by
            simp [Atom.eval, hv₂, hv₂']
          obtain ⟨f₁, s₁', e₁, _, hw₁⟩ := atomOperand_word ct.inv₁ hlow hev₁
          obtain ⟨f₂, s₂', e₂, _, hw₂⟩ := atomOperand_word ct.inv₂ hlow hev₂
          obtain ⟨g₁, g₂, _, eg₁, eg₂, _⟩ := hp
          have eq₁ := Flat.Outcome.normal.inj (exec_det eg₁ (by simp) (ct.ctx₁ ▸ e₁) (by simp))
          have eq₂ := Flat.Outcome.normal.inj (exec_det eg₂ (by simp) (ct.ctx₂ ▸ e₂) (by simp))
          have h₁ : op.eval fst₁'.frame = BitVec.ofNat 64 (s.word .w64 n) := by
            rw [eq₁]; exact hw₁
          have h₂ : op.eval fst₂'.frame = BitVec.ofNat 64 (s.word .w64 n) := by
            rw [eq₂]; exact hw₂
          exact h₁.trans h₂.symm
        | ref _ =>
          have hok₂ := ct.rel.holds₂.cell idx cell _ hcell hv₂
          have hrf := hok₂.1 (by simpa using href)
          rw [hv₂'] at hrf
          dsimp only [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf; cases hrf
        | slice _ _ _ =>
          have hok₂ := ct.rel.holds₂.cell idx cell _ hcell hv₂
          have hrf := hok₂.1 (by simpa using href)
          rw [hv₂'] at hrf
          dsimp only [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at hrf; cases hrf
        | _ =>
          obtain ⟨_, f₁⟩ := atomSrc_found ct.inv₁ hsrc (by
            simp only [Atom.eval]; rw [hval_eq, hv₂])
          have hholds := f₁.holds
          cases src with
          | word _ =>
            obtain ⟨_, _, hwo, _⟩ := hholds
            rw [hv₂'] at hwo
            cases ty <;> (dsimp only [wordOf] at hwo; cases hwo)
          | mem _ _ =>
            simp only [M.bind_ok, freshSlot_ok] at htail
            obtain ⟨t', a', _, loadCode, a'', hcopy, _⟩ := htail
            obtain ⟨wb, a''', hwb, _⟩ := by simpa [copy, M.bind_ok] using hcopy
            cases ty <;> simp [wordBytes, M.pure_ok, M.refuse_ok] at hwb
            · simp only [SrcAt] at hholds
              obtain ⟨bs, enc, _⟩ := hholds
              rw [hv₂'] at enc
              simp only [Ty.encodeIn, Ty.encode] at enc
              cases enc
            · simp only [SrcAt] at hholds
              obtain ⟨bs, enc, _⟩ := hholds
              rw [hv₂'] at enc
              simp only [Ty.encodeIn] at enc
              cases enc
          | none | pair _ | wide _ _ => simp [M.refuse_ok] at htail

private theorem indexAddr_slice_slot_eq {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {idx f : Nat} {elem : Ty} {excl w : Bool}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hidx : idx < st₁.cells.length)
    (hcell₁ : ∃ arr start len, st₁.cells[idx]? = some (.slice arr start len))
    (hc₁ : (cellsOf run₁ scope)[idx]? = some ⟨.slice excl elem, .pair f, w⟩) :
    fst₁.frame.slots f = fst₂.frame.slots f := by
  obtain ⟨arr, start, len, hst₁⟩ := hcell₁
  have hlen₁ : idx < cells.length := by rw [← ct.rel.holds₁.length]; exact hidx
  have hcl : cells[idx]? = some cells[idx] := List.getElem?_eq_getElem hlen₁
  have hok := ct.rel.holds₁.cell idx cells[idx] (.slice arr start len) hcl hst₁
  have href : cells[idx].ref = true := by
    cases h : cells[idx].ref
    · have := hok.1 h; dsimp only [Borrow.NoAlias.refFree] at this; cases this
    · rfl
  have hst₂ : st₂.cells[idx]? = some (.slice arr start len) := by
    rw [← ct.refAgree idx cells[idx] hcl href, hst₁]
  have hc₂ : (cellsOf run₂ scope)[idx]? = some ⟨.slice excl elem, .pair f, w⟩ := by
    simpa [ct.cellsOf_eq] using hc₁
  have hh₁ := ct.inv₁.cells.2 idx ⟨.slice excl elem, .pair f, w⟩ (.slice arr start len) hc₁ hst₁
  have hh₂ := ct.inv₂.cells.2 idx ⟨.slice excl elem, .pair f, w⟩ (.slice arr start len) hc₂ hst₂
  simp only [Sim.Holds, SliceHolds] at hh₁ hh₂
  obtain ⟨hm₁, _, hhm₁, _, _, _, _, hs₁, _⟩ := hh₁
  obtain ⟨hm₂, _, hhm₂, _, _, _, _, hs₂, _⟩ := hh₂
  rw [ct.homeIn_eq] at hhm₁
  rw [hhm₁] at hhm₂; obtain rfl := Option.some.inj hhm₂
  rw [hs₁, hs₂]

private theorem locAt_mem_slots_eq {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    {ty : Ty} {path : Path} {a : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (l₁ : LocAt run₁ scope fst₁' ty path (.mem a 0))
    (l₂ : LocAt run₂ scope fst₂' ty path (.mem a 0)) :
    fst₁'.frame.slots a = fst₂'.frame.slots a := by
  obtain ⟨h₁, hh₁, _, _, ha₁, _⟩ := l₁
  obtain ⟨h₂, hh₂, _, _, ha₂, _⟩ := l₂
  rw [ct.homeIn_eq] at hh₁
  rw [hh₁] at hh₂; obtain rfl := Option.some.inj hh₂
  simp only [BitVec.add_zero] at ha₁ ha₂
  have h₁' : fst₁'.frame.slots a = BitVec.ofNat 64 h₁.addr := ha₁
  have h₂' : fst₂'.frame.slots a = BitVec.ofNat 64 h₁.addr := ha₂
  exact h₁'.trans h₂'.symm

private theorem indexAddr_pairReaches
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {alloc after : Alloc}
    {base iop : Flat.Operand} {elemSize t' : Nat} {acode : Flat.Stmt}
    {s₁ s₂ : Flat.State 64}
    (hacode : indexAddr base iop elemSize alloc = .ok ((acode, t'), after))
    (hbase : Flat.Operand.eval s₁.frame base = Flat.Operand.eval s₂.frame base)
    (hiop : Flat.Operand.eval s₁.frame iop = Flat.Operand.eval s₂.frame iop) :
    ∃ s₁' s₂', PairReaches lctx₁ lctx₂ acode s₁ s₂ s₁' s₂' ∧
      s₁'.frame.slots t' = s₂'.frame.slots t' := by
  simp only [indexAddr, M.bind_ok, freshSlot_ok] at hacode
  obtain ⟨t, a₁, ⟨ht, ha₁⟩, hif⟩ := hacode
  split at hif
  · simp only [M.pure_ok, Prod.mk.injEq] at hif
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hif
    let s₁' := { s₁ with frame := s₁.frame.set t (Flat.BinOp.eval .add (Flat.Operand.eval s₁.frame base) (Flat.Operand.eval s₁.frame iop)) }
    let s₂' := { s₂ with frame := s₂.frame.set t (Flat.BinOp.eval .add (Flat.Operand.eval s₂.frame base) (Flat.Operand.eval s₂.frame iop)) }
    refine ⟨s₁', s₂', .of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) ⟨1, rfl⟩ ⟨1, rfl⟩, ?_⟩
    simp [s₁', s₂', Frame.set_slots, hbase, hiop]
  · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hif
    obtain ⟨u, a₂, ⟨hu, ha₂⟩, ⟨rfl, rfl⟩, rfl⟩ := hif
    let m₁ := { s₁ with frame := s₁.frame.set u (Flat.BinOp.eval .mul (Flat.Operand.eval s₁.frame iop) (Flat.Operand.eval s₁.frame (.imm elemSize))) }
    let m₂ := { s₂ with frame := s₂.frame.set u (Flat.BinOp.eval .mul (Flat.Operand.eval s₂.frame iop) (Flat.Operand.eval s₂.frame (.imm elemSize))) }
    let s₁' := { m₁ with frame := m₁.frame.set t (Flat.BinOp.eval .add (Flat.Operand.eval m₁.frame base) (Flat.Operand.eval m₁.frame (.slot u))) }
    let s₂' := { m₂ with frame := m₂.frame.set t (Flat.BinOp.eval .add (Flat.Operand.eval m₂.frame base) (Flat.Operand.eval m₂.frame (.slot u))) }
    have hp₁ : PairReaches lctx₁ lctx₂ (.bin u .mul iop (.imm elemSize)) s₁ s₂ m₁ m₂ :=
      .of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) ⟨1, rfl⟩ ⟨1, rfl⟩
    have hp₂ : PairReaches lctx₁ lctx₂ (.bin t .add base (.slot u)) m₁ m₂ s₁' s₂' :=
      .of_leakFree (by simp [stmtLeakFree, Flat.BinOp.isVarLatency]) ⟨1, rfl⟩ ⟨1, rfl⟩
    refine ⟨s₁', s₂', by simpa [seqs] using PairReaches.seq hp₁ hp₂, ?_⟩
    have hbase_m : Flat.Operand.eval m₁.frame base = Flat.Operand.eval m₂.frame base := by
      cases base <;> simp [Flat.Operand.eval, m₁, m₂, Frame.set_slots]
      split
      · cases iop <;> simp [Flat.Operand.eval] at hiop <;> simp [hiop]
      · exact hbase
    have hu_eq : m₁.frame.slots u = m₂.frame.slots u := by
      simp [m₁, m₂, Frame.set_slots]; rw [hiop]
    simp [s₁', s₂', Frame.set_slots]; rw [hbase_m]; simp [Flat.Operand.eval, hu_eq]

private theorem resolvePlace_not_pair {scope : Lower.Scope} {p : Core.Place} {alloc a₁ : Alloc}
    {rb : Resolved} {f : Nat} (h : resolvePlace scope p alloc = .ok (rb, a₁))
    (hloc : rb.loc = .pair f) : ∃ idx, p = .var idx := by
  cases p with
  | var idx => exact ⟨idx, rfl⟩
  | field b k =>
    simp only [resolvePlace, M.bind_ok] at h
    obtain ⟨⟨rc, rl, rty⟩, a', _, htl⟩ := h
    cases rty with
    | struct flds _ =>
      cases rl <;> simp only [M.refuse_ok] at htl
      cases hfg : flds.get? k with
      | none => simp [hfg, M.refuse_ok] at htl
      | some fty =>
        cases hfo : (flds.fieldOffsets scope.width)[k]? with
        | none => simp [hfg, hfo, M.refuse_ok] at htl
        | some off =>
          simp only [hfg, hfo, M.pure_ok] at htl
          obtain ⟨rfl, rfl⟩ := htl; cases hloc
    | _ => simp only [M.refuse_ok] at htl
  | index b idx =>
    simp only [resolvePlace, M.bind_ok] at h
    obtain ⟨⟨rc, rl, rty⟩, a', _, _, _, _, htl⟩ := h
    cases rty <;> cases rl <;> simp only [M.refuse_ok] at htl
    · cases idx with
      | lit _ _ =>
        simp only [M.pure_ok] at htl; obtain ⟨rfl, rfl⟩ := htl; cases hloc
      | unit | var _ =>
        obtain ⟨⟨_, _⟩, a'', _, hp⟩ := M.bind_ok.1 htl
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hp; cases hloc
    · obtain ⟨⟨_, _⟩, a'', _, hp⟩ := M.bind_ok.1 htl
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hp; cases hloc
  | deref b =>
    simp only [resolvePlace, M.bind_ok] at h
    obtain ⟨⟨rc, rl, rty⟩, a', _, htl⟩ := h
    cases rty <;> cases rl <;> simp only [M.refuse_ok] at htl
    · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 htl; cases hloc
    · obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := by
        simpa [M.bind_ok, freshSlot_ok, M.pure_ok] using htl
      cases hloc

public theorem resolvePlace_var_pairReaches {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {idx : Nat} {r : Resolved} {ctx : Check.Ctx} {t : Ty} {path₁ path₂ : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hlow : resolvePlace scope (.var idx) alloc = .ok (r, after))
    (agrees : Agrees scope ctx) (ht : Check.placeTy ctx (.var idx) = .ok t)
    (hp₁_sc : Place.resolve scope.width st₁ (.var idx) = some path₁)
    (hp₂_sc : Place.resolve scope.width st₂ (.var idx) = some path₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ r.code fst₁ fst₂ fst₁' fst₂' ∧
      LocAt run₁ scope fst₁' r.ty path₁ r.loc ∧ LocAt run₂ scope fst₂' r.ty path₂ r.loc ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ a o, r.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a) := by
  obtain ⟨_, f₁⟩ := (resolvePlace_found ct.inv₁ agrees (.var idx) ⟨hlow, ht, hp₁_sc⟩).found
  obtain ⟨_, f₂⟩ := (resolvePlace_found ct.inv₂ agrees (.var idx) ⟨hlow, ht, hp₂_sc⟩).found
  simp only [resolvePlace] at hlow
  cases hvar : scope.vars[idx]? with
  | none => simp [hvar, M.refuse_ok] at hlow
  | some v =>
    simp only [hvar] at hlow
    have hlf : stmtLeakFree r.code = true := by
      cases hv : v.home with
      | none => simp [hv, M.pure_ok] at hlow; obtain ⟨rfl, rfl⟩ := hlow; rfl
      | slot n =>
        cases hty : v.ty <;> simp [hv, hty, M.pure_ok] at hlow <;> obtain ⟨rfl, rfl⟩ := hlow <;> rfl
      | frame off =>
        simp only [hv, M.bind_ok, freshSlot_ok, M.pure_ok] at hlow
        obtain ⟨_, _, _, ⟨rfl, rfl⟩, rfl⟩ := hlow; rfl
    refine ⟨_, _, .of_leakFree hlf (ct.ctx₁ ▸ f₁.reach) (ct.ctx₂ ▸ f₂.reach),
      f₁.at_, f₂.at_, f₁.fresh, f₂.fresh, ?_⟩
    intro a o hloc
    cases hv : v.home with
    | none => simp [hv, M.pure_ok] at hlow; obtain ⟨rfl, rfl⟩ := hlow; cases hloc
    | slot n =>
      cases hty : v.ty <;> simp [hv, hty, M.pure_ok] at hlow <;> obtain ⟨rfl, rfl⟩ := hlow
      all_goals try cases hloc
      all_goals (split at hloc <;> cases hloc)
    | frame off =>
      simp only [hv, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at hlow
      obtain ⟨t', a₁, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := hlow
      cases hloc
      obtain ⟨fn₁, hfn₁⟩ := f₁.reach; obtain ⟨fn₂, hfn₂⟩ := f₂.reach
      cases fn₁ with | zero => simp [Flat.exec] at hfn₁ | succ _ =>
      cases fn₂ with | zero => simp [Flat.exec] at hfn₂ | succ _ =>
      simp only [Flat.exec, Flat.execSimple] at hfn₁ hfn₂
      have hm₁_eq := Flat.Outcome.normal.inj hfn₁
      have hm₂_eq := Flat.Outcome.normal.inj hfn₂
      have hset : ∀ (f : Frame 64) k v, (f.set k v).slots k = v := fun f k v => by simp [Frame.set_slots]
      rw [← hm₁_eq, ← hm₂_eq]; dsimp only
      erw [hset, hset, ct.dataAddrEq]

private theorem resolvePlace_field_pairReaches {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {base : Core.Place} {k : Nat} {r : Resolved} {pl : PlaceLabel} {ctx : Check.Ctx} {t : Ty}
    {path₁ path₂ : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hrec : ∀ {after' r' pl' t' p₁' p₂'},
      placeLabel cells base = .ok pl' → pl'.index = false →
      resolvePlace scope base alloc = .ok (r', after') → Check.placeTy ctx base = .ok t' →
      base.resolve .w64 st₁ = some p₁' → base.resolve .w64 st₂ = some p₂' →
      ∃ fst₁' fst₂', PairReaches lctx₁ lctx₂ r'.code fst₁ fst₂ fst₁' fst₂' ∧
        LocAt run₁ scope fst₁' r'.ty p₁' r'.loc ∧ LocAt run₂ scope fst₂' r'.ty p₂' r'.loc ∧
        OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
        (∀ a o, r'.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a))
    (hpl : placeLabel cells (.field base k) = .ok pl) (hidx : pl.index = false)
    (hlow : resolvePlace scope (.field base k) alloc = .ok (r, after))
    (agrees : Agrees scope ctx) (ht : Check.placeTy ctx (.field base k) = .ok t)
    (hp₁ : (Core.Place.field base k).resolve .w64 st₁ = some path₁)
    (hp₂ : (Core.Place.field base k).resolve .w64 st₂ = some path₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ r.code fst₁ fst₂ fst₁' fst₂' ∧
      LocAt run₁ scope fst₁' r.ty path₁ r.loc ∧ LocAt run₂ scope fst₂' r.ty path₂ r.loc ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ a o, r.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a) := by
  have hp₁_sc : (Core.Place.field base k).resolve scope.width st₁ = some path₁ := by rwa [ct.inv₁.scopeWidth]
  have hp₂_sc : (Core.Place.field base k).resolve scope.width st₂ = some path₂ := by rwa [ct.inv₂.scopeWidth]
  obtain ⟨_, f₁⟩ := (resolvePlace_found ct.inv₁ agrees (.field base k) ⟨hlow, ht, hp₁_sc⟩).found
  obtain ⟨_, f₂⟩ := (resolvePlace_found ct.inv₂ agrees (.field base k) ⟨hlow, ht, hp₂_sc⟩).found
  simp only [placeLabel, except_bind_ok] at hpl
  obtain ⟨bpl, hbpl, hpl_eq⟩ := hpl
  have hbidx : bpl.index = false := by cases hpl_eq; exact hidx
  simp only [resolvePlace, M.bind_ok] at hlow
  obtain ⟨rb, mid, hblow, htail⟩ := hlow
  simp only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] at ht
  obtain ⟨bt, hbt, _⟩ := ht
  simp only [Core.Place.resolve] at hp₁ hp₂
  cases hbp₁ : base.resolve .w64 st₁ with
  | none => simp [hbp₁] at hp₁
  | some bpath₁ =>
    cases hbp₂ : base.resolve .w64 st₂ with
    | none => simp [hbp₂] at hp₂
    | some bpath₂ =>
      obtain ⟨m₁, m₂, hp, _, _, _, _, hmem⟩ := hrec hbpl hbidx hblow hbt hbp₁ hbp₂
      cases hty : rb.ty <;> simp [hty] at htail
      cases hloc : rb.loc <;> simp [hloc] at htail
      rename_i fields _ a o
      cases hf1 : fields.get? k <;> simp [hf1] at htail
      cases hf2 : (fields.fieldOffsets scope.width)[k]? <;> simp [hf2] at htail
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 htail
      obtain ⟨fa₁, efa₁⟩ := (ct.ctx₁ ▸ f₁.reach : Reaches lctx₁.ctx rb.code fst₁ _)
      obtain ⟨fa₂, efa₂⟩ := (ct.ctx₂ ▸ f₂.reach : Reaches lctx₂.ctx rb.code fst₂ _)
      obtain ⟨fb₁, efb₁⟩ := hp.reach₁
      obtain ⟨fb₂, efb₂⟩ := hp.reach₂
      have hm₁ := Flat.Outcome.normal.inj (exec_det efa₁ (by simp) efb₁ (by simp))
      have hm₂ := Flat.Outcome.normal.inj (exec_det efa₂ (by simp) efb₂ (by simp))
      refine ⟨m₁, m₂, hp, hm₁ ▸ f₁.at_, hm₂ ▸ f₂.at_, hm₁ ▸ f₁.fresh, hm₂ ▸ f₂.fresh, ?_⟩
      intro a' o' heq; cases heq; exact hmem a o hloc

private theorem resolvePlace_index_arr_base_label {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc a₁ : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {base : Core.Place} {rb : Resolved} {view : PlaceLabel} {ctx : Check.Ctx} {bt elem : Ty}
    {n iv₁ : Nat} {bpath₁ path₁ : Path} {i : Atom}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (agrees : Agrees scope ctx) (hbt : Check.placeWritable.placeTy ctx base = .ok bt)
    (hblow : resolvePlace scope base alloc = .ok (rb, a₁))
    (hty : rb.ty = .arr elem n)
    (hview : (match base with | .var idx => viewLabel cells idx | _ => placeLabel cells base) = .ok view)
    (hidx_v : view.index = false)
    (hbp₁ : base.resolve .w64 st₁ = some bpath₁)
    (hi₁ : i.evalScalar .w64 st₁.cells .usize = some iv₁)
    (hp₁ : (match base.resolve .w64 st₁, i.evalScalar .w64 st₁.cells .usize with
      | some path, some iv => match st₁.get path with
        | some (.agg elems) => if iv < elems.length then some ⟨path.root, path.sel ++ [iv]⟩ else none
        | some (.slice array start len) => if iv < len then some ⟨array.root, array.sel ++ [start + iv]⟩ else none
        | _ => none
      | _, _ => none) = some path₁) :
    ∃ bpl, placeLabel cells base = .ok bpl ∧ bpl.index = false := by
  cases base with
  | field _ _ | index _ _ | deref _ => exact ⟨view, hview, hidx_v⟩
  | var idx =>
    simp only [viewLabel] at hview
    cases hc : cells[idx]? with
    | none => simp [hc, LabelCheck.refuse] at hview
    | some c =>
      simp only [hc, Except.ok.injEq] at hview; subst hview
      have hcr : c.ref = false := by
        have hlen₁ : idx < st₁.cells.length := by
          rw [ct.rel.holds₁.length]; exact (List.getElem?_eq_some_iff.1 hc).1
        have hbp₁_saved : Core.Place.resolve .w64 st₁ (.var idx) = some bpath₁ := hbp₁
        simp only [Core.Place.resolve, hlen₁, ↓reduceIte, Option.some.injEq] at hbp₁
        subst hbp₁
        have hlt₁ : st₁.cells.length - 1 - idx < st₁.cells.length := by omega
        simp only [hbp₁_saved, hi₁, Core.State.get, Core.State.cellAt, hlt₁, ↓reduceIte,
          show st₁.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega] at hp₁
        have hst₁_ne : ∃ elems, st₁.cells[idx]? = some (.agg elems) := by
          cases hcv : st₁.cells[idx]? with
          | none => simp [hcv, Val.get] at hp₁
          | some cv =>
            cases cv with
            | agg elems => exact ⟨elems, rfl⟩
            | slice arr start len =>
              exfalso
              obtain ⟨_, fb₁⟩ := (resolvePlace_found ct.inv₁ agrees (.var idx)
                ⟨hblow, hbt, by rw [ct.inv₁.scopeWidth]; exact hbp₁_saved⟩).found
              have := fb₁.at_
              simp only [resolvePlace] at hblow
              cases hvar : scope.vars[idx]? with
              | none => simp [hvar, M.refuse_ok] at hblow
              | some v =>
                have hvc : ∃ c, (cellsOf run₁ scope)[idx]? = some c ∧ c.ty = v.ty :=
                  ⟨varCell .w64 run₁.dataAddr v, by
                    rw [cellsOf, List.getElem?_append_left (by simp [(List.getElem?_eq_some_iff.1 hvar).1]),
                      List.getElem?_map, hvar]; rfl,
                    by cases hv : v.home <;> simp [varCell, hv] <;> cases v.ty <;> first | rfl | (split <;> rfl)⟩
                obtain ⟨c', hc', hcty⟩ := hvc
                have hty_v : ∃ n', v.ty = .arr elem n' := by
                  cases hv : v.home <;> simp only [hvar, hv, M.pure_ok] at hblow
                  · obtain ⟨rfl, rfl⟩ := hblow; exact ⟨_, hty⟩
                  · cases hty' : v.ty <;> simp only [hty', M.pure_ok] at hblow <;> obtain ⟨rfl, rfl⟩ := hblow <;> exact ⟨_, hty⟩
                  · simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at hblow
                    obtain ⟨_, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := hblow; exact ⟨_, hty⟩
                obtain ⟨n', hty_v⟩ := hty_v
                have hh := ct.inv₁.cells.2 idx c' (.slice arr start len) hc' hcv
                simp only [Sim.Holds, hcty, hty_v] at hh
                cases hcp : c'.place with
                | none => simp only [hcp] at hh; cases hh.1
                | slot _ => simp only [hcp] at hh; exact absurd hh.1 (by simp [Ty.admits])
                | pair _ => simp only [hcp] at hh
                | mem _ => simp only [hcp] at hh; obtain ⟨_, enc, _⟩ := hh; simp [Ty.encodeIn] at enc
            | _ => simp [hcv, Val.get] at hp₁
        obtain ⟨elems, hst₁_agg⟩ := hst₁_ne
        have hok₁ := ct.rel.holds₁.cell idx c (.agg elems) hc hst₁_agg
        cases hcr' : c.ref
        · rfl
        · obtain ⟨_, _, htg, _⟩ := hok₁.2 hcr'; simp [Val.target] at htg
      exact ⟨⟨c.label, false, some (idx, [])⟩, by simp [placeLabel, hc, hcr], rfl⟩

private theorem resolvePlace_index_arr_pairReaches {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc a₁ a₂ after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ w₁ w₂ : Flat.State 64}
    {base : Core.Place} {i : Atom} {rb r : Resolved} {icode : Flat.Stmt} {iop : Flat.Operand}
    {bpl : PlaceLabel} {il : LabelTree} {ctx : Check.Ctx} {bt elem : Ty} {n a o iv₁ iv₂ : Nat}
    {bpath₁ bpath₂ path₁ path₂ : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (agrees : Agrees scope ctx) (hbt : Check.placeWritable.placeTy ctx base = .ok bt)
    (hblow : resolvePlace scope base alloc = .ok (rb, a₁))
    (hil : atomLabel cells i = .ok il) (hidx_i : il.isSecret = false)
    (hilow : atomOperand scope i a₁ = .ok ((icode, iop), a₂))
    (hvi₁ : i.eval .w64 st₁.cells = some (.scalar .usize iv₁))
    (hvi₂ : i.eval .w64 st₂.cells = some (.scalar .usize iv₂))
    (hbpl : placeLabel cells base = .ok bpl) (hbidx : bpl.index = false)
    (hbp₁ : base.resolve .w64 st₁ = some bpath₁) (hbp₂ : base.resolve .w64 st₂ = some bpath₂)
    (hm_rec : ∃ m₁ m₂, PairReaches lctx₁ lctx₂ rb.code fst₁ fst₂ m₁ m₂ ∧
      OnlyFresh alloc fst₁ m₁ ∧ OnlyFresh alloc fst₂ m₂ ∧
      (∀ a o, rb.loc = .mem a o → m₁.frame.slots a = m₂.frame.slots a))
    (hloc : rb.loc = .mem a o) (hty : rb.ty = .arr elem n)
    (htail : (match i with
      | .lit _ v => (pure { code := rb.code, loc := .mem a (o + v * elem.size scope.width), ty := elem } : M Resolved)
      | _ => do let (acode, t') ← indexAddr (.slot a) iop (elem.size scope.width);
                pure { code := seqs [rb.code, icode, acode], loc := .mem t' o, ty := elem }) a₂ = .ok (r, after))
    (f₁ : PlaceFound run₁ scope alloc after r fst₁ w₁ path₁)
    (f₂ : PlaceFound run₂ scope alloc after r fst₂ w₂ path₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ r.code fst₁ fst₂ fst₁' fst₂' ∧
      LocAt run₁ scope fst₁' r.ty path₁ r.loc ∧ LocAt run₂ scope fst₂' r.ty path₂ r.loc ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ a' o', r.loc = .mem a' o' → fst₁'.frame.slots a' = fst₂'.frame.slots a') := by
  obtain ⟨m₁, m₂, hp₁', of₁', of₂', hmem⟩ := hm_rec
  have hct' : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₁ st₁ st₂ m₁ m₂ :=
    CtInv.fresh ct of₁' of₂' (grows_resolvePlace scope base alloc _ _ hblow)
  obtain ⟨n₁, n₂, hp₂', hop, of₁'', of₂''⟩ :=
    atomOperand_public_eval hct' hil hidx_i hilow hvi₁ hvi₂
  cases i with
  | lit _ v =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 htail
    obtain ⟨fa₁, efa₁⟩ := (ct.ctx₁ ▸ f₁.reach : Reaches lctx₁.ctx rb.code fst₁ _)
    obtain ⟨fa₂, efa₂⟩ := (ct.ctx₂ ▸ f₂.reach : Reaches lctx₂.ctx rb.code fst₂ _)
    obtain ⟨fb₁, efb₁⟩ := hp₁'.reach₁; obtain ⟨fb₂, efb₂⟩ := hp₁'.reach₂
    have hm₁ := Flat.Outcome.normal.inj (exec_det efa₁ (by simp) efb₁ (by simp))
    have hm₂ := Flat.Outcome.normal.inj (exec_det efa₂ (by simp) efb₂ (by simp))
    refine ⟨m₁, m₂, hp₁', hm₁ ▸ f₁.at_, hm₂ ▸ f₂.at_, hm₁ ▸ f₁.fresh, hm₂ ▸ f₂.fresh, ?_⟩
    intro a' o' heq; cases heq; exact hmem a o hloc
  | unit | var _ =>
    simp only [M.bind_ok, M.pure_ok] at htail
    obtain ⟨⟨acode, t'⟩, a₃, hia, hr_eq, hafter⟩ := htail
    subst hafter; subst hr_eq
    obtain ⟨_, fb₁⟩ := (resolvePlace_found ct.inv₁ agrees base ⟨hblow, hbt, by rwa [ct.inv₁.scopeWidth]⟩).found
    have ha_lt : a < a₁.nextSlot := (fb₁.below a (by simp [hloc, locSlots])).1
    have hbase_eq : Flat.Operand.eval n₁.frame (.slot a) = Flat.Operand.eval n₂.frame (.slot a) := by
      simp only [Flat.Operand.eval, of₁''.slots a ha_lt, of₂''.slots a ha_lt]; exact hmem a o hloc
    obtain ⟨s₁, s₂, hp₃', ht_eq⟩ := indexAddr_pairReaches hia hbase_eq hop
    have hp_seq : PairReaches lctx₁ lctx₂ (seqs [rb.code, icode, acode]) fst₁ fst₂ s₁ s₂ :=
      PairReaches.seqs_cons hp₁' (PairReaches.seqs_cons hp₂' (by simpa [seqs] using hp₃'))
    obtain ⟨fs₁, efs₁⟩ := (ct.ctx₁ ▸ f₁.reach : Reaches lctx₁.ctx (seqs [rb.code, icode, acode]) fst₁ _)
    obtain ⟨fs₂, efs₂⟩ := (ct.ctx₂ ▸ f₂.reach : Reaches lctx₂.ctx (seqs [rb.code, icode, acode]) fst₂ _)
    obtain ⟨fp₁, efp₁⟩ := hp_seq.reach₁; obtain ⟨fp₂, efp₂⟩ := hp_seq.reach₂
    have hs₁ := Flat.Outcome.normal.inj (exec_det efs₁ (by simp) efp₁ (by simp))
    have hs₂ := Flat.Outcome.normal.inj (exec_det efs₂ (by simp) efp₂ (by simp))
    refine ⟨s₁, s₂, hp_seq, hs₁ ▸ f₁.at_, hs₂ ▸ f₂.at_, hs₁ ▸ f₁.fresh, hs₂ ▸ f₂.fresh, ?_⟩
    intro a' o' heq; cases heq; exact ht_eq

private theorem resolvePlace_index_slice_pairReaches {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc a₁ a₂ after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ w₁ w₂ : Flat.State 64}
    {base : Core.Place} {i : Atom} {rb r : Resolved} {icode : Flat.Stmt} {iop : Flat.Operand}
    {il : LabelTree} {ctx : Check.Ctx} {bt elem : Ty} {excl : Bool} {f iv₁ iv₂ : Nat}
    {bpath₁ path₁ path₂ : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (agrees : Agrees scope ctx) (hbt : Check.placeWritable.placeTy ctx base = .ok bt)
    (hblow : resolvePlace scope base alloc = .ok (rb, a₁))
    (hil : atomLabel cells i = .ok il) (hidx_i : il.isSecret = false)
    (hilow : atomOperand scope i a₁ = .ok ((icode, iop), a₂))
    (hvi₁ : i.eval .w64 st₁.cells = some (.scalar .usize iv₁))
    (hvi₂ : i.eval .w64 st₂.cells = some (.scalar .usize iv₂))
    (hbp₁ : base.resolve .w64 st₁ = some bpath₁)
    (hloc : rb.loc = .pair f) (hty : rb.ty = .slice excl elem)
    (htail : (do let (acode, t') ← indexAddr (.slot f) iop (elem.size scope.width);
                 pure ({ code := seqs [rb.code, icode, acode], loc := .mem t' 0, ty := elem } : Resolved)) a₂ = .ok (r, after))
    (f₁ : PlaceFound run₁ scope alloc after r fst₁ w₁ path₁)
    (f₂ : PlaceFound run₂ scope alloc after r fst₂ w₂ path₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ r.code fst₁ fst₂ fst₁' fst₂' ∧
      LocAt run₁ scope fst₁' r.ty path₁ r.loc ∧ LocAt run₂ scope fst₂' r.ty path₂ r.loc ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ a' o', r.loc = .mem a' o' → fst₁'.frame.slots a' = fst₂'.frame.slots a') := by
  simp only [M.bind_ok, M.pure_ok] at htail
  obtain ⟨⟨acode, t'⟩, a₃, hia, hr_eq, hafter⟩ := htail
  subst hafter; subst hr_eq
  cases base with
  | field _ _ | index _ _ | deref _ =>
    exfalso; obtain ⟨_, hbad⟩ := resolvePlace_not_pair hblow hloc; cases hbad
  | var idx =>
    simp only [resolvePlace] at hblow
    cases hvar : scope.vars[idx]? with
    | none => simp [hvar, M.refuse_ok] at hblow
    | some v =>
      simp only [hvar] at hblow
      have hcode_skip : rb.code = .skip ∧ a₁ = alloc := by
        cases hv : v.home <;> simp only [hv, M.bind_ok, freshSlot_ok, M.pure_ok] at hblow
        · obtain ⟨hrb, _⟩ := hblow; rw [← hrb] at hloc; cases hloc
        · cases hty' : v.ty <;> simp only [hty', M.pure_ok] at hblow <;> obtain ⟨rfl, rfl⟩ := hblow <;> exact ⟨rfl, rfl⟩
        · obtain ⟨_, _, _, heq⟩ := hblow; rw [← heq.1] at hloc; cases hloc
      obtain ⟨hrb_skip, rfl⟩ := hcode_skip
      have hp₁' : PairReaches lctx₁ lctx₂ rb.code fst₁ fst₂ fst₁ fst₂ :=
        .of_leakFree (by simp [hrb_skip, stmtLeakFree]) (by simp [hrb_skip, Reaches.skip]) (by simp [hrb_skip, Reaches.skip])
      obtain ⟨n₁, n₂, hp₂', hop, of₁'', of₂''⟩ := atomOperand_public_eval ct hil hidx_i hilow hvi₁ hvi₂
      have hf_lt : f < a₁.nextSlot := by
        obtain ⟨_, fb₁⟩ := (resolvePlace_found ct.inv₁ agrees (.var idx)
          ⟨by simpa [resolvePlace, hvar] using hblow, hbt, by rwa [ct.inv₁.scopeWidth]⟩).found
        exact (fb₁.below f (by simp [hloc, locSlots])).1
      have hf_eq : fst₁.frame.slots f = fst₂.frame.slots f := by
        have hlen₁ : idx < st₁.cells.length := by
          simp only [Core.Place.resolve] at hbp₁; split at hbp₁; assumption; cases hbp₁
        have hc₁ : (cellsOf run₁ scope)[idx]? = some ⟨.slice excl elem, .pair f, v.writable⟩ := by
          have hty_eq : v.ty = .slice excl elem := by
            cases hv : v.home <;> simp only [hv, M.bind_ok, freshSlot_ok, M.pure_ok] at hblow
            · obtain ⟨hrb, _⟩ := hblow; rw [← hrb] at hty; exact hty
            · cases hty' : v.ty <;> simp only [hty', M.pure_ok] at hblow <;> (obtain ⟨hrb, _⟩ := hblow; rw [← hrb] at hty; exact hty)
            · obtain ⟨_, _, _, heq⟩ := hblow; rw [← heq.1] at hty; exact hty
          have hvc : varCell .w64 run₁.dataAddr v = ⟨v.ty, .pair f, v.writable⟩ := by
            cases hv : v.home <;> simp only [hv, hty_eq, M.bind_ok, freshSlot_ok, M.pure_ok] at hblow
            · obtain ⟨hrb, _⟩ := hblow; rw [← hrb] at hloc; cases hloc
            · obtain ⟨hrb, _⟩ := hblow; rw [← hrb] at hloc; cases hloc; simp [varCell, hv, hty_eq]
            · obtain ⟨_, _, _, heq⟩ := hblow; rw [← heq.1] at hloc; cases hloc
          rw [cellsOf, List.getElem?_append_left (by simp [(List.getElem?_eq_some_iff.1 hvar).1]),
            List.getElem?_map, hvar]; simp [hvc, hty_eq]
        have hslice₁ : ∃ arr start len, st₁.cells[idx]? = some (.slice arr start len) := by
          cases hcv : st₁.cells[idx]? with
          | none => exact absurd hlen₁ (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.1 hcv))
          | some cv =>
            cases cv with
            | slice arr start len => exact ⟨arr, start, len, rfl⟩
            | _ => have hh := ct.inv₁.cells.2 idx _ _ hc₁ hcv; simp [Sim.Holds, SliceHolds] at hh
        exact indexAddr_slice_slot_eq ct hlen₁ hslice₁ hc₁
      have hbase_eq : Flat.Operand.eval n₁.frame (.slot f) = Flat.Operand.eval n₂.frame (.slot f) := by
        simp only [Flat.Operand.eval, of₁''.slots f hf_lt, of₂''.slots f hf_lt, hf_eq]
      obtain ⟨s₁, s₂, hp₃', ht_eq⟩ := indexAddr_pairReaches hia hbase_eq hop
      have hp_seq : PairReaches lctx₁ lctx₂ (seqs [rb.code, icode, acode]) fst₁ fst₂ s₁ s₂ :=
        PairReaches.seqs_cons hp₁' (PairReaches.seqs_cons hp₂' (by simpa [seqs] using hp₃'))
      obtain ⟨fs₁, efs₁⟩ := (ct.ctx₁ ▸ f₁.reach : Reaches lctx₁.ctx (seqs [rb.code, icode, acode]) fst₁ _)
      obtain ⟨fs₂, efs₂⟩ := (ct.ctx₂ ▸ f₂.reach : Reaches lctx₂.ctx (seqs [rb.code, icode, acode]) fst₂ _)
      obtain ⟨fp₁, efp₁⟩ := hp_seq.reach₁; obtain ⟨fp₂, efp₂⟩ := hp_seq.reach₂
      have hs₁ := Flat.Outcome.normal.inj (exec_det efs₁ (by simp) efp₁ (by simp))
      have hs₂ := Flat.Outcome.normal.inj (exec_det efs₂ (by simp) efp₂ (by simp))
      refine ⟨s₁, s₂, hp_seq, hs₁ ▸ f₁.at_, hs₂ ▸ f₂.at_, hs₁ ▸ f₁.fresh, hs₂ ▸ f₂.fresh, ?_⟩
      intro a' o' heq; cases heq; exact ht_eq

private theorem resolvePlace_index_pairReaches {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {base : Core.Place} {i : Atom} {r : Resolved} {pl : PlaceLabel} {ctx : Check.Ctx} {t : Ty}
    {path₁ path₂ : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hrec : ∀ {after' r' pl' t' p₁' p₂'},
      placeLabel cells base = .ok pl' → pl'.index = false →
      resolvePlace scope base alloc = .ok (r', after') → Check.placeTy ctx base = .ok t' →
      base.resolve .w64 st₁ = some p₁' → base.resolve .w64 st₂ = some p₂' →
      ∃ fst₁' fst₂', PairReaches lctx₁ lctx₂ r'.code fst₁ fst₂ fst₁' fst₂' ∧
        LocAt run₁ scope fst₁' r'.ty p₁' r'.loc ∧ LocAt run₂ scope fst₂' r'.ty p₂' r'.loc ∧
        OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
        (∀ a o, r'.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a))
    (hpl : placeLabel cells (.index base i) = .ok pl) (hidx : pl.index = false)
    (hlow : resolvePlace scope (.index base i) alloc = .ok (r, after))
    (agrees : Agrees scope ctx) (ht : Check.placeTy ctx (.index base i) = .ok t)
    (hp₁ : (Core.Place.index base i).resolve .w64 st₁ = some path₁)
    (hp₂ : (Core.Place.index base i).resolve .w64 st₂ = some path₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ r.code fst₁ fst₂ fst₁' fst₂' ∧
      LocAt run₁ scope fst₁' r.ty path₁ r.loc ∧ LocAt run₂ scope fst₂' r.ty path₂ r.loc ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ a o, r.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a) := by
  have hp₁_sc : (Core.Place.index base i).resolve scope.width st₁ = some path₁ := by rwa [ct.inv₁.scopeWidth]
  have hp₂_sc : (Core.Place.index base i).resolve scope.width st₂ = some path₂ := by rwa [ct.inv₂.scopeWidth]
  obtain ⟨_, f₁⟩ := (resolvePlace_found ct.inv₁ agrees (.index base i) ⟨hlow, ht, hp₁_sc⟩).found
  obtain ⟨_, f₂⟩ := (resolvePlace_found ct.inv₂ agrees (.index base i) ⟨hlow, ht, hp₂_sc⟩).found
  have hview_ok : ∃ il view, atomLabel cells i = .ok il ∧
      (match base with | .var idx => viewLabel cells idx | _ => placeLabel cells base) = .ok view ∧
      il.isSecret = false ∧ view.index = false := by
    cases base with
    | var idx =>
      simp only [placeLabel, except_bind_ok] at hpl
      obtain ⟨il, hil, view, hview, htree⟩ := hpl
      cases hvt : view.tree <;> simp [hvt, LabelCheck.refuse] at htree
      have hpl_eq := Except.ok.inj htree; rw [← hpl_eq] at hidx
      have hidx' : view.index = false ∧ il.isSecret = false := by simpa [Bool.or_eq_false_iff] using hidx
      exact ⟨il, view, hil, hview, hidx'.2, hidx'.1⟩
    | field _ _ | index _ _ | deref _ =>
      dsimp only [placeLabel] at hpl; rw [except_bind_ok] at hpl; obtain ⟨il, hil, hrest⟩ := hpl
      rw [except_bind_ok] at hrest; obtain ⟨view, hview, htree⟩ := hrest
      cases hvt : view.tree <;> simp [hvt, LabelCheck.refuse] at htree
      have hpl_eq := Except.ok.inj htree; rw [← hpl_eq] at hidx
      have hidx' : view.index = false ∧ il.isSecret = false := by simpa [Bool.or_eq_false_iff] using hidx
      exact ⟨il, view, hil, hview, hidx'.2, hidx'.1⟩
  obtain ⟨il, view, hil, hview, hidx_i, hidx_v⟩ := hview_ok
  simp only [resolvePlace, M.bind_ok] at hlow
  obtain ⟨rb, a₁, hblow, ⟨icode, iop⟩, a₂, hilow, htail⟩ := hlow
  simp only [Check.placeTy, Check.placeWritable.placeTy, except_bind_ok] at ht
  obtain ⟨_, _, bt, hbt, _⟩ := ht
  simp only [Core.Place.resolve] at hp₁ hp₂
  cases hbp₁ : base.resolve .w64 st₁ with
  | none => simp [hbp₁] at hp₁
  | some bpath₁ =>
    cases hbp₂ : base.resolve .w64 st₂ with
    | none => simp [hbp₂] at hp₂
    | some bpath₂ =>
      cases hi₁ : i.evalScalar .w64 st₁.cells .usize with
      | none => simp [hbp₁, hi₁] at hp₁
      | some iv₁ =>
        cases hi₂ : i.evalScalar .w64 st₂.cells .usize with
        | none => simp [hbp₂, hi₂] at hp₂
        | some iv₂ =>
          have hvi₁ := Atom.evalScalar_eval hi₁
          have hvi₂ := Atom.evalScalar_eval hi₂
          cases hty : rb.ty <;> simp [hty] at htail
          · cases hloc : rb.loc <;> simp [hloc] at htail
            obtain ⟨bpl, hbpl, hbidx⟩ := resolvePlace_index_arr_base_label ct agrees hbt hblow hty hview hidx_v hbp₁ hi₁ hp₁
            obtain ⟨m₁, m₂, hp₁', _, _, of₁', of₂', hmem⟩ := hrec hbpl hbidx hblow hbt hbp₁ hbp₂
            exact resolvePlace_index_arr_pairReaches ct agrees hbt hblow hil hidx_i hilow hvi₁ hvi₂ hbpl hbidx hbp₁ hbp₂
              ⟨m₁, m₂, hp₁', of₁', of₂', hmem⟩ hloc hty htail f₁ f₂
          · cases hloc : rb.loc <;> simp [hloc] at htail
            exact resolvePlace_index_slice_pairReaches ct agrees hbt hblow hil hidx_i hilow hvi₁ hvi₂ hbp₁
              hloc hty htail f₁ f₂

private theorem resolvePlace_deref_pairReaches {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {base : Core.Place} {r : Resolved} {pl : PlaceLabel} {ctx : Check.Ctx} {t : Ty}
    {path₁ path₂ : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hpl : placeLabel cells (.deref base) = .ok pl)
    (hlow : resolvePlace scope (.deref base) alloc = .ok (r, after))
    (agrees : Agrees scope ctx) (ht : Check.placeTy ctx (.deref base) = .ok t)
    (hp₁ : (Core.Place.deref base).resolve .w64 st₁ = some path₁)
    (hp₂ : (Core.Place.deref base).resolve .w64 st₂ = some path₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ r.code fst₁ fst₂ fst₁' fst₂' ∧
      LocAt run₁ scope fst₁' r.ty path₁ r.loc ∧ LocAt run₂ scope fst₂' r.ty path₂ r.loc ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ a o, r.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a) := by
  have hp₁_sc : (Core.Place.deref base).resolve scope.width st₁ = some path₁ := by rwa [ct.inv₁.scopeWidth]
  have hp₂_sc : (Core.Place.deref base).resolve scope.width st₂ = some path₂ := by rwa [ct.inv₂.scopeWidth]
  obtain ⟨_, f₁⟩ := (resolvePlace_found ct.inv₁ agrees (.deref base) ⟨hlow, ht, hp₁_sc⟩).found
  obtain ⟨_, f₂⟩ := (resolvePlace_found ct.inv₂ agrees (.deref base) ⟨hlow, ht, hp₂_sc⟩).found
  cases base with
  | field _ _ | index _ _ | deref _ => simp [placeLabel, LabelCheck.refuse] at hpl
  | var idx =>
    simp only [placeLabel, except_bind_ok, refLabel] at hpl
    cases hcell : cells[idx]? with
    | none => simp [hcell, LabelCheck.refuse] at hpl
    | some cell =>
      simp only [hcell] at hpl
      by_cases href : cell.ref
      · simp only [href, ↓reduceIte, Except.ok.injEq] at hpl
        have hst_eq := ct.refAgree idx cell hcell href
        simp only [Core.Place.resolve] at hp₁ hp₂
        have hlen₁ : idx < st₁.cells.length := by rw [ct.rel.holds₁.length]; exact (List.getElem?_eq_some_iff.1 hcell).1
        have hlen₂ : idx < st₂.cells.length := by rw [ct.rel.holds₂.length]; exact (List.getElem?_eq_some_iff.1 hcell).1
        have hget₁ : st₁.get ⟨st₁.cells.length - 1 - idx, []⟩ = st₁.cells[idx]? := by
          have hlt₁ : st₁.cells.length - 1 - idx < st₁.cells.length := by omega
          simp only [Core.State.get, Core.State.cellAt, hlt₁, ↓reduceIte]
          rw [show st₁.cells.length - 1 - (st₁.cells.length - 1 - idx) = idx by omega]
          cases st₁.cells[idx]? <;> simp [Val.get]
        have hget₂ : st₂.get ⟨st₂.cells.length - 1 - idx, []⟩ = st₂.cells[idx]? := by
          have hlt₂ : st₂.cells.length - 1 - idx < st₂.cells.length := by omega
          simp only [Core.State.get, Core.State.cellAt, hlt₂, ↓reduceIte]
          rw [show st₂.cells.length - 1 - (st₂.cells.length - 1 - idx) = idx by omega]
          cases st₂.cells[idx]? <;> simp [Val.get]
        simp only [hlen₁, ↓reduceIte] at hp₁; simp only [hlen₂, ↓reduceIte] at hp₂
        rw [hget₁] at hp₁; rw [hget₂, ← hst_eq] at hp₂
        have hpeq : path₁ = path₂ := by
          cases hval : st₁.cells[idx]? <;> simp [hval] at hp₁ hp₂
          rename_i v; cases v <;> simp at hp₁ hp₂; exact hp₁.symm.trans hp₂
        subst hpeq
        simp only [resolvePlace, M.bind_ok] at hlow
        obtain ⟨rb, a₁, hblow, htail⟩ := hlow
        cases hvar : scope.vars[idx]? with
        | none => simp [resolvePlace, hvar, M.refuse_ok] at hblow
        | some v =>
          cases hv : v.home with
          | none => simp [resolvePlace, hvar, hv, M.pure_ok] at hblow; obtain ⟨rfl, rfl⟩ := hblow; simp at htail
          | slot n =>
            cases hty : v.ty with
            | ref _ target =>
              simp [resolvePlace, hvar, hv, hty, Lower.Ty.isWide, M.pure_ok] at hblow
              obtain ⟨rfl, rfl⟩ := hblow; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 htail
              refine ⟨_, _, .of_leakFree rfl (ct.ctx₁ ▸ f₁.reach) (ct.ctx₂ ▸ f₂.reach),
                f₁.at_, f₂.at_, f₁.fresh, f₂.fresh, ?_⟩
              intro a o hloc; cases hloc; exact locAt_mem_slots_eq ct f₁.at_ f₂.at_
            | unit | scalar _ | arr _ _ | struct _ _ | enum _ _ | slice _ _ | slots _ _ =>
              simp [resolvePlace, hvar, hv, hty, Lower.Ty.isWide, M.pure_ok] at hblow
              obtain ⟨rfl, rfl⟩ := hblow; simp [M.refuse_ok] at htail
          | frame off =>
            simp only [resolvePlace, hvar, hv, M.bind_ok, freshSlot_ok, M.pure_ok] at hblow
            obtain ⟨t₀, a₀, _, rfl, rfl⟩ := hblow
            cases hty : v.ty <;> simp [hty] at htail
            obtain ⟨w, a₂, hw, t', a₃, ht', rfl, rfl⟩ := by simpa [M.bind_ok, freshSlot_ok, M.pure_ok] using htail
            let m₁ := { fst₁ with frame := fst₁.frame.set t₀ (BitVec.ofNat 64 (fst₁.frame.dataAddr + off)) }
            let m₂ := { fst₂ with frame := fst₂.frame.set t₀ (BitVec.ofNat 64 (fst₂.frame.dataAddr + off)) }
            have p₁ : PairReaches lctx₁ lctx₂ (.frameAddr t₀ off) fst₁ fst₂ m₁ m₂ :=
              .of_leakFree rfl ⟨1, by simp [Flat.exec, Flat.execSimple, m₁]⟩ ⟨1, by simp [Flat.exec, Flat.execSimple, m₂]⟩
            have e₁' := Ends.seq_of_reaches p₁.reach₁ (ct.ctx₁ ▸ f₁.reach).ends
            have e₂' := Ends.seq_of_reaches p₁.reach₂ (ct.ctx₂ ▸ f₂.reach).ends
            have hm_slots : m₁.frame.slots t₀ = m₂.frame.slots t₀ := by simp [m₁, m₂, Frame.set_slots, ct.dataAddrEq]
            have p₂ := PairReaches.load_of_reaches (by simp [Flat.Operand.eval, hm_slots]) e₁'.2 e₂'.2
            refine ⟨_, _, PairReaches.seq p₁ p₂, f₁.at_, f₂.at_, f₁.fresh, f₂.fresh, ?_⟩
            intro a o hloc; cases hloc; exact locAt_mem_slots_eq ct f₁.at_ f₂.at_
      · simp [href, LabelCheck.refuse] at hpl

/-- `resolvePlace` preserves leakage traces for any place whose indices are public, and produces
equal address slots for `.mem` places. -/
public theorem resolvePlace_pairReaches {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64} {p : Core.Place}
    {r : Resolved} {pl : PlaceLabel} {ctx : Check.Ctx} {t : Ty}
    {path₁ path₂ : Path}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (hpl : placeLabel cells p = .ok pl) (hidx : pl.index = false)
    (hlow : resolvePlace scope p alloc = .ok (r, after))
    (agrees : Agrees scope ctx) (ht : Check.placeTy ctx p = .ok t)
    (hp₁ : p.resolve .w64 st₁ = some path₁) (hp₂ : p.resolve .w64 st₂ = some path₂) :
    ∃ fst₁' fst₂',
      PairReaches lctx₁ lctx₂ r.code fst₁ fst₂ fst₁' fst₂' ∧
      LocAt run₁ scope fst₁' r.ty path₁ r.loc ∧
      LocAt run₂ scope fst₂' r.ty path₂ r.loc ∧
      OnlyFresh alloc fst₁ fst₁' ∧ OnlyFresh alloc fst₂ fst₂' ∧
      (∀ a o, r.loc = .mem a o → fst₁'.frame.slots a = fst₂'.frame.slots a) := by
  have hp₁_sc : p.resolve scope.width st₁ = some path₁ := by rwa [ct.inv₁.scopeWidth]
  have hp₂_sc : p.resolve scope.width st₂ = some path₂ := by rwa [ct.inv₂.scopeWidth]
  cases p with
  | var idx => exact resolvePlace_var_pairReaches ct hlow agrees ht hp₁_sc hp₂_sc
  | field base k =>
    exact resolvePlace_field_pairReaches ct
      (fun hpl' hidx' hlow' ht' hp₁' hp₂' => resolvePlace_pairReaches ct hpl' hidx' hlow' agrees ht' hp₁' hp₂')
      hpl hidx hlow agrees ht hp₁ hp₂
  | index base i =>
    exact resolvePlace_index_pairReaches ct
      (fun hpl' hidx' hlow' ht' hp₁' hp₂' => resolvePlace_pairReaches ct hpl' hidx' hlow' agrees ht' hp₁' hp₂')
      hpl hidx hlow agrees ht hp₁ hp₂
  | deref base => exact resolvePlace_deref_pairReaches ct hpl hlow agrees ht hp₁ hp₂

private theorem emitReturn_words_mem_pairEnds {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {scope : Lower.Scope}
    {alloc mid after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    {a o count bytes : Nat} {v₁ v₂ : Val} {code : Flat.Stmt}
    {vals₁ vals₂ : List (BitVec 64)} {c₁ c₂ : Nat}
    (rdy₁ : ReturnReady run₁ scope alloc mid st₁ fst₁ (.mem a o) v₁)
    (rdy₂ : ReturnReady run₂ scope alloc mid st₂ fst₂ (.mem a o) v₂)
    (hres : scope.result = .words count bytes)
    (hlow : emitReturn scope (.mem a o) mid = .ok (code, after))
    (hag : fst₁.frame.slots a = fst₂.frame.slots a) (hlt : a < mid.nextSlot)
    (he₁ : Ends lctx₁.ctx code fst₁ (.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ }))
    (he₂ : Ends lctx₂.ctx code fst₂ (.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ })) :
    PairEnds lctx₁ lctx₂ code fst₁ fst₂
      (.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ })
      (.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ }) := by
  have hne₁ : (Flat.Outcome.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ } : Flat.Outcome 64) ≠ .outOfFuel := by simp
  have hns₁ : (Flat.Outcome.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ } : Flat.Outcome 64) ≠ .stuck := by simp
  have hne₂ : (Flat.Outcome.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ } : Flat.Outcome 64) ≠ .outOfFuel := by simp
  have hns₂ : (Flat.Outcome.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ } : Flat.Outcome 64) ≠ .stuck := by simp
  simp only [emitReturn, hres, M.bind_ok, freshSlot_ok] at hlow
  obtain ⟨r₁, a₁, hfst₁, first, a₂, hbtw₁, htail⟩ := hlow
  obtain ⟨rfl, rfl⟩ := hfst₁
  rw [rdy₁.inv.scopeWidth, Core.Width.bytes] at hbtw₁ htail
  obtain ⟨bytes₁, enc₁, fits₁, read₁, _⟩ := rdy₁.holds
  obtain ⟨bytes₂, enc₂, fits₂, read₂, _⟩ := rdy₂.holds
  have len₁ := Ty.encodeIn_length .w64 _ _ v₁ bytes₁ enc₁
  have len₂ := Ty.encodeIn_length .w64 _ _ v₂ bytes₂ enc₂
  obtain ⟨_, shape⟩ := ofTy_ok (rdy₁.inv.scopeWidth ▸ rdy₁.cls)
  have hwb8 : Core.Width.bytes .w64 = 8 := rfl
  have hbytes_pos : 0 < bytes ∧ bytes ≤ 16 ∧ bytes = scope.resultTy.size .w64 := by
    rcases shape with ⟨h, _⟩ | ⟨h, pos, le⟩ | ⟨h, pos, le⟩ | ⟨h, _⟩ <;> rw [h] at hres <;> cases hres
    · rw [hwb8] at le; exact ⟨pos, by omega, rfl⟩
    · rw [hwb8] at pos le; exact ⟨by omega, le, rfl⟩
  obtain ⟨bpos, ble, hsz_eq⟩ := hbytes_pos
  have wrok₁ : WordReadOk { mid with nextSlot := mid.nextSlot + 1 } fst₁ (min bytes 8) a o mid.nextSlot :=
    { bits := .inr rfl, srcBelow := Nat.lt_succ_of_lt hlt
      dstBelow := Nat.lt_succ_self _, apart := Nat.ne_of_gt hlt
      small := by simp [Nat.min_le_right]
      fits := by rw [len₁, ← hsz_eq] at fits₁; exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left bytes 8) _) (fits₁ bpos)
      readable := by have := read₁; rw [len₁, ← hsz_eq] at this; exact readable_within this (start := 0) (by rw [Nat.zero_add]; exact Nat.min_le_left bytes 8) }
  have wrok₂ : WordReadOk { mid with nextSlot := mid.nextSlot + 1 } fst₂ (min bytes 8) a o mid.nextSlot :=
    { bits := .inr rfl, srcBelow := Nat.lt_succ_of_lt hlt
      dstBelow := Nat.lt_succ_self _, apart := Nat.ne_of_gt hlt
      small := by simp [Nat.min_le_right]
      fits := by rw [len₂, ← hsz_eq] at fits₂; exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left bytes 8) _) (fits₂ bpos)
      readable := by have := read₂; rw [len₂, ← hsz_eq] at this; exact readable_within this (start := 0) (by rw [Nat.zero_add]; exact Nat.min_le_left bytes 8) }
  obtain ⟨m₁, r₁', of₁'⟩ := bytesToWord_reaches (w := 64) (ctx := lctx₁.ctx) hbtw₁ wrok₁
  obtain ⟨m₂, r₂', of₂'⟩ := bytesToWord_reaches (w := 64) (ctx := lctx₂.ctx) hbtw₁ wrok₂
  have p₁ := bytesToWord_pairReaches hbtw₁ (Nat.lt_succ_of_lt hlt) (Nat.ne_of_gt hlt).symm hag r₁' r₂'
  by_cases hc1 : count = 1
  · simp only [hc1, ↓reduceIte] at htail
    by_cases h32 : isWord32 scope.resultTy
    · simp only [h32, Bool.and_true] at htail
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 htail
      exact PairEnds.seq_normal p₁ (.of_leakFree (by simp [stmtLeakFree, sext32, Flat.BinOp.isVarLatency])
        hne₁ hns₁ hne₂ hns₂ (Ends.seq_of_reaches p₁.reach₁ he₁).2 (Ends.seq_of_reaches p₁.reach₂ he₂).2)
    · simp only [h32, Bool.and_false, Bool.false_eq_true, ↓reduceIte, M.pure_ok] at htail
      obtain ⟨rfl, rfl⟩ := htail
      exact PairEnds.seq_normal p₁ (.of_leakFree rfl hne₁ hns₁ hne₂ hns₂
        (Ends.seq_of_reaches p₁.reach₁ he₁).2 (Ends.seq_of_reaches p₁.reach₂ he₂).2)
  · simp only [hc1, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok] at htail
    obtain ⟨r₂, a₃, ha₃, second, a₄, hbtw₂, rfl, rfl⟩ := htail
    have e₁' := Ends.seq_of_reaches p₁.reach₁ he₁
    have e₂' := Ends.seq_of_reaches p₁.reach₂ he₂
    have ha₂_eq : a₂.nextSlot = mid.nextSlot + 2 := by
      have hbtw' := hbtw₁
      simp only [bytesToWord, freshSlot, M.bind_ok, M.pure_ok] at hbtw'
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, rfl⟩ := hbtw'
      rfl
    have ha₃_eq : a₃.nextSlot = a₂.nextSlot + 1 := by rw [ha₃.2]
    have hlt_a₂ : mid.nextSlot < a₂.nextSlot := by omega
    have ha_lt_a₃ : a < a₃.nextSlot := by omega
    have ha₂_ne : a ≠ a₂.nextSlot := by omega
    have hs₁_a : m₁.frame.slots a = fst₁.frame.slots a := by
      rw [of₁'.slots a (Nat.lt_succ_of_lt hlt), Frame.set_slots, if_neg (Nat.ne_of_lt hlt)]
    have hs₂_a : m₂.frame.slots a = fst₂.frame.slots a := by
      rw [of₂'.slots a (Nat.lt_succ_of_lt hlt), Frame.set_slots, if_neg (Nat.ne_of_lt hlt)]
    have hag' : m₁.frame.slots a = m₂.frame.slots a := by rw [hs₁_a, hs₂_a]; exact hag
    have h8_lt : 8 < bytes := by
      rcases shape with ⟨h, _⟩ | ⟨h, pos, _⟩ | ⟨h, pos, _⟩ | ⟨h, _⟩ <;> rw [h] at hres <;> cases hres
      · exact absurd rfl hc1
      · rw [hwb8] at pos; exact pos
    have wrok₁' : WordReadOk a₃ m₁ (bytes - 8) a (o + 8) a₂.nextSlot :=
      { bits := .inr rfl, srcBelow := ha_lt_a₃, dstBelow := by rw [ha₃_eq]; omega, apart := ha₂_ne.symm
        small := by omega
        fits := by
          rw [hs₁_a]; have hfit := fits₁ (by rw [len₁, ← hsz_eq]; exact bpos); rw [len₁, ← hsz_eq] at hfit
          have hadd : (fst₁.frame.slots a).toNat + (o + 8) + (bytes - 8) = (fst₁.frame.slots a).toNat + o + bytes := by omega
          rw [hadd]; simpa [Width.w64] using hfit
        readable := by
          rw [hs₁_a, of₁'.mem, ← Nat.add_assoc]; have := read₁; rw [len₁, ← hsz_eq] at this
          exact readable_within this (start := 8) (len := bytes - 8) (by have := h8_lt; omega) }
    have wrok₂' : WordReadOk a₃ m₂ (bytes - 8) a (o + 8) a₂.nextSlot :=
      { bits := .inr rfl, srcBelow := ha_lt_a₃, dstBelow := by rw [ha₃_eq]; omega, apart := ha₂_ne.symm
        small := by omega
        fits := by
          rw [hs₂_a]; have hfit := fits₂ (by rw [len₂, ← hsz_eq]; exact bpos); rw [len₂, ← hsz_eq] at hfit
          have hadd : (fst₂.frame.slots a).toNat + (o + 8) + (bytes - 8) = (fst₂.frame.slots a).toNat + o + bytes := by omega
          rw [hadd]; simpa [Width.w64] using hfit
        readable := by
          rw [hs₂_a, of₂'.mem, ← Nat.add_assoc]; have := read₂; rw [len₂, ← hsz_eq] at this
          exact readable_within this (start := 8) (len := bytes - 8) (by have := h8_lt; omega) }
    rw [ha₃.1] at hbtw₂
    obtain ⟨m₁', r₁'', _⟩ := bytesToWord_reaches (w := 64) (ctx := lctx₁.ctx) hbtw₂ wrok₁'
    obtain ⟨m₂', r₂'', _⟩ := bytesToWord_reaches (w := 64) (ctx := lctx₂.ctx) hbtw₂ wrok₂'
    have p₂ := bytesToWord_pairReaches hbtw₂ ha_lt_a₃ ha₂_ne hag' r₁'' r₂''
    exact PairEnds.seq_normal p₁ (PairEnds.seq_normal p₂ (.of_leakFree rfl hne₁ hns₁ hne₂ hns₂
      (Ends.seq_of_reaches p₂.reach₁ e₁').2 (Ends.seq_of_reaches p₂.reach₂ e₂').2))

private theorem emitReturn_hidden_mem_pairEnds {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc mid after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ fst₁' fst₂' : Flat.State 64}
    {a o n : Nat} {v₁ v₂ : Val} {code : Flat.Stmt}
    {vals₁ vals₂ : List (BitVec 64)} {c₁ c₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (rdy₁ : ReturnReady run₁ scope alloc mid st₁ fst₁ (.mem a o) v₁)
    (rdy₂ : ReturnReady run₂ scope alloc mid st₂ fst₂ (.mem a o) v₂)
    (hres : scope.result = .hidden n)
    (hlow : emitReturn scope (.mem a o) mid = .ok (code, after))
    (hag : fst₁.frame.slots a = fst₂.frame.slots a) (hlt : a < mid.nextSlot)
    (he₁ : Ends lctx₁.ctx code fst₁ (.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ }))
    (he₂ : Ends lctx₂.ctx code fst₂ (.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ })) :
    PairEnds lctx₁ lctx₂ code fst₁ fst₂
      (.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ })
      (.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ }) := by
  have hne₁ : (Flat.Outcome.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ } : Flat.Outcome 64) ≠ .outOfFuel := by simp
  have hns₁ : (Flat.Outcome.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ } : Flat.Outcome 64) ≠ .stuck := by simp
  have hne₂ : (Flat.Outcome.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ } : Flat.Outcome 64) ≠ .outOfFuel := by simp
  have hns₂ : (Flat.Outcome.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ } : Flat.Outcome 64) ≠ .stuck := by simp
  simp only [emitReturn, hres, M.bind_ok, M.pure_ok] at hlow
  obtain ⟨c, a₁, hcopy, rfl, rfl⟩ := hlow
  simp only [copy] at hcopy
  obtain ⟨_, shape⟩ := ofTy_ok (rdy₁.inv.scopeWidth ▸ rdy₁.cls)
  have hn_eq : n = scope.resultTy.size .w64 ∧ 0 < scope.resultTy.size .w64 := by
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, pos⟩ <;> rw [h] at hres <;> cases hres
    have hwb8 : Core.Width.bytes .w64 = 8 := rfl; rw [hwb8] at pos; exact ⟨rfl, by omega⟩
  obtain ⟨rfl, pos⟩ := hn_eq
  have hs_mem : scope.hiddenSlot ∈ hiddenSlots scope := by simp [hiddenSlots, hres]
  have hhidden_eq : fst₁.frame.slots scope.hiddenSlot = fst₂.frame.slots scope.hiddenSlot := by
    rw [rdy₁.inv.hidden _ hs_mem, rdy₂.inv.hidden _ hs_mem, ct.hiddenEq]
  have hhidden_below : scope.hiddenSlot < mid.nextSlot :=
    Nat.lt_of_lt_of_le (rdy₁.inv.allocated.hidden _ hs_mem) rdy₁.below
  obtain ⟨bytes₁, enc₁, fits₁, read₁, _⟩ := rdy₁.holds
  obtain ⟨bytes₂, enc₂, fits₂, read₂, _⟩ := rdy₂.holds
  have len₁ := Ty.encodeIn_length .w64 _ _ v₁ bytes₁ enc₁
  have len₂ := Ty.encodeIn_length .w64 _ _ v₂ bytes₂ enc₂
  have ⟨hfit₁, hw₁, _, _⟩ := rdy₁.inv.hiddenBuf (scope.resultTy.size .w64) hres
  have ⟨hfit₂, hw₂, _, _⟩ := rdy₂.inv.hiddenBuf (scope.resultTy.size .w64) hres
  have hs₁ : (fst₁.frame.slots scope.hiddenSlot).toNat = run₁.hidden := by
    have hlt_h : run₁.hidden < 2 ^ 64 := by have : 2 ^ Width.w64.bits = 2 ^ 64 := rfl; omega
    rw [rdy₁.inv.hidden _ hs_mem]; simp [Width.w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [Width.w64] using hlt_h)]
  have hs₂ : (fst₂.frame.slots scope.hiddenSlot).toNat = run₂.hidden := by
    have hlt_h : run₂.hidden < 2 ^ 64 := by have : 2 ^ Width.w64.bits = 2 ^ 64 := rfl; omega
    rw [rdy₂.inv.hidden _ hs_mem]; simp [Width.w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [Width.w64] using hlt_h)]
  have hha₁ := rdy₁.hiddenApart a o rfl hres pos
  have hha₂ := rdy₂.hiddenApart a o rfl hres pos
  let copy₁ : ByteCopy := ⟨(fst₁.frame.slots a).toNat + o, run₁.hidden, scope.resultTy.size .w64, fst₁.mem⟩
  let copy₂ : ByteCopy := ⟨(fst₂.frame.slots a).toNat + o, run₂.hidden, scope.resultTy.size .w64, fst₂.mem⟩
  have cb₁ : CopySlots.Ready mid fst₁ ⟨a, o, scope.hiddenSlot, 0⟩ copy₁ :=
    { bits := .inr rfl, srcBelow := hlt, dstBelow := hhidden_below
      ok := ⟨by have := fits₁ (len₁ ▸ pos); rwa [len₁] at this, hfit₁,
        by dsimp only [copy₁]; rw [← len₁]; exact read₁, hw₁, by rcases hha₁ with h | h; exact .inl h; exact .inr (.inl h)⟩
      mem := rfl, srcAt := rfl, dstAt := hs₁ }
  have cb₂ : CopySlots.Ready mid fst₂ ⟨a, o, scope.hiddenSlot, 0⟩ copy₂ :=
    { bits := .inr rfl, srcBelow := hlt, dstBelow := hhidden_below
      ok := ⟨by have := fits₂ (len₂ ▸ pos); rwa [len₂] at this, hfit₂,
        by dsimp only [copy₂]; rw [← len₂]; exact read₂, hw₂, by rcases hha₂ with h | h; exact .inl h; exact .inr (.inl h)⟩
      mem := rfl, srcAt := rfl, dstAt := hs₂ }
  have hcopy' : copyBytes 8 copy₁.size a o scope.hiddenSlot 0 mid = .ok (c, a₁) := by
    simpa [copy₁, rdy₁.inv.scopeWidth, show Core.Width.bytes .w64 = 8 from rfl] using hcopy
  obtain ⟨m₁, m₂, _, _, _, _, p₁, _, _⟩ :=
    copyBytes_pairReaches (lctx₁ := lctx₁) (lctx₂ := lctx₂) (alloc := mid) (after := a₁)
      (slots := ⟨a, o, scope.hiddenSlot, 0⟩) (copy₁ := copy₁) (copy₂ := copy₂)
      rfl hcopy' cb₁ cb₂ hag hhidden_eq
  exact PairEnds.seq_normal p₁ (.of_leakFree rfl hne₁ hns₁ hne₂ hns₂
    (Ends.seq_of_reaches p₁.reach₁ he₁).2 (Ends.seq_of_reaches p₁.reach₂ he₂).2)

/-- `emitReturn` preserves leakage traces when `src` is a public or secret value at matching
memory address slots. -/
public theorem emitReturn_pairEnds {run₁ run₂ : Lower.Sim.Run .w64}
    {lctx₁ lctx₂ : Flat.LeakCtx 64} {cells : List LabelCheck.Cell} {scope : Lower.Scope}
    {alloc mid after : Alloc} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {src : Src} {v₁ v₂ : Val} {code : Flat.Stmt}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (rdy₁ : ReturnReady run₁ scope alloc mid st₁ fst₁ src v₁)
    (rdy₂ : ReturnReady run₂ scope alloc mid st₂ fst₂ src v₂)
    (hlow : emitReturn scope src mid = .ok (code, after))
    (hmem : ∀ a o, src = .mem a o → fst₁.frame.slots a = fst₂.frame.slots a ∧ a < mid.nextSlot) :
    ∃ vals₁ vals₂ fst₁' fst₂' charged₁ charged₂,
      charged₁ ≤ after.work ∧ charged₂ ≤ after.work ∧
      fst₁'.cost = fst₁.cost ∧ fst₂'.cost = fst₂.cost ∧
      PairEnds lctx₁ lctx₂ code fst₁ fst₂
        (.ret vals₁ { fst₁' with cost := fst₁'.cost + charged₁ })
        (.ret vals₂ { fst₂' with cost := fst₂'.cost + charged₂ }) ∧
      Returns run₁ scope v₁ vals₁ fst₁'.mem ∧ Returns run₂ scope v₂ vals₂ fst₂'.mem ∧
      Inv run₁ scope alloc st₁ fst₁' ∧ Inv run₂ scope alloc st₂ fst₂' := by
  obtain ⟨vals₁, fst₁', c₁, hc₁, hcost₁, e₁, ret₁, inv₁'⟩ := emitReturn_ends rdy₁ hlow
  obtain ⟨vals₂, fst₂', c₂, hc₂, hcost₂, e₂, ret₂, inv₂'⟩ := emitReturn_ends rdy₂ hlow
  refine ⟨vals₁, vals₂, fst₁', fst₂', c₁, c₂, hc₁, hc₂, hcost₁, hcost₂, ?_, ret₁, ret₂, inv₁', inv₂'⟩
  have he₁ := ct.ctx₁ ▸ e₁
  have he₂ := ct.ctx₂ ▸ e₂
  have hne₁ : (Flat.Outcome.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ } : Flat.Outcome 64) ≠ .outOfFuel := by simp
  have hns₁ : (Flat.Outcome.ret vals₁ { fst₁' with cost := fst₁'.cost + c₁ } : Flat.Outcome 64) ≠ .stuck := by simp
  have hne₂ : (Flat.Outcome.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ } : Flat.Outcome 64) ≠ .outOfFuel := by simp
  have hns₂ : (Flat.Outcome.ret vals₂ { fst₂' with cost := fst₂'.cost + c₂ } : Flat.Outcome 64) ≠ .stuck := by simp
  cases hres : scope.result with
  | none =>
    simp only [emitReturn, hres, M.pure_ok] at hlow; obtain ⟨rfl, rfl⟩ := hlow
    exact .of_leakFree rfl hne₁ hns₁ hne₂ hns₂ he₁.2 he₂.2
  | words count bytes =>
    cases src with
    | none | pair _ | wide _ _ =>
      simp only [emitReturn, hres, M.pure_ok, M.refuse_ok] at hlow
      all_goals try (obtain ⟨rfl, rfl⟩ := hlow; exact .of_leakFree rfl hne₁ hns₁ hne₂ hns₂ he₁.2 he₂.2)
    | word op =>
      simp only [emitReturn, hres] at hlow
      by_cases h32 : scope.width.bits = 64 && isWord32 scope.resultTy
      · simp only [h32, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok] at hlow
        obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := hlow
        exact .of_leakFree (by simp [stmtLeakFree, sext32, Flat.BinOp.isVarLatency])
          hne₁ hns₁ hne₂ hns₂ he₁.2 he₂.2
      · simp only [h32, Bool.false_eq_true, ↓reduceIte, M.pure_ok] at hlow
        obtain ⟨rfl, rfl⟩ := hlow
        exact .of_leakFree rfl hne₁ hns₁ hne₂ hns₂ he₁.2 he₂.2
    | mem a o =>
      obtain ⟨hag, hlt⟩ := hmem a o rfl
      exact emitReturn_words_mem_pairEnds rdy₁ rdy₂ hres hlow hag hlt he₁ he₂
  | hidden n =>
    cases src with
    | mem a o =>
      obtain ⟨hag, hlt⟩ := hmem a o rfl
      exact emitReturn_hidden_mem_pairEnds ct rdy₁ rdy₂ hres hlow hag hlt he₁ he₂
    | _ => simp [emitReturn, hres, M.refuse_ok] at hlow
