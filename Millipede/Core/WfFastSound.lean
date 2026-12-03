module

public import Millipede.Core.WfFast
public import Millipede.Core.Program

@[expose] public section

/-!
# The fast checker implies the checker

A fast state stands for a checker state, the list of its binders in which a binder is writable when
its write depth is at least the current block's depth. `Exp.chk_sound` says that when `Exp.chk`
accepts a term from a fast state, `Exp.check` accepts it from the state it stands for and ends in
the state that the result stands for, and that the term changed nothing but the `moved` flags of
the first `d` binders. It needs every binder of the state to be writable at most in the current
block, and every callee at the term's call sites to pass the checker.

`Fn.wf_of_chk`, `FnRef.wf_of_chk`, `Exp.wf_of_chk` and `Program.wf_of_chk` state the consequence
for a function, a term and a program, with the callees' facts as the hypothesis `Sites.All Site.Ok`.

## Theorem map

The headline theorem is `Exp.chk_sound`. Each of its cases combines the lemmas of the earlier
sections, which say that one operation of the fast checker matches the checker's operation on
the state it stands for: entering a block by `enter_abs`, leaving one by `fExit_spec` and
`exit_fr`, a join by `eq_of_topEq`, and a continuation under a new binder
by `scope`. `Exp.checkBody_of_chkBody` applies it to a function body, and `Exp.wf_of_chk`,
`Fn.wf_of_chk`, `FnRef.wf_of_chk` and `Program.wf_of_chk` state the result for a term, a
function and a program.
-/

namespace Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs}

/-! ## The states that fast states stand for -/

/-- The `BS` states that a fast state stands for in a block at depth `cur`. -/
abbrev absL (cur : Nat) (st : List FB) : List BS := st.map (FB.abs cur)

/-- No binder may be written in a block deeper than `cur`. -/
def FInv (cur : Nat) (st : List FB) : Prop := ∀ b ∈ st, b.writeDepth ≤ cur

@[simp] theorem FB.abs_done (cur : Nat) (b : FB) : (b.abs cur).done = b.done := rfl

@[simp] theorem FB.abs_fresh (cur : Nat) (m : Mode) (lin : Bool) :
    (FB.fresh cur m lin).abs cur = BS.fresh m lin := by
  simp [FB.fresh, FB.abs, BS.fresh]

theorem FB.abs_access (cur : Nat) (b : FB) (p : List Sel) (a : Acc) :
    (b.access cur p a).map (FB.abs cur) = (b.abs cur).access p a := by
  cases a <;> simp only [FB.access, BS.access] <;> grind [FB.abs]


/-! ## Lists -/

theorem ctxAccess_eq : ∀ (st : List BS) (k : Nat) (p : List Sel) (a : Acc),
    ctxAccess st k p a = st[k]?.bind fun b => (b.access p a).map fun b' => st.set k b'
  | [], _, _, _ => rfl
  | b :: bs, 0, p, a => by simp [ctxAccess]
  | b :: bs, k + 1, p, a => by
    simp only [ctxAccess, ctxAccess_eq bs k p a, List.getElem?_cons_succ]
    cases bs[k]? <;> simp [Option.map_map, Function.comp_def]

theorem addLoan_eq : ∀ (st : List BS) (k : Nat) (l : Loan),
    addLoan st k l = st.modify k fun b => { b with loans := l :: b.loans }
  | [], _, _ => by simp [addLoan]
  | b :: bs, 0, l => rfl
  | b :: bs, k + 1, l => by simp [addLoan, addLoan_eq bs k l]

theorem List.set_self_of {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    l.set k x = l := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hk

theorem List.modify_append' {α : Type} (l₁ l₂ : List α) (k : Nat) (f : α → α) :
    (l₁ ++ l₂).modify k f =
      if k < l₁.length then l₁.modify k f ++ l₂ else l₁ ++ l₂.modify (k - l₁.length) f := by
  by_cases hk : k < l₁.length <;> simp only [hk, ↓reduceIte] <;> apply List.ext_getElem? <;>
    intro i <;> simp only [List.getElem?_modify, List.getElem?_append, List.length_modify] <;>
    by_cases hi : i < l₁.length <;> simp only [hi, ↓reduceIte] <;> grind

theorem absL_modify (cur : Nat) (l : List FB) (k : Nat) (f : FB → FB) (g : BS → BS)
    (h : ∀ x, (f x).abs cur = g (x.abs cur)) : absL cur (l.modify k f) = (absL cur l).modify k g := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_map, List.getElem?_modify]
  cases l[i]? <;> simp; split <;> simp [h]


/-! ## Frames

`Fr d a b` says that `b` is `a` with the `moved` flags of its first `d` binders possibly changed
and nothing else changed. `MovEq d a b` says that the two states have the same length and the
same `moved` flags beyond the first `d` binders. -/

/-- `b` is `a` with only `moved` flags changed. -/
def MovOnly : List FB → List FB → Prop
  | [], [] => True
  | x :: a, y :: b => y = { x with moved := y.moved } ∧ MovOnly a b
  | _, _ => False

/-- `b` is `a` with only the `moved` flags of its first `d` binders changed. -/
def Fr (d : Nat) (a b : List FB) : Prop := MovOnly a b ∧ b.drop d = a.drop d

/-- `a` and `b` have the same length and the same `moved` flags beyond the first `d` binders. -/
def MovEq (d : Nat) (a b : List FB) : Prop :=
  b.length = a.length ∧ (b.drop d).map FB.moved = (a.drop d).map FB.moved

theorem FB.with_moved (x : FB) : x = { x with moved := x.moved } := rfl

theorem MovOnly.refl : ∀ a : List FB, MovOnly a a
  | [] => trivial
  | _x :: a => ⟨rfl, MovOnly.refl a⟩

theorem MovOnly.trans : ∀ {a b c : List FB}, MovOnly a b → MovOnly b c → MovOnly a c
  | [], [], [], _, _ => trivial
  | x :: a, y :: b, z :: c, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩ => ⟨by rw [h₃, h₁], h₂.trans h₄⟩

theorem MovOnly.length : ∀ {a b : List FB}, MovOnly a b → b.length = a.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [h.length]

theorem MovOnly.views : ∀ {a b : List FB}, MovOnly a b → b.map FB.view = a.map FB.view
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h₁, h₂⟩ => by rw [List.map_cons, List.map_cons, h₂.views, h₁]

theorem MovOnly.inv {cur : Nat} : ∀ {a b : List FB}, MovOnly a b → FInv cur a → FInv cur b
  | [], [], _, h => h
  | x :: _, _ :: _, ⟨h₁, h₂⟩, h => by
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · rw [h₁]; exact h x (List.mem_cons_self ..)
    · exact h₂.inv (fun w hw => h w (List.mem_cons_of_mem _ hw)) z hz

theorem MovOnly.drop : ∀ (d : Nat) {a b : List FB}, MovOnly a b → MovOnly (a.drop d) (b.drop d)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | d + 1, _ :: _, _ :: _, ⟨_, h⟩ => MovOnly.drop d h

theorem Fr.refl (d : Nat) (a : List FB) : Fr d a a := ⟨MovOnly.refl a, rfl⟩

theorem Fr.of_eq {d : Nat} {a b : List FB} (h : a = b) : Fr d a b := h ▸ Fr.refl d a

theorem Fr.mono {d d' : Nat} {a b : List FB} (h : Fr d a b) (hd : d ≤ d') : Fr d' a b := by
  refine ⟨h.1, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have := congrArg (List.drop k) h.2
  simpa [List.drop_drop, Nat.add_comm] using this

theorem Fr.trans {d e : Nat} {a b c : List FB} (h₁ : Fr d a b) (h₂ : Fr e b c) :
    Fr (max d e) a c :=
  ⟨h₁.1.trans h₂.1, ((h₂.mono (Nat.le_max_right d e)).2).trans (h₁.mono (Nat.le_max_left d e)).2⟩

theorem Fr.cons {d : Nat} {x y : FB} {a b : List FB} (hy : y = { x with moved := y.moved })
    (h : Fr d a b) : Fr (d + 1) (x :: a) (y :: b) := ⟨⟨hy, h.1⟩, h.2⟩

theorem Fr.tail {d : Nat} {x y : FB} {a b : List FB} (h : Fr d (x :: a) (y :: b)) :
    Fr (d - 1) a b := by
  refine ⟨h.1.2, ?_⟩
  cases d with
  | zero => exact (List.cons.inj h.2).2
  | succ d => simpa using h.2

/-- Two states that change the same state only in the first `d` binders, and agree there, are
equal. -/
theorem Fr.eq_of_take {d : Nat} {s a b : List FB} (ha : Fr d s a) (hb : Fr d s b)
    (h : a.take d = b.take d) : a = b := by
  rw [← List.take_append_drop d a, ← List.take_append_drop d b, h, ha.2, hb.2]

theorem Fr.movEq {d : Nat} {a b : List FB} (h : Fr d a b) : MovEq d a b :=
  ⟨h.1.length, by rw [h.2]⟩

theorem MovEq.mono {d d' : Nat} {a b : List FB} (h : MovEq d a b) (hd : d ≤ d') :
    MovEq d' a b := by
  refine ⟨h.1, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have := congrArg (List.drop k) h.2
  simpa [← List.map_drop, List.drop_drop, Nat.add_comm] using this

theorem MovEq.trans {d e : Nat} {a b c : List FB} (h₁ : MovEq d a b) (h₂ : MovEq e b c) :
    MovEq (max d e) a c :=
  ⟨h₂.1.trans h₁.1,
    ((h₂.mono (Nat.le_max_right d e)).2).trans (h₁.mono (Nat.le_max_left d e)).2⟩

/-! ## Blocks and loops -/

theorem FInv.mono {cur cur' : Nat} {st : List FB} (h : FInv cur st) (hc : cur ≤ cur') :
    FInv cur' st := fun b hb => Nat.le_trans (h b hb) hc

theorem FInv.cons {cur : Nat} {st : List FB} {b : FB} (hb : b.writeDepth ≤ cur) (h : FInv cur st) :
    FInv cur (b :: st) := by
  intro z hz
  simp only [List.mem_cons] at hz
  rcases hz with rfl | hz
  · exact hb
  · exact h z hz

theorem FInv.tail {cur : Nat} {st : List FB} {b : FB} (h : FInv cur (b :: st)) : FInv cur st :=
  fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- Entering a block is incrementing the depth. -/
theorem enter_abs {cur : Nat} {st : List FB} (h : FInv cur st) :
    absL (cur + 1) st = enterBlock (absL cur st) := by
  simp only [enterBlock, List.map_map]
  apply List.map_congr_left
  intro b hb
  have := h b hb
  simp only [Function.comp, FB.abs]
  congr 1
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right; omega

theorem carryIn_get (xs : List Nat) : ∀ (n : Nat) (st : List BS) (i : Nat),
    (carryIn xs n st)[i]? = st[i]?.map (fun b => { b with writable := b.writable && xs.contains (n + i) })
  | _, [], _ => rfl
  | n, b :: bs, 0 => by simp [carryIn]
  | n, b :: bs, i + 1 => by
    simp [carryIn, carryIn_get xs (n + 1) bs i, Nat.add_assoc, Nat.add_comm 1 i]

theorem carryOut_get (xs : List Nat) : ∀ (n : Nat) (st : List BS) (i : Nat),
    (carryOut xs n st)[i]? = st[i]?.map fun b =>
      { b with writable := b.writable && xs.contains (n + i), moved := b.moved || (xs.contains (n + i) && b.lin) }
  | _, [], _ => rfl
  | n, b :: bs, 0 => by simp [carryOut]
  | n, b :: bs, i + 1 => by
    simp [carryOut, carryOut_get xs (n + 1) bs i, Nat.add_assoc, Nat.add_comm 1 i]


/-! ## Random-access states -/

/-- The binders of a tree in preorder. -/
def Tr.toList : Tr → List FB
  | .leaf x => [x]
  | .node x l r => x :: (l.toList ++ r.toList)

/-- A tree of `w` binders is complete. -/
def Tr.Wf : Tr → Nat → Prop
  | .leaf _, w => w = 1
  | .node _ l r, w => ∃ h, w = 2 * h + 1 ∧ l.Wf h ∧ r.Wf h

/-- The binders of a state, the innermost first. -/
def St.toList : St → List FB
  | [] => []
  | (_, t) :: ts => t.toList ++ St.toList ts

/-- Every tree of a state is complete with its number of binders. -/
def St.Wf : St → Prop
  | [] => True
  | (w, t) :: ts => t.Wf w ∧ St.Wf ts

theorem Tr.length_toList : ∀ {t : Tr} {w : Nat}, t.Wf w → t.toList.length = w
  | .leaf _, _, h => by simp only [Tr.Wf] at h; simp [Tr.toList, h]
  | .node _ l r, _, ⟨h, hw, hl, hr⟩ => by
    simp only [Tr.toList, List.length_cons, List.length_append, Tr.length_toList hl,
      Tr.length_toList hr, hw]
    omega

theorem Tr.get_eq : ∀ {t : Tr} {w : Nat} (k : Nat), t.Wf w → t.get w k = t.toList[k]?
  | .leaf _, _, 0, _ => rfl
  | .leaf _, _, _ + 1, _ => rfl
  | .node _ _ _, _, 0, _ => rfl
  | .node _ l r, _, k + 1, ⟨h, hw, hl, hr⟩ => by
    subst hw
    have e : (2 * h + 1) / 2 = h := by omega
    have hlen := Tr.length_toList hl
    simp only [Tr.get, e, Tr.toList, List.getElem?_cons_succ]
    split
    · rw [Tr.get_eq k hl, List.getElem?_append_left (by omega)]
    · rw [Tr.get_eq _ hr, List.getElem?_append_right (by omega), hlen]

theorem Tr.modify_eq : ∀ {t : Tr} {w : Nat} (k : Nat) (f : FB → FB), t.Wf w →
    (t.modify w k f).toList = t.toList.modify k f ∧ (t.modify w k f).Wf w
  | .leaf _, _, 0, _, h => ⟨rfl, h⟩
  | .leaf _, _, _ + 1, _, h => ⟨by simp [Tr.modify, Tr.toList], h⟩
  | .node _ _ _, _, 0, _, h => ⟨rfl, h⟩
  | .node x l r, _, k + 1, f, ⟨h, hw, hl, hr⟩ => by
    subst hw
    have e : (2 * h + 1) / 2 = h := by omega
    have hlen := Tr.length_toList hl
    simp only [Tr.modify, e]
    split
    · obtain ⟨h₁, h₂⟩ := Tr.modify_eq k f hl
      refine ⟨?_, ⟨h, rfl, h₂, hr⟩⟩
      simp only [Tr.toList, h₁, List.modify_succ_cons, List.modify_append', hlen]
      rw [ite_eq_left ‹_›]
    · obtain ⟨h₁, h₂⟩ := Tr.modify_eq (k - h) f hr
      refine ⟨?_, ⟨h, rfl, hl, h₂⟩⟩
      simp only [Tr.toList, h₁, List.modify_succ_cons, List.modify_append', hlen]
      rw [ite_eq_right ‹_›]

theorem Tr.all_eq (p : FB → Bool) : ∀ t : Tr, t.all p = t.toList.all p
  | .leaf _ => by simp [Tr.all, Tr.toList]
  | .node x l r => by
    simp [Tr.all, Tr.toList, Tr.all_eq p l, Tr.all_eq p r, Bool.and_assoc]

theorem St.get_eq : ∀ {s : St} (k : Nat), St.Wf s → s.get k = (St.toList s)[k]?
  | [], _, _ => rfl
  | (w, t) :: ts, k, ⟨ht, hs⟩ => by
    have hlen := Tr.length_toList ht
    simp only [St.get, St.toList]
    split
    · rw [Tr.get_eq k ht, List.getElem?_append_left (by omega)]
    · rw [St.get_eq _ hs, List.getElem?_append_right (by omega), hlen]

theorem St.modify_eq : ∀ {s : St} (k : Nat) (f : FB → FB), St.Wf s →
    St.toList (s.modify k f) = (St.toList s).modify k f ∧ St.Wf (s.modify k f)
  | [], _, _, _ => ⟨by simp [St.modify, St.toList], trivial⟩
  | (w, t) :: ts, k, f, ⟨ht, hs⟩ => by
    have hlen := Tr.length_toList ht
    simp only [St.modify]
    split
    · obtain ⟨h₁, h₂⟩ := Tr.modify_eq k f ht
      exact ⟨by simp only [St.toList, h₁, List.modify_append', hlen]; rw [ite_eq_left ‹_›], h₂, hs⟩
    · obtain ⟨h₁, h₂⟩ := St.modify_eq (k - w) f hs
      exact ⟨by simp only [St.toList, h₁, List.modify_append', hlen]; rw [ite_eq_right ‹_›], ht, h₂⟩

theorem St.cons_eq (x : FB) : ∀ {s : St}, St.Wf s →
    St.toList (St.cons x s) = x :: St.toList s ∧ St.Wf (St.cons x s)
  | [], _ => ⟨rfl, rfl, trivial⟩
  | [(w, t)], h => ⟨rfl, rfl, h⟩
  | (w₁, t₁) :: (w₂, t₂) :: ts, ⟨h₁, h₂, h₃⟩ => by
    simp only [St.cons]
    split
    · rename_i e
      simp only [beq_iff_eq] at e
      subst e
      exact ⟨by simp [St.toList, Tr.toList], ⟨w₁, rfl, h₁, h₂⟩, h₃⟩
    · exact ⟨rfl, rfl, h₁, h₂, h₃⟩

theorem St.tail_eq : ∀ {s : St}, St.Wf s →
    St.toList (St.tail s) = (St.toList s).tail ∧ St.Wf (St.tail s)
  | [], _ => ⟨rfl, trivial⟩
  | (w, .leaf _) :: ts, ⟨_, h⟩ => ⟨rfl, h⟩
  | (w, .node _ l r) :: ts, ⟨⟨h, hw, hl, hr⟩, hs⟩ => by
    subst hw
    have e : (2 * h + 1) / 2 = h := by omega
    simp only [St.tail, e]
    exact ⟨by simp [St.toList, Tr.toList], hl, hr, hs⟩

theorem St.ofList_eq : ∀ l : List FB, St.toList (St.ofList l) = l ∧ St.Wf (St.ofList l)
  | [] => ⟨rfl, trivial⟩
  | x :: l => by
    obtain ⟨h₁, h₂⟩ := St.ofList_eq l
    have := St.cons_eq x h₂
    simp only [St.ofList, List.foldr_cons] at this ⊢
    simp only [St.ofList] at h₁
    exact ⟨by rw [this.1, h₁], this.2⟩

theorem St.all_eq (s : St) (p : FB → Bool) : s.all p = (St.toList s).all p := by
  induction s with
  | nil => rfl
  | cons wt ts ih =>
    obtain ⟨w, t⟩ := wt
    simp only [St.all, List.all_cons, St.toList, List.all_append, Tr.all_eq] at ih ⊢
    rw [ih]


/-! ## Pointwise forms -/

theorem exitBlock_get : ∀ (o a : List BS) (j : Nat),
    (exitBlock o a)[j]? = o[j]?.bind fun x => a[j]?.map fun y => { x with moved := y.moved }
  | [], _, _ => rfl
  | _ :: _, [], j => by cases j <;> simp [exitBlock]
  | o :: os, a :: as, 0 => rfl
  | o :: os, a :: as, j + 1 => by simp [exitBlock, exitBlock_get os as j]

theorem Fr.get {d : Nat} : ∀ {a b : List FB}, Fr d a b → ∀ {j : Nat} {x : FB}, a[j]? = some x →
    ∃ y, b[j]? = some y ∧ y = { x with moved := y.moved } ∧ (d ≤ j → y = x)
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], hf, _, _, _ => by simp [Fr, MovOnly] at hf
  | x :: a, y :: b, ⟨⟨hy, hm⟩, hd⟩, j, z, h => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨y, rfl, hy, fun hj => ?_⟩
      have : d = 0 := by omega
      subst this
      exact (List.cons.inj hd).1
    | succ j =>
      simp only [List.getElem?_cons_succ] at h ⊢
      have := Fr.get (d := d - 1) ⟨hm, (Fr.tail ⟨⟨hy, hm⟩, hd⟩).2⟩ h
      obtain ⟨w, h₁, h₂, h₃⟩ := this
      exact ⟨w, h₁, h₂, fun hj => h₃ (by omega)⟩

theorem Fr.of_get {d : Nat} : ∀ {a b : List FB}, b.length = a.length →
    (∀ (j : Nat) (x : FB), a[j]? = some x →
      ∃ y, b[j]? = some y ∧ y = { x with moved := y.moved } ∧ (d ≤ j → y = x)) → Fr d a b
  | [], [], _, _ => Fr.refl _ _
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: a, y :: b, hl, h => by
    obtain ⟨y', hy', e, hd⟩ := h 0 x rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy'
    subst hy'
    have ih := Fr.of_get (d := d - 1) (a := a) (b := b) (by simpa using hl) fun j z hz => by
      obtain ⟨w, h₁, h₂, h₃⟩ := h (j + 1) z (by simpa using hz)
      exact ⟨w, by simpa using h₁, h₂, fun hj => h₃ (by omega)⟩
    cases d with
    | zero =>
      have := hd (Nat.le_refl 0)
      subst this
      have := ih.2
      simp only [Nat.zero_sub, List.drop_zero] at this
      exact Fr.of_eq (by rw [this])
    | succ d => exact Fr.cons e (by simpa using ih)

theorem MovEq.get {d : Nat} {a b : List FB} (h : MovEq d a b) {j : Nat} (hj : d ≤ j) :
    b[j]?.map FB.moved = a[j]?.map FB.moved := by
  have := congrArg (fun l : List Bool => l[j - d]?) h.2
  simpa [List.getElem?_drop, Nat.add_sub_cancel' hj] using this

theorem List.length_of_getElem?_isSome {α β : Type} : ∀ {l₁ : List α} {l₂ : List β},
    (∀ j : Nat, (l₁[j]?).isSome = (l₂[j]?).isSome) → l₁.length = l₂.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simpa using h 0
  | _ :: _, [], h => by simpa using h 0
  | _ :: _, _ :: _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff]
    exact List.length_of_getElem?_isSome fun j => by simpa using h (j + 1)

theorem map_modify_of {β : Type} (g : FB → β) (f : FB → FB) (h : ∀ x, g (f x) = g x)
    (l : List FB) (k : Nat) : (l.modify k f).map g = l.map g := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_map, List.getElem?_modify]
  cases l[i]? <;> simp; split <;> simp [h]

theorem FInv.of_wd {cur : Nat} {l l' : List FB} (e : l'.map FB.writeDepth = l.map FB.writeDepth) (h : FInv cur l) :
    FInv cur l' := by
  intro b hb
  have : b.writeDepth ∈ l.map FB.writeDepth := e ▸ List.mem_map_of_mem hb
  obtain ⟨c, hc, he⟩ := List.mem_map.mp this
  rw [← he]; exact h c hc

theorem Fr.modify_moved : ∀ (l : List FB) (k : Nat) (m : FB → Bool),
    Fr (k + 1) l (l.modify k fun x => { x with moved := m x })
  | [], _, _ => Fr.of_eq (by simp)
  | x :: l, 0, m => Fr.cons rfl (Fr.refl 0 l)
  | x :: l, k + 1, m => by
    simpa using Fr.cons (FB.with_moved x) (Fr.modify_moved l k m)

/-! ## The operations on states -/

theorem FB.access_self {cur : Nat} {b b' : FB} {p : List Sel} {a : Acc} (ha : a ≠ .move)
    (h : b.access cur p a = some b') : b' = b := by
  unfold FB.access at h
  cases a <;> simp at ha h <;> grind

theorem FB.access_move {cur : Nat} {b b' : FB} {p : List Sel}
    (h : b.access cur p .move = some b') : b' = { b with moved := true } := by
  unfold FB.access at h
  simp at h; grind

theorem FB.access_write {cur : Nat} {b b' : FB} {p : List Sel}
    (h : b.access cur p .write = some b') : b.mode ≠ .shr ∧ cur ≤ b.writeDepth := by
  unfold FB.access at h
  simp at h; grind

/-- A fast operation took state `s` to `s'`: `s'` is well formed, the checker's operation `r`,
from the state that `s` stands for, gives the state that `s'` stands for, and only the `moved`
flags of the first `d` binders changed. This is proof-only evidence. -/
structure Step (cur d : Nat) (s s' : St) (r : Option (List BS)) : Prop where
  /-- the new fast state is well formed -/
  wf : St.Wf s'
  /-- the checker's operation gives the state that `s'` stands for -/
  eq : r = some (absL cur (St.toList s'))
  /-- only the `moved` flags of the first `d` binders changed -/
  fr : Fr d (St.toList s) (St.toList s')

theorem Step.bind {cur d₁ d₂ : Nat} {s s₁ s₂ : St} {r : Option (List BS)}
    {g : List BS → Option (List BS)} (h₁ : Step cur d₁ s s₁ r)
    (h₂ : Step cur d₂ s₁ s₂ (g (absL cur (St.toList s₁)))) : Step cur (max d₁ d₂) s s₂ (r.bind g) :=
  ⟨h₂.wf, by rw [h₁.eq]; exact h₂.eq, h₁.fr.trans h₂.fr⟩

theorem Step.mono {cur d d' : Nat} {s s' : St} {r : Option (List BS)} (h : Step cur d s s' r)
    (hd : d ≤ d') : Step cur d' s s' r := ⟨h.wf, h.eq, h.fr.mono hd⟩

theorem Step.refl (cur : Nat) {s : St} (hw : St.Wf s) : Step cur 0 s s (some (absL cur (St.toList s))) :=
  ⟨hw, rfl, Fr.refl 0 _⟩

theorem fAccess_step {cur : Nat} {st st' : St} {k : Nat} {p : List Sel} {a : Acc}
    (hw : St.Wf st) (h : fAccess cur st k p a = some st') :
    Step cur (if a = .move then k + 1 else 0) st st' (ctxAccess (absL cur (St.toList st)) k p a) ∧
      ∃ b, (St.toList st)[k]? = some b ∧ (a = .write → b.mode ≠ .shr ∧ cur ≤ b.writeDepth) := by
  unfold fAccess at h
  rw [St.get_eq k hw] at h
  cases hb : (St.toList st)[k]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb] at h
    cases hacc : b.access cur p a with
    | none => simp [hacc] at h
    | some b' =>
      simp only [hacc] at h
      have habs := FB.abs_access cur b p a
      rw [hacc] at habs
      refine ⟨?_, b, rfl, fun e => by subst e; exact FB.access_write hacc⟩
      rw [ctxAccess_eq, List.getElem?_map, hb, Option.map_some, Option.bind_some, ← habs,
        Option.map_some, Option.map_some]
      cases a with
      | move =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨e, hw'⟩ := St.modify_eq k (fun x => { x with moved := true }) hw
        refine ⟨hw', ?_, ?_⟩
        · rw [e, FB.access_move hacc, absL_modify cur _ k _ (fun y => { y with moved := true })
            (fun _ => rfl)]
          congr 1
          apply List.ext_getElem?; intro i
          simp only [List.getElem?_set, List.getElem?_modify, List.length_map, List.getElem?_map]
          by_cases hi : k = i
          · subst hi; obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hb; simp [hk, FB.abs]
          · simp [hi]
        · simpa [e] using Fr.modify_moved (St.toList st) k fun _ => true
      | read | write =>
        simp only [Option.some.injEq] at h
        subst h
        have := FB.access_self (by decide) hacc
        subst this
        refine ⟨hw, ?_, Fr.refl _ _⟩
        rw [List.set_self_of (by rw [List.getElem?_map, hb]; rfl)]

theorem fAddLoan_spec (cur : Nat) {st : St} (k : Nat) (l : Loan) (hw : St.Wf st) :
    St.Wf (fAddLoan st k l) ∧
      absL cur (St.toList (fAddLoan st k l)) = addLoan (absL cur (St.toList st)) k l ∧
      MovEq 0 (St.toList st) (St.toList (fAddLoan st k l)) ∧
      (St.toList (fAddLoan st k l)).map FB.view = (St.toList st).map FB.view ∧
      (St.toList (fAddLoan st k l)).map FB.writeDepth = (St.toList st).map FB.writeDepth := by
  obtain ⟨e, hw'⟩ := St.modify_eq k (fun b => { b with loans := l :: b.loans }) hw
  refine ⟨hw', ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [fAddLoan, e]
  · rw [addLoan_eq]; exact absL_modify cur _ k _ _ fun _ => rfl
  · simp
  · simp only [List.drop_zero]
    exact map_modify_of FB.moved (fun b => { b with loans := l :: b.loans }) (fun _ => rfl) _ _
  · exact map_modify_of FB.view (fun b => { b with loans := l :: b.loans }) (fun _ => rfl) _ _
  · exact map_modify_of FB.writeDepth (fun b => { b with loans := l :: b.loans }) (fun _ => rfl) _ _

theorem fPop_spec {st st' : St} (hw : St.Wf st) (h : fPop st = some st') :
    St.Wf st' ∧ ∃ b, St.toList st = b :: St.toList st' ∧ b.done = true := by
  unfold fPop at h
  rw [St.get_eq 0 hw] at h
  obtain ⟨e, hw'⟩ := St.tail_eq hw
  cases hl : St.toList st with
  | nil => simp [hl] at h
  | cons b bs =>
    simp only [hl, List.getElem?_cons_zero] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨hw', b, by rw [e, hl]; rfl, by assumption⟩
    · cases h

theorem fIsView_eq (cur : Nat) {st : St} (hw : St.Wf st) (k : Nat) :
    fIsView st k = isView (absL cur (St.toList st)) k ∧
      fIsView st k = ((St.toList st).map FB.view).getD k false := by
  simp only [fIsView, isView, St.get_eq k hw, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases (St.toList st)[k]? <;> simp [FB.abs]

theorem fExit_get : ∀ (d i : Nat) {o a : St}, St.Wf o → St.Wf a → St.Wf (fExit d i o a) ∧
    ∀ j, (St.toList (fExit d i o a))[j]? =
      if i ≤ j ∧ j < i + d then (St.toList o)[j]?.map fun x =>
        match (St.toList a)[j]? with
        | some y => { x with moved := y.moved }
        | none => x
      else (St.toList o)[j]?
  | 0, i, o, a, ho, _ => ⟨ho, fun j => by rw [ite_eq_right (by omega)]; rfl⟩
  | d + 1, i, o, a, ho, ha => by
    let o' := match a.get i with
      | some y => o.modify i fun x => { x with moved := y.moved }
      | none => o
    have ho' : St.Wf o' ∧ ∀ j, (St.toList o')[j]? = if j = i then (St.toList o)[j]?.map fun x =>
        match (St.toList a)[j]? with
        | some y => { x with moved := y.moved }
        | none => x
      else (St.toList o)[j]? := by
      simp only [o', St.get_eq i ha]
      cases hy : (St.toList a)[i]? with
      | none =>
        refine ⟨ho, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; cases (St.toList o)[j]? <;> simp [hy]
        · simp [hji]
      | some y =>
        obtain ⟨e, hw⟩ := St.modify_eq i (fun x => { x with moved := y.moved }) ho
        refine ⟨hw, fun j => ?_⟩
        rw [e, List.getElem?_modify]
        by_cases hji : j = i
        · subst hji; simp [hy]
        · simp [hji, Ne.symm hji]
    obtain ⟨hw, hg⟩ := fExit_get d (i + 1) ho'.1 ha
    refine ⟨hw, fun j => ?_⟩
    show (St.toList (fExit d (i + 1) o' a))[j]? = _
    rw [hg j, ho'.2 j]
    by_cases h₁ : j = i
    · subst h₁; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    · simp only [h₁, ↓reduceIte]
      by_cases h₂ : i + 1 ≤ j ∧ j < i + 1 + d
      · rw [ite_eq_left h₂, ite_eq_left (by omega)]
      · rw [ite_eq_right h₂, ite_eq_right (by omega)]

/-- Leaving a block whose state agrees with `o` in `moved` beyond the first `d` binders copies
back the `moved` flags of only those binders. -/
theorem fExit_spec (c c' d : Nat) {o a : St} (ho : St.Wf o) (ha : St.Wf a)
    (h : MovEq d (St.toList o) (St.toList a)) :
    St.Wf (fExit d 0 o a) ∧
      exitBlock (absL c (St.toList o)) (absL c' (St.toList a)) = absL c (St.toList (fExit d 0 o a)) ∧
      Fr d (St.toList o) (St.toList (fExit d 0 o a)) := by
  obtain ⟨hw, hg⟩ := fExit_get d 0 ho ha
  have hl := h.1
  have hlen : (St.toList (fExit d 0 o a)).length = (St.toList o).length :=
    List.length_of_getElem?_isSome fun j => by rw [hg j]; split <;> simp
  have pt : ∀ j x, (St.toList o)[j]? = some x → ∃ y, (St.toList a)[j]? = some y ∧
      (St.toList (fExit d 0 o a))[j]? = some (if j < d then { x with moved := y.moved } else x) ∧
      (d ≤ j → y.moved = x.moved) := by
    intro j x hx
    have hj : j < (St.toList o).length := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨y, hy⟩ : ∃ y, (St.toList a)[j]? = some y :=
      Option.isSome_iff_exists.mp (by rw [isSome_getElem?]; omega)
    refine ⟨y, hy, ?_, fun hd => ?_⟩
    · rw [hg j, hx]; by_cases hjd : j < d <;> simp [hjd, hy]
    · have := h.get hd; rw [hx, hy] at this; simpa using this
  refine ⟨hw, ?_, Fr.of_get hlen fun j x hx => ?_⟩
  · apply List.ext_getElem?; intro j
    rw [exitBlock_get, List.getElem?_map, List.getElem?_map, List.getElem?_map]
    cases hx : (St.toList o)[j]? with
    | none =>
      have : (St.toList (fExit d 0 o a))[j]? = none := by rw [hg j, hx]; split <;> rfl
      simp [this]
    | some x =>
      obtain ⟨y, hy, hf, hm⟩ := pt j x hx
      rw [hy, hf]
      by_cases hjd : j < d
      · simp [hjd, FB.abs]
      · simp only [hjd, ↓reduceIte, Option.map_some, Option.bind_some, Option.some.injEq]
        have := hm (by omega)
        simp only [FB.abs, this]
  · obtain ⟨y, -, hf, -⟩ := pt j x hx
    refine ⟨_, hf, ?_, fun hd => by simp [Nat.not_lt.mpr hd]⟩
    split <;> rfl


/-! ## Loops and joins -/

theorem Carry.mem_idxs_lt {varTypes : List Ty} : ∀ {ts : List Ty} (cs : Carry varTypes ts) {i : Nat},
    i ∈ cs.idxs → i < cs.dep
  | _, .nil, _, h => by simp [Carry.idxs] at h
  | _, .cons m cs, i, h => by
    simp only [Carry.idxs, List.mem_cons] at h
    simp only [Carry.dep]
    rcases h with rfl | h
    · omega
    · have := Carry.mem_idxs_lt cs h; omega

theorem Carry.carryF_spec {varTypes : List Ty} (w : Nat) (mv : Bool) : ∀ {ts : List Ty} (cs : Carry varTypes ts)
    {st : St}, St.Wf st → St.Wf (cs.carryF w mv st) ∧ ∀ i, (St.toList (cs.carryF w mv st))[i]? =
      (St.toList st)[i]?.map fun b =>
        if i ∈ cs.idxs then { b with writeDepth := w, moved := b.moved || (mv && b.lin) } else b
  | _, .nil, st, hw => ⟨hw, fun i => by simp [Carry.carryF, Carry.idxs]⟩
  | _, .cons m cs, st, hw => by
    obtain ⟨e, hw₁⟩ := St.modify_eq m.idx
      (fun b => { b with writeDepth := w, moved := b.moved || (mv && b.lin) }) hw
    obtain ⟨hw₂, hg⟩ := Carry.carryF_spec w mv cs hw₁
    refine ⟨hw₂, fun i => ?_⟩
    simp only [Carry.carryF]
    rw [fCarry, hg i, e, List.getElem?_modify]
    cases (St.toList st)[i]? with
    | none => rfl
    | some b =>
    simp only [Option.map_some, Carry.idxs, List.mem_cons]
    by_cases h₁ : m.idx = i
    · subst h₁; simp [Functor.map, Option.map]
    · have h₁' : ¬ i = m.idx := fun h => h₁ h.symm
      by_cases h₂ : i ∈ cs.idxs <;> simp [h₁, h₁', h₂, Functor.map, Option.map]

theorem carry_abs {varTypes : List Ty} {ts : List Ty} (cs : Carry varTypes ts) {cur : Nat} {st : St} (mv : Bool)
    (hw : St.Wf st) (hI : FInv cur (St.toList st))
    (hwr : ∀ i ∈ cs.idxs, ∀ b, (St.toList st)[i]? = some b → b.mode ≠ .shr ∧ cur ≤ b.writeDepth) :
    absL (cur + 1) (St.toList (cs.carryF (cur + 1) mv st)) =
      (if mv then carryOut cs.idxs 0 (absL cur (St.toList st))
       else carryIn cs.idxs 0 (absL cur (St.toList st))) := by
  apply List.ext_getElem?; intro i
  have hg := (Carry.carryF_spec (cur + 1) mv cs hw).2 i
  rw [List.getElem?_map, hg]
  cases mv <;> simp only [Bool.false_eq_true, ↓reduceIte, carryIn_get, carryOut_get,
    List.getElem?_map, Nat.zero_add, Option.map_map] <;>
    cases hb : (St.toList st)[i]? with
    | none => rfl
    | some b =>
      have hb' := hI b (List.mem_of_getElem? hb)
      by_cases hi : i ∈ cs.idxs
      · have := hwr i hi b hb
        simp [hi, FB.abs, this.2]
      · simp [hi, FB.abs]; omega

theorem carry_fr {varTypes : List Ty} {ts : List Ty} (cs : Carry varTypes ts) (w : Nat) {st : St}
    (hw : St.Wf st) :
    Fr cs.dep (St.toList (cs.carryF w false st)) (St.toList (cs.carryF w true st)) := by
  have hf := (Carry.carryF_spec w false cs hw).2
  have ht := (Carry.carryF_spec w true cs hw).2
  refine Fr.of_get (List.length_of_getElem?_isSome fun j => by rw [ht, hf]; simp) fun j x hx => ?_
  rw [hf] at hx
  rw [ht]
  cases hb : (St.toList st)[j]? with
  | none => simp [hb] at hx
  | some b =>
    simp only [hb, Option.map_some, Option.some.injEq] at hx ⊢
    subst hx
    refine ⟨_, rfl, ?_, fun hd => ?_⟩
    · split <;> rfl
    · have : j ∉ cs.idxs := fun h => by have := cs.mem_idxs_lt h; omega
      simp [this]

theorem Carry.carryF_views {varTypes : List Ty} {ts : List Ty} (cs : Carry varTypes ts) (w : Nat) (mv : Bool)
    {st : St} (hw : St.Wf st) :
    (St.toList (cs.carryF w mv st)).map FB.view = (St.toList st).map FB.view := by
  apply List.ext_getElem?; intro i
  rw [List.getElem?_map, List.getElem?_map, (Carry.carryF_spec w mv cs hw).2]
  cases (St.toList st)[i]? <;> simp; split <;> rfl

theorem Carry.carryF_inv {varTypes : List Ty} {ts : List Ty} (cs : Carry varTypes ts) (cur : Nat) (mv : Bool)
    {st : St} (hw : St.Wf st) (hI : FInv cur (St.toList st)) :
    FInv (cur + 1) (St.toList (cs.carryF (cur + 1) mv st)) := by
  intro b hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  rw [(Carry.carryF_spec (cur + 1) mv cs hw).2] at hi
  cases hc : (St.toList st)[i]? with
  | none => simp [hc] at hi
  | some c =>
    simp only [hc, Option.map_some, Option.some.injEq] at hi
    have := hI c (List.mem_of_getElem? hc)
    split at hi <;> subst hi <;> simp <;> omega

theorem topEq_get : ∀ (d : Nat) {a b : St} (i j : Nat), St.Wf a → St.Wf b →
    topEq d a i b j = true → ∀ n < d, (St.toList a)[i + n]? = (St.toList b)[j + n]?
  | 0, _, _, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | d + 1, a, b, i, j, ha, hb, h, n, hn => by
    simp only [topEq, Bool.and_eq_true, beq_iff_eq, St.get_eq i ha, St.get_eq j hb] at h
    cases n with
    | zero => simpa using h.1
    | succ n =>
      have := topEq_get d (i + 1) (j + 1) ha hb h.2 n (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using this

theorem topEq_spec (d : Nat) {a b : St} (i j : Nat) (ha : St.Wf a) (hb : St.Wf b)
    (h : topEq d a i b j = true) :
    ((St.toList a).drop i).take d = ((St.toList b).drop j).take d := by
  apply List.ext_getElem?; intro n
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact topEq_get d i j ha hb h n ‹_›
  · rfl

/-! ## The atom-level operations -/

theorem FInv.of_fr {cur d : Nat} {a b : List FB} (h : Fr d a b) (hI : FInv cur a) : FInv cur b :=
  h.1.inv hI

theorem Fr.views {d : Nat} {a b : List FB} (h : Fr d a b) : b.map FB.view = a.map FB.view :=
  h.1.views

section
variable {varTypes : List Ty} (cur : Nat)

theorem Atom.useF_step {t : Ty} {s s' : St} (a : Atom varTypes t) (hw : St.Wf s)
    (h : a.useF cur s = some s') : Step cur a.dep s s' (a.use (absL cur (St.toList s))) := by
  cases a with
  | lit =>
    simp only [Atom.useF, Option.some.injEq] at h
    subst h; exact Step.refl cur hw
  | var m =>
    have := (fAccess_step hw h).1
    simp only [Atom.use, Atom.dep]
    by_cases hl : t.linear = true
    · simp only [hl, ↓reduceIte] at this ⊢; exact this
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at this ⊢; exact this

theorem Args.useF_step : ∀ {ps : List Ty} {s s' : St} (as : Args varTypes ps), St.Wf s →
    as.useF cur s = some s' → Step cur as.dep s s' (as.use (absL cur (St.toList s)))
  | _, _, _, .nil, hw, h => by
    simp only [Args.useF, Option.some.injEq] at h
    subst h; exact Step.refl cur hw
  | _, _, _, .cons a as, hw, h => by
    simp only [Args.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    have st₁ := a.useF_step cur hw h₁
    exact st₁.bind (Args.useF_step as st₁.wf h₂)

theorem Place.useIdxF_step {t : Ty} {s s' : St} (p : Place varTypes t) {b : Bool} (hw : St.Wf s)
    (h : p.useIdxF cur b s = some s') : Step cur p.dep s s' (p.useIdx b (absL cur (St.toList s))) := by
  induction p generalizing b s s' <;> cases b <;>
    simp only [Place.useIdxF, Place.useIdx, Place.dep, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq, ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at h ⊢
  all_goals first
    | (subst h; exact Step.refl cur hw)
    | (rename_i ih; exact ih hw h)
    | (rename_i ih; obtain ⟨s₁, h₁, h₂⟩ := h
       have st₁ := ih hw h₁
       exact st₁.bind (Atom.useF_step cur _ st₁.wf h₂))
    | (rename_i ih; obtain ⟨s₁, h₁, s₂, h₂, h₃⟩ := h
       have st₁ := ih hw h₁
       have st₂ := Atom.useF_step cur _ st₁.wf h₂
       exact st₁.bind (st₂.bind (Atom.useF_step cur _ st₂.wf h₃)))
    | (obtain ⟨s₁, h₁, h₂⟩ := h
       have st₁ := Atom.useF_step cur _ hw h₁
       exact st₁.bind (Atom.useF_step cur _ st₁.wf h₂))

theorem Place.accessF_step {t : Ty} {s s' : St} (p : Place varTypes t) {a : Acc} {pair : Bool}
    (ha : a ≠ .move) (hw : St.Wf s) (h : p.accessF cur s a pair = some s') :
    Step cur p.dep s s' (p.access (absL cur (St.toList s)) a pair) ∧
      (a = .write → ∃ b, (St.toList s')[p.root]? = some b ∧ b.mode ≠ .shr ∧ cur ≤ b.writeDepth) := by
  simp only [Place.accessF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s₁, h₁, h₂⟩ := h
  have st₁ := p.useIdxF_step cur hw h₁
  obtain ⟨st₂, b, hb, hwr⟩ := fAccess_step st₁.wf h₂
  simp only [ha, ↓reduceIte] at st₂
  have e : s' = s₁ := by
    unfold fAccess at h₂
    split at h₂ <;> (try split at h₂) <;> (try split at h₂) <;> simp_all
  subst e
  exact ⟨(st₁.bind st₂).mono (by omega), fun hw' => ⟨b, hb, hwr hw'⟩⟩

theorem Place.wholeViewF_eq {t : Ty} {s : St} (p : Place varTypes t) (hw : St.Wf s) :
    p.wholeViewF s = p.wholeView (absL cur (St.toList s)) ∧
      p.wholeViewF s = p.wholeViewV ((St.toList s).map FB.view) := by
  cases p <;> simp only [Place.wholeViewF, Place.wholeView, Place.wholeViewV] <;>
    (try exact ⟨trivial, trivial⟩)
  exact ⟨(fIsView_eq cur hw _).1, by rw [(fIsView_eq cur hw _).2, List.getD_eq_getElem?_getD]⟩

theorem EArgs.useF_step : ∀ {ps : List ExtParam} {s s' : St} (as : EArgs varTypes ps), St.Wf s →
    as.useF cur s = some s' → Step cur as.dep s s' (as.use (absL cur (St.toList s)))
  | _, _, _, .nil, hw, h => by
    simp only [EArgs.useF, Option.some.injEq] at h
    subst h; exact Step.refl cur hw
  | _, _, _, .word a as, hw, h => by
    simp only [EArgs.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    have st₁ := a.useF_step cur hw h₁
    exact st₁.bind (EArgs.useF_step as st₁.wf h₂)
  | _, _, _, .bufIn (.const _) as, hw, h => EArgs.useF_step as hw h
  | _, _, _, .bufIn (.slice a lo len) as, hw, h => by
    simp only [EArgs.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, s₂, h₂, s₃, h₃, h₄⟩ := h
    have st₁ := lo.useF_step cur hw h₁
    have st₂ := len.useF_step cur st₁.wf h₂
    have st₃ := (a.accessF_step cur (by decide) st₂.wf h₃).1
    exact (st₁.bind (st₂.bind (st₃.bind (EArgs.useF_step as st₃.wf h₄)))).mono
      (by simp [EArgs.dep]; omega)
  | _, _, _, .bufOut as, hw, h => EArgs.useF_step as hw h
  | _, _, _, .sliceOut a lo cap as, hw, h => by
    simp only [EArgs.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, s₂, h₂, s₃, h₃, h₄⟩ := h
    have st₁ := lo.useF_step cur hw h₁
    have st₂ := cap.useF_step cur st₁.wf h₂
    have st₃ := (a.accessF_step cur (by decide) st₂.wf h₃).1
    exact (st₁.bind (st₂.bind (st₃.bind (EArgs.useF_step as st₃.wf h₄)))).mono
      (by simp [EArgs.dep]; omega)
  | _, _, _, .wordOut p as, hw, h => by
    simp only [EArgs.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    have st₁ := (p.accessF_step cur (by decide) hw h₁).1
    exact (st₁.bind (EArgs.useF_step as st₁.wf h₂)).mono (by simp [EArgs.dep])

theorem Guard.useF_step {s s' : St} (g : Guard varTypes) (hw : St.Wf s) (h : g.useF cur s = some s') :
    Step cur g.dep s s' (g.use (absL cur (St.toList s))) := by
  cases g; exact (Place.accessF_step cur _ (by decide) hw h).1

theorem Carry.useF_step : ∀ {ts : List Ty} {s s' : St} (cs : Carry varTypes ts), St.Wf s →
    cs.useF cur s = some s' → s' = s ∧ cs.use (absL cur (St.toList s)) = some (absL cur (St.toList s)) ∧
      ∀ i ∈ cs.idxs, ∀ b, (St.toList s)[i]? = some b → b.mode ≠ .shr ∧ cur ≤ b.writeDepth
  | _, _, _, .nil, _, h => by
    simp only [Carry.useF, Option.some.injEq] at h
    exact ⟨h.symm, rfl, by simp [Carry.idxs]⟩
  | _, s, _, .cons m cs, hw, h => by
    simp only [Carry.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    obtain ⟨st₁, b, hb, hwr⟩ := fAccess_step hw h₁
    simp only [reduceCtorEq, ↓reduceIte] at st₁
    have e : s₁ = s := by
      unfold fAccess at h₁
      split at h₁ <;> (try split at h₁) <;> simp_all
    subst e
    obtain ⟨e', hu, hc⟩ := Carry.useF_step cs hw h₂
    refine ⟨e', ?_, ?_⟩
    · simp only [Carry.use, Option.bind_eq_bind, st₁.eq, Option.bind_some, hu]
    · intro i hi c hc'
      simp only [Carry.idxs, List.mem_cons] at hi
      rcases hi with rfl | hi
      · rw [hb] at hc'; cases hc'; exact hwr rfl
      · exact hc i hi c hc'

theorem RArgs.useF_spec : ∀ {ps os : List Ty} {s s' : St} (as : RArgs varTypes ps os), St.Wf s →
    as.useF cur s = some s' → St.Wf s' ∧
      as.use (absL cur (St.toList s)) = some (absL cur (St.toList s')) ∧
      MovEq as.dep (St.toList s) (St.toList s')
  | _, _, _, _, .nil, hw, h => by
    simp only [RArgs.useF, Option.some.injEq] at h
    subst h; exact ⟨hw, rfl, (Fr.refl 0 _).movEq⟩
  | _, _, _, _, .own a as, hw, h => by
    simp only [RArgs.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    have st₁ := a.useF_step cur hw h₁
    obtain ⟨hw₂, e₂, m₂⟩ := RArgs.useF_spec as st₁.wf h₂
    exact ⟨hw₂, by simp only [RArgs.use, Option.bind_eq_bind, st₁.eq, Option.bind_some, e₂],
      st₁.fr.movEq.trans m₂⟩
  | _, _, _, _, .shr p as, hw, h => by
    simp only [RArgs.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    have st₁ := (p.accessF_step cur (by decide) hw h₁).1
    obtain ⟨hwl, el, ml, -, -⟩ := fAddLoan_spec cur p.root ⟨false, p.path⟩ st₁.wf
    obtain ⟨hw₂, e₂, m₂⟩ := RArgs.useF_spec as hwl h₂
    refine ⟨hw₂, ?_, ((st₁.fr.movEq.trans ml).trans m₂).mono (by simp [RArgs.dep])⟩
    simp only [RArgs.use, Option.bind_eq_bind, st₁.eq, Option.bind_some, ← el, e₂]
  | _, _, _, _, .mut p as, hw, h => by
    simp only [RArgs.useF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h₂⟩ := h
    have st₁ := (p.accessF_step cur (by decide) hw h₁).1
    obtain ⟨hwl, el, ml, -, -⟩ := fAddLoan_spec cur p.root ⟨true, p.path⟩ st₁.wf
    obtain ⟨hw₂, e₂, m₂⟩ := RArgs.useF_spec as hwl h₂
    refine ⟨hw₂, ?_, ((st₁.fr.movEq.trans ml).trans m₂).mono (by simp [RArgs.dep])⟩
    simp only [RArgs.use, Option.bind_eq_bind, st₁.eq, Option.bind_some, ← el, e₂]

theorem RArgs.binders_eq {ps os : List Ty} {s : St} (as : RArgs varTypes ps os) (hw : St.Wf s) :
    as.binders (absL cur (St.toList s)) = refBinders ps as.modes (as.viewFlags ((St.toList s).map FB.view)) := by
  induction as with
  | nil => rfl
  | own a as ih => simp only [RArgs.binders, RArgs.modes, RArgs.viewFlags, refBinders, ih]; rfl
  | shr p as ih =>
    simp only [RArgs.binders, RArgs.modes, RArgs.viewFlags, refBinders, ih,
      ← (p.wholeViewF_eq cur hw).1, (p.wholeViewF_eq cur hw).2]
  | «mut» p as ih =>
    simp only [RArgs.binders, RArgs.modes, RArgs.viewFlags, refBinders, ih,
      ← (p.wholeViewF_eq cur hw).1, (p.wholeViewF_eq cur hw).2]

end


/-! ## Soundness -/

/-- The invariant of a fast state in a block at depth `cur`. -/
def SInv (cur : Nat) (s : St) : Prop := St.Wf s ∧ FInv cur (St.toList s)

theorem Sites.All.append {P : Site fnSigs → Prop} :
    ∀ {l₁ l₂ : List (Site fnSigs)}, Sites.All P (l₁ ++ l₂) ↔ Sites.All P l₁ ∧ Sites.All P l₂
  | [], _ => by simp [Sites.All]
  | _ :: _, _ => by simp [Sites.All, Sites.All.append, and_assoc]

/-- The checker agrees with a fast operation that took state `s` to `s'`: the checker's operation
`r`, from the state that `s` stands for, gives the state that `s'` stands for, `s'` meets `SInv`,
and only the `moved` flags of the first `d` binders changed. This is proof-only evidence. -/
structure ChkAgrees (cur d : Nat) (s s' : St) (r : Option (List BS)) : Prop where
  /-- the checker's operation gives the state that `s'` stands for -/
  eq : r = some (absL cur (St.toList s'))
  /-- the new fast state meets the invariant -/
  inv : SInv cur s'
  /-- only the `moved` flags of the first `d` binders changed -/
  fr : Fr d (St.toList s) (St.toList s')

theorem Step.out {cur d : Nat} {s s' : St} {r : Option (List BS)} (h : Step cur d s s' r)
    (hI : SInv cur s) : ChkAgrees cur d s s' r :=
  ⟨h.eq, ⟨h.wf, hI.2.of_fr h.fr⟩, h.fr⟩

theorem push_spec {cur : Nat} {s : St} (x : FB) (hI : SInv cur s) (hx : x.writeDepth ≤ cur) :
    St.toList (St.cons x s) = x :: St.toList s ∧ SInv cur (St.cons x s) := by
  obtain ⟨e, hw⟩ := St.cons_eq x hI.1
  exact ⟨e, hw, by rw [e]; exact hI.2.cons hx⟩

theorem enter_inv {cur : Nat} {s : St} (hI : SInv cur s) : SInv (cur + 1) s :=
  ⟨hI.1, hI.2.mono (Nat.le_succ cur)⟩

/-- Leaving a block that changed only `moved` flags gives the block's state. -/
theorem exit_fr (c c' : Nat) {d : Nat} {o a : List FB} (h : Fr d o a) :
    exitBlock (absL c o) (absL c' a) = absL c a := by
  apply List.ext_getElem?; intro j
  rw [exitBlock_get, List.getElem?_map, List.getElem?_map, List.getElem?_map]
  cases hx : o[j]? with
  | none =>
    have : a[j]? = none := by
      rw [List.getElem?_eq_none_iff, h.1.length]; exact List.getElem?_eq_none_iff.mp hx
    simp [this]
  | some x =>
    obtain ⟨y, hy, e, -⟩ := h.get hx
    rw [hy, e]; rfl

/-- A continuation checked under one fresh binder, which is popped at its end. -/
theorem scope {cur dk : Nat} {s₀ sk sk' : St} {x : FB} {r : Option (List BS)}
    (hw : St.Wf s₀)
    (hk : ChkAgrees cur dk (St.cons x s₀) sk r) (hp : fPop sk = some sk') :
    ChkAgrees cur (dk - 1) s₀ sk' (r.bind popDone) := by
  obtain ⟨hr, hI, hf⟩ := hk
  obtain ⟨hw', b, e, hd⟩ := fPop_spec hI.1 hp
  rw [(St.cons_eq x hw).1, e] at hf
  refine ⟨?_, ⟨hw', fun z hz => hI.2 z (by rw [e]; exact List.mem_cons_of_mem _ hz)⟩, hf.tail⟩
  rw [hr, e, Option.bind_some]
  simp [popDone, hd, absL]

theorem pop_abs {cur : Nat} {s s' : St} (hw : St.Wf s) (h : fPop s = some s') :
    popDone (absL cur (St.toList s)) = some (absL cur (St.toList s')) := by
  obtain ⟨-, b, e, hd⟩ := fPop_spec hw h
  rw [e]; simp [popDone, hd, absL]

theorem absL_cons_fresh (cur : Nat) (m : Mode) (lin : Bool) (l : List FB) :
    absL cur (FB.fresh cur m lin :: l) = BS.fresh m lin :: absL cur l := by
  simp only [List.map_cons, FB.abs_fresh]

/-- The state `arm` that one arm of a branch ends in: it is well formed, and it differs from the
state `start` before the branch only in the `moved` flags of the first `armDepth` binders, at most
`depth` of them. This is proof-only evidence. -/
structure JoinArm (depth armDepth : Nat) (start arm : St) : Prop where
  /-- the arm's final state is well formed -/
  wf : St.Wf arm
  /-- the arm changed only the flags of the first `armDepth` binders -/
  frame : Fr armDepth (St.toList start) (St.toList arm)
  /-- those binders are among the first `depth` -/
  depthLe : armDepth ≤ depth

/-- Two arms of a branch that start from the same state end in the same state when `topEq`
finds their first `depth` binders equal. The arms touch only those binders, so the rest of the
two states is the start state's. -/
theorem eq_of_topEq {depth d₁ d₂ : Nat} {start a b : St} (armA : JoinArm depth d₁ start a)
    (armB : JoinArm depth d₂ start b) (h : topEq depth a 0 b 0 = true) :
    St.toList a = St.toList b :=
  Fr.eq_of_take (armA.frame.mono armA.depthLe) (armB.frame.mono armB.depthLe)
    (by simpa using topEq_spec depth 0 0 armA.wf armB.wf h)

/-- An existential over a checker result is one over its state and depth. -/
theorem ChkOut.exists_iff {P : ChkOut → Prop} : (∃ x, P x) ↔ ∃ state depth, P ⟨state, depth⟩ :=
  ⟨fun ⟨⟨s, d⟩, h⟩ => ⟨s, d, h⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

/-- Split a successful `Exp.chk` step in hypothesis `h` into its successful sub-steps. -/
macro "chk_step" " at " h:ident : tactic => `(tactic|
  simp only [Exp.chk, Option.bind_eq_bind, Option.bind_eq_some_iff, ChkOut.exists_iff,
    Option.some.injEq, ChkOut.mk.injEq, Option.map_eq_some_iff, Option.ite_none_left_eq_some,
    Option.ite_none_right_eq_some] at $h:ident)

/-- The fast checker is sound on the term `e`: from a fast state meeting `SInv` and a term whose
call sites are acceptable, a successful `Exp.chk` gives a successful `Exp.check` and the agreement
`ChkAgrees`. -/
def Exp.ChkSound {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : Prop :=
  ∀ {cur : Nat} {st st' : St} {d : Nat}, SInv cur st →
    Sites.All Site.Ok (e.sites ((St.toList st).map FB.view)) → e.chk cur st = some ⟨st', d⟩ →
    ChkAgrees cur d st st' (e.check (absL cur (St.toList st)))

/-- The fast checker is sound on a call with reference arguments to a member of the callee signatures, given that it is sound on the subterms. -/
theorem Exp.chkSound_callRef {varTypes ps os : List Ty} {r u : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs) (args : RArgs varTypes ps os)
    (k : Exp fnSigs (r :: varTypes) u) (ih : k.ChkSound) : (Exp.callRef m args k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₁, h₁, sk, dk, hk, sk', hp, rfl, rfl⟩ := h
  simp only [Exp.sites] at hS
  obtain ⟨hw₁, r₁, m₁⟩ := args.useF_spec cur hI.1 h₁
  obtain ⟨hwx, ex, fx⟩ := fExit_spec cur cur args.dep hI.1 hw₁ m₁
  have hIx : SInv cur (fExit args.dep 0 st s₁) := ⟨hwx, hI.2.of_fr fx⟩
  obtain ⟨ek, hIk⟩ := push_spec (FB.fresh cur .own _) hIx (Nat.le_refl cur)
  obtain ⟨rk, hIk', fk⟩ := scope hwx
    (ih hIk (by rw [ek, List.map_cons, fx.views]; exact hS) hk) hp
  refine ⟨?_, hIk', fx.trans fk⟩
  simp only [Exp.check, Option.bind_eq_bind, r₁, Option.bind_some,
    ex, ← absL_cons_fresh, ← ek]
  exact rk

/-- The fast checker is sound on a `let`, given that it is sound on the subterms. -/
theorem Exp.chkSound_let_ {varTypes : List Ty} {s t : Ty} (e₁ : Exp fnSigs varTypes s)
    (e₂ : Exp fnSigs (s :: varTypes) t) (ih₁ : e₁.ChkSound) (ih₂ : e₂.ChkSound) :
    (Exp.let_ e₁ e₂).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₁, d₁, h₁, s₂, d₂, h₂, s₃, h₃, rfl, rfl⟩ := h
  simp only [Exp.sites, Sites.All.append] at hS
  obtain ⟨r₁, hI₁, f₁⟩ := ih₁ (enter_inv hI) hS.1 h₁
  have hI₁' : SInv cur s₁ := ⟨hI₁.1, hI.2.of_fr f₁⟩
  obtain ⟨ep, hIp⟩ := push_spec (FB.fresh cur .own _) hI₁' (Nat.le_refl cur)
  obtain ⟨r₂, hI₂, f₂⟩ := ih₂ hIp (by rw [ep, List.map_cons, f₁.views]; exact hS.2) h₂
  obtain ⟨r₃, hI₃, f₃⟩ := scope hI₁'.1 ⟨r₂, hI₂, f₂⟩ h₃
  refine ⟨?_, hI₃, f₁.trans f₃⟩
  simp only [Exp.check, Option.bind_eq_bind, ← enter_abs hI.2, r₁, Option.bind_some,
    exit_fr cur (cur + 1) f₁, ← absL_cons_fresh, ← ep]
  exact r₃

/-- The fast checker is sound on a conditional, given that it is sound on the subterms. -/
theorem Exp.chkSound_ite {varTypes : List Ty} {t : Ty} (c : Atom varTypes .bool) (e₁ e₂ : Exp fnSigs varTypes t)
    (ih₁ : e₁.ChkSound) (ih₂ : e₂.ChkSound) : (Exp.ite c e₁ e₂).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₀, h₀, s₁, d₁, h₁, s₂, d₂, h₂, hq, rfl, rfl⟩ := h
  simp only [Exp.sites, Sites.All.append] at hS
  obtain ⟨r₀, hI₀, f₀⟩ := (c.useF_step cur hI.1 h₀).out hI
  obtain ⟨r₁, hI₁, f₁⟩ := ih₁ hI₀ (by rw [f₀.views]; exact hS.1) h₁
  obtain ⟨r₂, hI₂, f₂⟩ := ih₂ hI₀ (by rw [f₀.views]; exact hS.2) h₂
  have e := eq_of_topEq ⟨hI₁.1, f₁, Nat.le_max_left _ _⟩ ⟨hI₂.1, f₂, Nat.le_max_right _ _⟩ hq
  refine ⟨?_, hI₁, f₀.trans (f₁.mono (Nat.le_max_left _ _))⟩
  simp only [Exp.check, Option.bind_eq_bind, r₀, Option.bind_some, r₁, r₂, e, beq_self_eq_true,
    ↓reduceIte]

/-- The fast checker is sound on a match on a result, given that it is sound on the subterms. -/
theorem Exp.chkSound_match_ {varTypes : List Ty} {ε α t : Ty} (sc : Atom varTypes (.result ε α))
    (eE : Exp fnSigs (ε :: varTypes) t) (eO : Exp fnSigs (α :: varTypes) t) (ihE : eE.ChkSound)
    (ihO : eO.ChkSound) : (Exp.match_ sc eE eO).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₀, h₀, sE, dE, hE, sO, dO, hO, sE', hpE, sO', hpO, hq, rfl, rfl⟩ := h
  simp only [Exp.sites, Sites.All.append] at hS
  obtain ⟨r₀, hI₀, f₀⟩ := (sc.useF_step cur hI.1 h₀).out hI
  obtain ⟨eE, hIE⟩ := push_spec (FB.fresh cur .own _) hI₀ (Nat.le_refl cur)
  obtain ⟨eO, hIO⟩ := push_spec (FB.fresh cur .own _) hI₀ (Nat.le_refl cur)
  obtain ⟨rE, hIE₀, fE₀⟩ := ihE hIE (by rw [eE, List.map_cons, f₀.views]; exact hS.1) hE
  obtain ⟨-, hIE', fE⟩ := scope hI₀.1 ⟨rE, hIE₀, fE₀⟩ hpE
  obtain ⟨rO, hIO₀, fO₀⟩ := ihO hIO (by rw [eO, List.map_cons, f₀.views]; exact hS.2) hO
  obtain ⟨-, hIO', fO⟩ := scope hI₀.1 ⟨rO, hIO₀, fO₀⟩ hpO
  have e := eq_of_topEq ⟨hIE'.1, fE, by omega⟩ ⟨hIO'.1, fO, by omega⟩ hq
  refine ⟨?_, hIE', f₀.trans (fE.mono (by omega))⟩
  rw [eE, absL_cons_fresh] at rE
  rw [eO, absL_cons_fresh] at rO
  simp only [Exp.check, Option.bind_eq_bind, r₀, Option.bind_some, rE, rO,
    pop_abs hIE₀.1 hpE, pop_abs hIO₀.1 hpO, e, beq_self_eq_true, ↓reduceIte]

/-- The fast checker is sound on a case split, given that it is sound on the subterms. -/
theorem Exp.chkSound_case {varTypes : List Ty} {t p q u : Ty} (sc : Atom varTypes t) (sp : Split t p q)
    (eP : Exp fnSigs (p :: varTypes) u) (eQ : Exp fnSigs (q :: varTypes) u) (ihP : eP.ChkSound)
    (ihQ : eQ.ChkSound) : (Exp.case sc sp eP eQ).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₀, h₀, sP, dP, hP, sQ, dQ, hQ, sP', hpP, sQ', hpQ, hq, rfl, rfl⟩ := h
  simp only [Exp.sites, Sites.All.append] at hS
  obtain ⟨r₀, hI₀, f₀⟩ := (sc.useF_step cur hI.1 h₀).out hI
  obtain ⟨eP, hIP⟩ := push_spec (FB.fresh cur .own _) hI₀ (Nat.le_refl cur)
  obtain ⟨eQ, hIQ⟩ := push_spec (FB.fresh cur .own _) hI₀ (Nat.le_refl cur)
  obtain ⟨rP, hIP₀, fP₀⟩ := ihP hIP (by rw [eP, List.map_cons, f₀.views]; exact hS.1) hP
  obtain ⟨-, hIP', fP⟩ := scope hI₀.1 ⟨rP, hIP₀, fP₀⟩ hpP
  obtain ⟨rQ, hIQ₀, fQ₀⟩ := ihQ hIQ (by rw [eQ, List.map_cons, f₀.views]; exact hS.2) hQ
  obtain ⟨-, hIQ', fQ⟩ := scope hI₀.1 ⟨rQ, hIQ₀, fQ₀⟩ hpQ
  have e := eq_of_topEq ⟨hIP'.1, fP, by omega⟩ ⟨hIQ'.1, fQ, by omega⟩ hq
  refine ⟨?_, hIP', f₀.trans (fP.mono (by omega))⟩
  rw [eP, absL_cons_fresh] at rP
  rw [eQ, absL_cons_fresh] at rQ
  simp only [Exp.check, Option.bind_eq_bind, r₀, Option.bind_some, rP, rQ,
    pop_abs hIP₀.1 hpP, pop_abs hIQ₀.1 hpQ, e, beq_self_eq_true, ↓reduceIte]

/-- The fast checker is sound on an extern call that writes memory, given that it is sound on the subterms. -/
theorem Exp.chkSound_extMut {varTypes : List Ty} {u : Ty} (sig : ExtSig) (args : EArgs varTypes sig.params)
    (k : Exp fnSigs (.u64 :: varTypes) u) (ih : k.ChkSound) : (Exp.extMut sig args k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₀, h₀, sk, dk, hk, sk', hp, rfl, rfl⟩ := h
  simp only [Exp.sites] at hS
  obtain ⟨r₀, hI₀, f₀⟩ := (args.useF_step cur hI.1 h₀).out hI
  obtain ⟨ek, hIk⟩ := push_spec (FB.fresh cur .own false) hI₀ (Nat.le_refl cur)
  obtain ⟨rk, hIk', fk⟩ := scope hI₀.1
    (ih hIk (by rw [ek, List.map_cons, f₀.views]; exact hS) hk) hp
  refine ⟨?_, hIk', f₀.trans fk⟩
  simp only [Exp.check, Option.bind_eq_bind, r₀, Option.bind_some, ← absL_cons_fresh, ← ek]
  exact rk

/-- The fast checker is sound on an assignment, given that it is sound on the subterms. -/
theorem Exp.chkSound_assign {varTypes : List Ty} {t u : Ty} (p : Place varTypes t) (a : Atom varTypes t)
    (k : Exp fnSigs varTypes u) (ih : k.ChkSound) : (Exp.assign p a k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨hn, s₁, h₁, s₂, h₂, sk, dk, hk, rfl, rfl⟩ := h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
  obtain ⟨hl, hv⟩ := hn
  simp only [Exp.sites] at hS
  obtain ⟨r₁, hI₁, f₁⟩ := (a.useF_step cur hI.1 h₁).out hI
  obtain ⟨r₂, hI₂, f₂⟩ := (p.accessF_step cur (by decide) hI₁.1 h₂).1.out hI₁
  obtain ⟨rk, hIk, fk⟩ := ih hI₂ (by rw [f₂.views, f₁.views]; exact hS) hk
  refine ⟨?_, hIk, (f₁.trans (f₂.trans fk)).mono (by omega)⟩
  simp only [Exp.check, Option.bind_eq_bind, hl, ← (p.wholeViewF_eq cur hI.1).1, hv,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, r₁, Option.bind_some, r₂, rk]

/-- The fast checker is sound on a `put` into a slot array, given that it is sound on the subterms. -/
theorem Exp.chkSound_put {varTypes : List Ty} {t : Ty} {n : Nat} {u : Ty} (p : Place varTypes (.slots t n))
    (i : Atom varTypes .usize) (a : Atom varTypes t) (k : Exp fnSigs varTypes u) (ih : k.ChkSound) :
    (Exp.put p i a k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨hv, s₁, h₁, s₂, h₂, s₃, h₃, sk, dk, hk, rfl, rfl⟩ := h
  simp only [Bool.not_eq_true] at hv
  simp only [Exp.sites] at hS
  obtain ⟨r₁, hI₁, f₁⟩ := (i.useF_step cur hI.1 h₁).out hI
  obtain ⟨r₂, hI₂, f₂⟩ := (a.useF_step cur hI₁.1 h₂).out hI₁
  obtain ⟨r₃, hI₃, f₃⟩ := (p.accessF_step cur (by decide) hI₂.1 h₃).1.out hI₂
  obtain ⟨rk, hIk, fk⟩ := ih hI₃ (by rw [f₃.views, f₂.views, f₁.views]; exact hS) hk
  refine ⟨?_, hIk, (f₁.trans (f₂.trans (f₃.trans fk))).mono (by omega)⟩
  simp only [Exp.check, Option.bind_eq_bind, ← (p.wholeViewF_eq cur hI.1).1, hv,
    Bool.false_eq_true, ↓reduceIte, r₁, Option.bind_some, r₂, r₃, rk]

/-- The fast checker is sound on a `take` from a slot array, given that it is sound on the subterms. -/
theorem Exp.chkSound_take {varTypes : List Ty} {t : Ty} {n : Nat} {u : Ty} [Inhabited t.carrier]
    (p : Place varTypes (.slots t n)) (i : Atom varTypes .usize) (k : Exp fnSigs (t :: varTypes) u)
    (ih : k.ChkSound) : (Exp.take p i k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨hv, s₁, h₁, s₂, h₂, sk, dk, hk, sk', hp, rfl, rfl⟩ := h
  simp only [Bool.not_eq_true] at hv
  simp only [Exp.sites] at hS
  obtain ⟨r₁, hI₁, f₁⟩ := (i.useF_step cur hI.1 h₁).out hI
  obtain ⟨r₂, hI₂, f₂⟩ := (p.accessF_step cur (by decide) hI₁.1 h₂).1.out hI₁
  obtain ⟨ek, hIk⟩ := push_spec (FB.fresh cur .own _) hI₂ (Nat.le_refl cur)
  obtain ⟨rk, hIk', fk⟩ := scope hI₂.1
    (ih hIk (by rw [ek, List.map_cons, f₂.views, f₁.views]; exact hS) hk) hp
  refine ⟨?_, hIk', (f₁.trans (f₂.trans fk)).mono (by omega)⟩
  simp only [Exp.check, Option.bind_eq_bind, ← (p.wholeViewF_eq cur hI.1).1, hv,
    Bool.false_eq_true, ↓reduceIte, r₁, Option.bind_some, r₂, ← absL_cons_fresh, ← ek]
  exact rk

/-- The fast checker is sound on a shared borrow, given that it is sound on the subterms. -/
theorem Exp.chkSound_borrowShr {varTypes : List Ty} {tb u v : Ty} (p : Place varTypes tb)
    (body : Exp fnSigs (tb :: varTypes) u) (k : Exp fnSigs (u :: varTypes) v) (ihb : body.ChkSound)
    (ihk : k.ChkSound) : (Exp.borrowShr p body k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₀, h₀, sb, db, hb, sb', hpb, sk, dk, hk, sk', hpk, rfl, rfl⟩ := h
  simp only [Exp.sites, Sites.All.append] at hS
  obtain ⟨r₀, hI₀, f₀⟩ := (p.accessF_step cur (by decide) hI.1 h₀).1.out hI
  obtain ⟨hwl, el, ml, vl, wl⟩ := fAddLoan_spec cur p.root ⟨false, p.path⟩ hI₀.1
  have hIl : SInv (cur + 1) (fAddLoan s₀ p.root ⟨false, p.path⟩) :=
    ⟨hwl, (hI₀.2.of_wd wl).mono (Nat.le_succ cur)⟩
  obtain ⟨eb, hIb⟩ := push_spec { FB.fresh (cur + 1) .shr _ with view := p.wholeViewF st } hIl
    (Nat.le_refl _)
  obtain ⟨rb₀, hIb₀, fb₀⟩ := ihb hIb (by
    rw [eb, List.map_cons, vl, f₀.views, (p.wholeViewF_eq cur hI.1).2]; exact hS.1) hb
  obtain ⟨-, hIb', fb⟩ := scope hwl ⟨rb₀, hIb₀, fb₀⟩ hpb
  obtain ⟨hwx, ex, fx⟩ := fExit_spec cur (cur + 1) (db - 1) hI₀.1 hIb'.1
    ((ml.trans fb.movEq).mono (by omega))
  have hIx : SInv cur (fExit (db - 1) 0 s₀ sb') := ⟨hwx, hI₀.2.of_fr fx⟩
  obtain ⟨ek, hIk⟩ := push_spec (FB.fresh cur .own _) hIx (Nat.le_refl cur)
  obtain ⟨rk₀, hIk₀, fk₀⟩ := ihk hIk (by rw [ek, List.map_cons, fx.views, f₀.views]; exact hS.2) hk
  obtain ⟨-, hIk', fk⟩ := scope hwx ⟨rk₀, hIk₀, fk₀⟩ hpk
  refine ⟨?_, hIk', (f₀.trans (fx.trans fk)).mono (by omega)⟩
  have e₁ : absL (cur + 1) (St.toList (St.cons { FB.fresh (cur + 1) .shr tb.linear with
      view := p.wholeViewF st } (fAddLoan s₀ p.root ⟨false, p.path⟩))) =
      { BS.fresh .shr tb.linear with view := p.wholeView (absL cur (St.toList st)) } ::
        enterBlock (addLoan (absL cur (St.toList s₀)) p.root ⟨false, p.path⟩) := by
    rw [eb, ← el, ← enter_abs (hI₀.2.of_wd wl), ← (p.wholeViewF_eq cur hI.1).1]
    simp [FB.abs, FB.fresh, BS.fresh]
  rw [ek, absL_cons_fresh] at rk₀
  simp only [Exp.check, Option.bind_eq_bind, r₀, Option.bind_some]
  rw [← e₁, rb₀, Option.bind_some, pop_abs hIb₀.1 hpb, Option.bind_some, ex, rk₀,
    Option.bind_some, pop_abs hIk₀.1 hpk]

/-- The fast checker is sound on a mutable borrow, given that it is sound on the subterms. -/
theorem Exp.chkSound_borrowMut {varTypes : List Ty} {tb u v : Ty} (p : Place varTypes tb)
    (body : Exp fnSigs (tb :: varTypes) (.pair u tb)) (k : Exp fnSigs (u :: varTypes) v)
    (ihb : body.ChkSound) (ihk : k.ChkSound) : (Exp.borrowMut p body k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₀, h₀, sb, db, hb, sb', hpb, sk, dk, hk, sk', hpk, rfl, rfl⟩ := h
  simp only [Exp.sites, Sites.All.append] at hS
  obtain ⟨r₀, hI₀, f₀⟩ := (p.accessF_step cur (by decide) hI.1 h₀).1.out hI
  obtain ⟨hwl, el, ml, vl, wl⟩ := fAddLoan_spec cur p.root ⟨true, p.path⟩ hI₀.1
  have hIl : SInv (cur + 1) (fAddLoan s₀ p.root ⟨true, p.path⟩) :=
    ⟨hwl, (hI₀.2.of_wd wl).mono (Nat.le_succ cur)⟩
  obtain ⟨eb, hIb⟩ := push_spec { FB.fresh (cur + 1) .mut _ with view := p.wholeViewF st } hIl
    (Nat.le_refl _)
  obtain ⟨rb₀, hIb₀, fb₀⟩ := ihb hIb (by
    rw [eb, List.map_cons, vl, f₀.views, (p.wholeViewF_eq cur hI.1).2]; exact hS.1) hb
  obtain ⟨-, hIb', fb⟩ := scope hwl ⟨rb₀, hIb₀, fb₀⟩ hpb
  obtain ⟨hwx, ex, fx⟩ := fExit_spec cur (cur + 1) (db - 1) hI₀.1 hIb'.1
    ((ml.trans fb.movEq).mono (by omega))
  have hIx : SInv cur (fExit (db - 1) 0 s₀ sb') := ⟨hwx, hI₀.2.of_fr fx⟩
  obtain ⟨ek, hIk⟩ := push_spec (FB.fresh cur .own _) hIx (Nat.le_refl cur)
  obtain ⟨rk₀, hIk₀, fk₀⟩ := ihk hIk (by rw [ek, List.map_cons, fx.views, f₀.views]; exact hS.2) hk
  obtain ⟨-, hIk', fk⟩ := scope hwx ⟨rk₀, hIk₀, fk₀⟩ hpk
  refine ⟨?_, hIk', (f₀.trans (fx.trans fk)).mono (by omega)⟩
  have e₁ : absL (cur + 1) (St.toList (St.cons { FB.fresh (cur + 1) .mut tb.linear with
      view := p.wholeViewF st } (fAddLoan s₀ p.root ⟨true, p.path⟩))) =
      { BS.fresh .mut tb.linear with view := p.wholeView (absL cur (St.toList st)) } ::
        enterBlock (addLoan (absL cur (St.toList s₀)) p.root ⟨true, p.path⟩) := by
    rw [eb, ← el, ← enter_abs (hI₀.2.of_wd wl), ← (p.wholeViewF_eq cur hI.1).1]
    simp [FB.abs, FB.fresh, BS.fresh]
  rw [ek, absL_cons_fresh] at rk₀
  simp only [Exp.check, Option.bind_eq_bind, r₀, Option.bind_some]
  rw [← e₁, rb₀, Option.bind_some, pop_abs hIb₀.1 hpb, Option.bind_some, ex, rk₀,
    Option.bind_some, pop_abs hIk₀.1 hpk]

/-- The fast checker is sound on a borrow of the two components of a pair place, given that it is
sound on the subterms. The proof is that of `Exp.chkSound_borrowMut` with two binders pushed and
popped. -/
theorem Exp.chkSound_borrowMut2 {varTypes : List Ty} {tb u v : Ty} (p : Place varTypes (.pair tb tb))
    (body : Exp fnSigs (tb :: tb :: varTypes) (.pair u (.pair tb tb))) (k : Exp fnSigs (u :: varTypes) v)
    (ihb : body.ChkSound) (ihk : k.ChkSound) : (Exp.borrowMut2 p body k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₀, h₀, sb, db, hb, sb₁, hpb₁, sb', hpb, sk, dk, hk, sk', hpk, rfl, rfl⟩ := h
  simp only [Exp.sites, Sites.All.append] at hS
  -- the access and the loan, as in `chkSound_borrowMut`
  obtain ⟨r₀, hI₀, f₀⟩ := (p.accessF_step cur (by decide) hI.1 h₀).1.out hI
  obtain ⟨hwl, el, ml, vl, wl⟩ := fAddLoan_spec cur p.root ⟨true, p.path⟩ hI₀.1
  have hIl : SInv (cur + 1) (fAddLoan s₀ p.root ⟨true, p.path⟩) :=
    ⟨hwl, (hI₀.2.of_wd wl).mono (Nat.le_succ cur)⟩
  -- the two binders, pushed and popped in turn
  obtain ⟨ex₁, hIx₁⟩ := push_spec (FB.fresh (cur + 1) .mut tb.linear) hIl (Nat.le_refl _)
  obtain ⟨eb, hIb⟩ := push_spec (FB.fresh (cur + 1) .mut tb.linear) hIx₁ (Nat.le_refl _)
  obtain ⟨rb₀, hIb₀, fb₀⟩ := ihb hIb (by
    rw [eb, ex₁, List.map_cons, List.map_cons, vl, f₀.views]; exact hS.1) hb
  have a₁ := scope hIx₁.1 ⟨rb₀, hIb₀, fb₀⟩ hpb₁
  obtain ⟨-, hIb', fb⟩ := scope hwl a₁ hpb
  -- the continuation
  obtain ⟨hwx, ex, fx⟩ := fExit_spec cur (cur + 1) (db - 1 - 1) hI₀.1 hIb'.1
    ((ml.trans fb.movEq).mono (by omega))
  have hIx : SInv cur (fExit (db - 1 - 1) 0 s₀ sb') := ⟨hwx, hI₀.2.of_fr fx⟩
  obtain ⟨ek, hIk⟩ := push_spec (FB.fresh cur .own _) hIx (Nat.le_refl cur)
  obtain ⟨rk₀, hIk₀, fk₀⟩ := ihk hIk (by rw [ek, List.map_cons, fx.views, f₀.views]; exact hS.2) hk
  obtain ⟨-, hIk', fk⟩ := scope hwx ⟨rk₀, hIk₀, fk₀⟩ hpk
  refine ⟨?_, hIk', (f₀.trans (fx.trans fk)).mono (by omega)⟩
  have e₁ : absL (cur + 1) (St.toList (St.cons (FB.fresh (cur + 1) .mut tb.linear)
      (St.cons (FB.fresh (cur + 1) .mut tb.linear) (fAddLoan s₀ p.root ⟨true, p.path⟩)))) =
      BS.fresh .mut tb.linear :: BS.fresh .mut tb.linear ::
        enterBlock (addLoan (absL cur (St.toList s₀)) p.root ⟨true, p.path⟩) := by
    rw [eb, ex₁, ← el, ← enter_abs (hI₀.2.of_wd wl)]
    simp [FB.abs, FB.fresh, BS.fresh]
  rw [ek, absL_cons_fresh] at rk₀
  simp only [Exp.check, Option.bind_eq_bind, r₀, Option.bind_some]
  rw [← e₁, rb₀, Option.bind_some, pop_abs hIb₀.1 hpb₁, Option.bind_some, pop_abs a₁.2.1 hpb,
    Option.bind_some, ex, rk₀, Option.bind_some, pop_abs hIk₀.1 hpk]

/-- The fast checker is sound on a call with reference arguments to a callee checked on its own, given that it is sound on the subterms. -/
theorem Exp.chkSound_callRefB {varTypes ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop)
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os)
    (k : Exp fnSigs (r :: varTypes) u) (ih : k.ChkSound) :
    (Exp.callRefB name req body args k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨s₁, h₁, sk, dk, hk, sk', hp, rfl, rfl⟩ := h
  simp only [Exp.sites, Sites.All, Site.Ok] at hS
  obtain ⟨hw₁, r₁, m₁⟩ := args.useF_spec cur hI.1 h₁
  obtain ⟨hwx, ex, fx⟩ := fExit_spec cur cur args.dep hI.1 hw₁ m₁
  have hIx : SInv cur (fExit args.dep 0 st s₁) := ⟨hwx, hI.2.of_fr fx⟩
  obtain ⟨ek, hIk⟩ := push_spec (FB.fresh cur .own _) hIx (Nat.le_refl cur)
  obtain ⟨rk, hIk', fk⟩ := scope hwx
    (ih hIk (by rw [ek, List.map_cons, fx.views]; exact hS.2) hk) hp
  refine ⟨?_, hIk', fx.trans fk⟩
  simp only [Exp.check, Option.bind_eq_bind, r₁, Option.bind_some,
    args.binders_eq cur hI.1, hS.1, ↓reduceIte, ex, ← absL_cons_fresh, ← ek]
  exact rk

/-- The fast checker is sound on a loop, given that it is sound on the subterms. -/
theorem Exp.chkSound_loop {varTypes ts : List Ty} {sl u : Ty} (n : Nat) (cs : Carry varTypes ts)
    (init : Atom varTypes sl) (c : Exp fnSigs (.usize :: sl :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: sl :: varTypes) (.pair sl (.tup ts)))
    (k : Exp fnSigs (sl :: varTypes) u) (ihc : c.ChkSound) (ihb : body.ChkSound)
    (ihk : k.ChkSound) : (Exp.loop n cs init c body k).ChkSound := by
  intro cur st st' d hI hS h
  chk_step at h
  obtain ⟨hdis, s₁, h₁, s₂, h₂, sc, dc, hc, sb, db, hb, hq, sk, dk, hk, sk', hp, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true] at hq
  obtain ⟨⟨hq₁, hq₂⟩, hq₃⟩ := hq
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at hdis
  simp only [Exp.sites, Sites.All.append] at hS
  obtain ⟨r₁, hI₁, f₁⟩ := (init.useF_step cur hI.1 h₁).out hI
  obtain ⟨e₂, r₂, hwr⟩ := cs.useF_step cur hI₁.1 h₂
  subst s₂
  obtain ⟨ec₁, hIc₁⟩ := push_spec (FB.fresh cur .own _) (enter_inv hI₁) (Nat.le_succ cur)
  obtain ⟨ec, hIc⟩ := push_spec (FB.fresh cur .own false) hIc₁ (Nat.le_succ cur)
  obtain ⟨rc, hIc', fc⟩ := ihc hIc (by
    rw [ec, ec₁, List.map_cons, List.map_cons, f₁.views]; exact hS.1.1) hc
  have eqc := eq_of_topEq ⟨hIc'.1, fc, Nat.le_refl _⟩ ⟨hIc.1, Fr.refl dc _, Nat.le_refl _⟩ hq₁
  have hcw := (Carry.carryF_spec (cur + 1) false cs hI₁.1).1
  have hIcf : SInv (cur + 1) (cs.carryF (cur + 1) false s₁) :=
    ⟨hcw, cs.carryF_inv cur false hI₁.1 hI₁.2⟩
  obtain ⟨eb₁, hIb₁⟩ := push_spec (FB.fresh (cur + 1) .own _) hIcf (Nat.le_refl _)
  obtain ⟨eb, hIb⟩ := push_spec (FB.fresh (cur + 1) .own false) hIb₁ (Nat.le_refl _)
  obtain ⟨rb, hIb', fb⟩ := ihb hIb (by
    rw [eb, eb₁, List.map_cons, List.map_cons, cs.carryF_views _ _ hI₁.1, f₁.views]
    exact hS.1.2) hb
  rw [eb, eb₁] at fb
  obtain ⟨y₀, y₁, rest, esb⟩ : ∃ y₀ y₁ rest, St.toList sb = y₀ :: y₁ :: rest := by
    have := fb.1.length
    match hl : St.toList sb with
    | y₀ :: y₁ :: rest => exact ⟨y₀, y₁, rest, rfl⟩
    | [] => simp [hl] at this
    | [_] => simp [hl] at this
  rw [esb] at fb
  have fr := fb.tail.tail
  have hct := (Carry.carryF_spec (cur + 1) true cs hI₁.1).1
  have eqb : rest = St.toList (cs.carryF (cur + 1) true s₁) := by
    have := topEq_spec _ 2 0 hIb'.1 hct hq₂
    rw [esb] at this
    exact Fr.eq_of_take (d := max (db - 2) cs.dep) (fr.mono (by omega)) ((carry_fr cs (cur + 1) hI₁.1).mono (by omega))
      (by simpa using this)
  obtain ⟨ek, hIk⟩ := push_spec (FB.fresh cur .own _) hI₁ (Nat.le_refl cur)
  obtain ⟨rk, hIk', fk⟩ := scope hI₁.1
    (ihk hIk (by rw [ek, List.map_cons, f₁.views]; exact hS.2) hk) hp
  refine ⟨?_, hIk', (f₁.trans fk).mono (by omega)⟩
  have eci : absL (cur + 1) (St.toList (St.cons (FB.fresh cur .own false)
      (St.cons (FB.fresh cur .own sl.linear) s₁))) =
      { BS.fresh .own false with writable := false } :: { BS.fresh .own sl.linear with writable := false } ::
        enterBlock (absL cur (St.toList s₁)) := by
    rw [ec, ec₁, ← enter_abs hI₁.2]
    simp [FB.abs, FB.fresh, BS.fresh, absL]
  have ebi : absL (cur + 1) (St.toList (St.cons (FB.fresh (cur + 1) .own false)
      (St.cons (FB.fresh (cur + 1) .own sl.linear) (cs.carryF (cur + 1) false s₁)))) =
      BS.fresh .own false :: BS.fresh .own sl.linear :: carryIn cs.idxs 0 (absL cur (St.toList s₁)) := by
    have := carry_abs cs false hI₁.1 hI₁.2 hwr
    simp only [absL, Bool.false_eq_true, ↓reduceIte] at this
    rw [eb, eb₁]
    simp only [absL, List.map_cons, FB.abs_fresh, this]
  have hco := carry_abs cs true hI₁.1 hI₁.2 hwr
  simp only [↓reduceIte] at hco
  have hd₁ : y₁.done = true := by
    rw [St.get_eq 1 hIb'.1, esb] at hq₃; simpa using hq₃
  simp only [Exp.check, Option.bind_eq_bind]
  simp only [hdis, ↓reduceIte, r₁, Option.bind_some, r₂,
    ← eci, rc, ← ebi, rb, eqc, esb, beq_self_eq_true, List.map_cons,
    List.drop_succ_cons, List.drop_zero, eqb, hco, List.head?_cons,
    Option.all_some, FB.abs_done, hd₁, Bool.and_self, ← absL_cons_fresh, ← ek]
  exact rk

/-- The fast checker is sound. When `Exp.chk` accepts a term from a fast state that meets `SInv`,
and every callee at the term's call sites passes the checker, then `Exp.check` accepts the term
from the state that the fast state stands for and ends in the state that the result stands for,
the result meets `SInv`, and the term changed nothing but the `moved` flags of the first `d`
binders. The proof is by induction on the term, and each case composes the per-operation lemmas
of the sections above. -/
theorem Exp.chk_sound {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ {cur : Nat} {st st' : St} {d : Nat}, SInv cur st →
      Sites.All Site.Ok (e.sites ((St.toList st).map FB.view)) → e.chk cur st = some ⟨st', d⟩ →
      ChkAgrees cur d st st' (e.check (absL cur (St.toList st))) := by
  induction e with
  | atom a =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    exact (a.useF_step cur hI.1 hs).out hI
  | prim _ args =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    exact (args.useF_step cur hI.1 hs).out hI
  | ok a =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    exact (a.useF_step cur hI.1 hs).out hI
  | err a =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    exact (a.useF_step cur hI.1 hs).out hI
  | mk _ args =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    exact (args.useF_step cur hI.1 hs).out hI
  | guard g =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    exact (g.useF_step cur hI.1 hs).out hI
  | ext _ args =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨hn, s, hs, rfl, rfl⟩ := h
    simp only [Exp.check, hn, ↓reduceIte]
    exact (args.useF_step cur hI.1 hs).out hI
  | read p =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨hn, s, hs, rfl, rfl⟩ := h
    simp only [Exp.check, hn, Bool.false_eq_true, ↓reduceIte]
    exact (p.accessF_step cur (by decide) hI.1 hs).1.out hI
  | call _ args =>
    intro cur st st' d hI _ h
    chk_step at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    exact (args.useF_step cur hI.1 hs).out hI
  | callRef _ args k ih => exact Exp.chkSound_callRef _ args k ih
  | callB _ _ args =>
    intro cur st st' d hI hS h
    chk_step at h
    obtain ⟨s, hs, rfl, rfl⟩ := h
    simp only [Exp.sites, Sites.All, Site.Ok, and_true] at hS
    obtain ⟨he, hI', hf⟩ := (args.useF_step cur hI.1 hs).out hI
    refine ⟨?_, hI', hf⟩
    simp only [Exp.check, Option.bind_eq_bind, he, Option.bind_some, hS, ↓reduceIte]
  | let_ e₁ e₂ ih₁ ih₂ => exact Exp.chkSound_let_ e₁ e₂ ih₁ ih₂
  | ite c e₁ e₂ ih₁ ih₂ => exact Exp.chkSound_ite c e₁ e₂ ih₁ ih₂
  | match_ sc eE eO ihE ihO => exact Exp.chkSound_match_ sc eE eO ihE ihO
  | case sc _ eP eQ ihP ihQ => exact Exp.chkSound_case sc _ eP eQ ihP ihQ
  | extMut _ args k ih => exact Exp.chkSound_extMut _ args k ih
  | assign p a k ih => exact Exp.chkSound_assign p a k ih
  | put p i a k ih => exact Exp.chkSound_put p i a k ih
  | take p i k ih => exact Exp.chkSound_take p i k ih
  | @borrowShr _ tb _ _ p body k ihb ihk => exact Exp.chkSound_borrowShr p body k ihb ihk
  | @borrowMut _ tb _ _ p body k ihb ihk => exact Exp.chkSound_borrowMut p body k ihb ihk
  | @borrowMut2 _ tb _ _ p body k ihb ihk => exact Exp.chkSound_borrowMut2 p body k ihb ihk
  | callRefB _ _ body args k _ ih => exact Exp.chkSound_callRefB _ _ body args k ih
  | @loop _ _ sl _ n cs init c body k ihc ihb ihk => exact Exp.chkSound_loop n cs init c body k ihc ihb ihk


/-! ## Functions and programs -/

theorem St.ofList_inv (l : List FB) (h : ∀ b ∈ l, b.writeDepth = 0) : SInv 0 (St.ofList l) := by
  obtain ⟨e, hw⟩ := St.ofList_eq l
  exact ⟨hw, by rw [e]; intro b hb; simp [h b hb]⟩

/-- The checker accepts a body from the binders `l` when the fast checker does and the callees
at its call sites pass the checker. -/
theorem Exp.checkBody_of_chkBody {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (l : List FB)
    (hl : ∀ b ∈ l, b.writeDepth = 0) (h : e.chkBody (St.ofList l) = true)
    (hS : Sites.All Site.Ok (e.sites (l.map FB.view))) : checkBody e.check (absL 0 l) = true := by
  have hI := St.ofList_inv l hl
  obtain ⟨el, -⟩ := St.ofList_eq l
  unfold Exp.chkBody at h
  split at h
  · rename_i s d hc
    have := (e.chk_sound hI (by rw [el]; exact hS) hc).eq
    rw [el] at this
    unfold checkBody
    rw [this]
    show (absL 0 (St.toList s)).all BS.done = true
    rw [List.all_map]
    rw [St.all_eq] at h
    simpa [Function.comp_def] using h
  · cases h

theorem Exp.check_of_chk {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (l : List FB)
    (hl : ∀ b ∈ l, b.writeDepth = 0) (h : (e.chk 0 (St.ofList l)).isSome = true)
    (hS : Sites.All Site.Ok (e.sites (l.map FB.view))) : (e.check (absL 0 l)).isSome = true := by
  have hI := St.ofList_inv l hl
  obtain ⟨el, -⟩ := St.ofList_eq l
  obtain ⟨⟨s, d⟩, hc⟩ := Option.isSome_iff_exists.mp h
  have := (e.chk_sound hI (by rw [el]; exact hS) hc).eq
  rw [el] at this
  rw [this]; rfl

theorem St.ofCtx_list (varTypes : List Ty) :
    absL 0 (varTypes.map fun x : Ty => FB.fresh 0 .own x.linear) = initCtx varTypes := by
  simp [initCtx, Function.comp_def]

/-- A term passes the checker when the fast checker accepts it and its callees pass. -/
theorem Exp.wf_of_chk {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (h : e.chkWf = true)
    (hS : Sites.All Site.Ok (e.sites (varTypes.map fun _ => false))) : e.wf = true := by
  have := e.check_of_chk (varTypes.map fun x : Ty => FB.fresh 0 .own x.linear) (by simp [FB.fresh]) h
    (by simpa [Function.comp_def, FB.fresh] using hS)
  rwa [St.ofCtx_list] at this

/-- A function is well formed when the fast checker accepts its body and its callees pass. -/
theorem Fn.wf_of_chk {ps : List Ty} {r : Ty} (f : Fn fnSigs ps r) (h : f.body.chkBody (St.ofCtx ps) = true)
    (hS : Sites.All Site.Ok (f.body.sites (ps.map fun _ => false))) : f.wf = true := by
  have := f.body.checkBody_of_chkBody (ps.map fun x : Ty => FB.fresh 0 .own x.linear)
    (by simp [FB.fresh]) h (by simpa [Function.comp_def, FB.fresh] using hS)
  rwa [St.ofCtx_list] at this

theorem fRefL_abs : ∀ (ps : List Ty) (ms : List Mode) (vs : List Bool),
    absL 0 (fRefL ps ms vs) = refBinders ps ms vs
  | t :: ts, m :: ms, v :: vs => by
    simp only [fRefL, refBinders, List.map_cons, fRefL_abs ts ms vs]
    simp [FB.abs, FB.fresh, BS.fresh]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

theorem fRefL_wd : ∀ (ps : List Ty) (ms : List Mode) (vs : List Bool), ∀ b ∈ fRefL ps ms vs,
    b.writeDepth = 0
  | t :: ts, m :: ms, v :: vs, b, hb => by
    simp only [fRefL, List.mem_cons] at hb
    rcases hb with rfl | hb
    · rfl
    · exact fRefL_wd ts ms vs b hb
  | [], _, _, _, hb => by simp [fRefL] at hb
  | _ :: _, [], _, _, hb => by simp [fRefL] at hb
  | _ :: _, _ :: _, [], _, hb => by simp [fRefL] at hb

/-- A function with reference parameters is well formed for modes `ms` and slice-view flags
`vs` when the fast checker accepts its body and its callees pass. -/
theorem FnRef.wf_of_chk {ps os : List Ty} {r : Ty} (f : FnRef fnSigs ps os r) (ms : List Mode)
    (vs : List Bool) (h : f.body.chkBody (fRef ps ms vs) = true)
    (hS : Sites.All Site.Ok (f.body.sites ((fRefL ps ms vs).map FB.view))) : f.wf ms vs = true := by
  have := f.body.checkBody_of_chkBody (fRefL ps ms vs) (fRefL_wd ps ms vs) h hS
  rwa [fRefL_abs] at this

/-- `Exp.wf` of a function body follows from `checkBody`. -/
theorem Exp.wf_of_checkBody {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (h : checkBody e.check (initCtx varTypes) = true) : e.wf = true := by
  unfold checkBody at h
  unfold Exp.wf
  split at h
  · rename_i hc; rw [hc]; rfl
  · cases h

/-- The fast checker on a program's `step`, from its `&mut` root. -/
def Program.stepChk (p : Program) : Bool :=
  p.step.chkBody (St.ofList [FB.fresh 0 .mut p.State.linear])

/-- A program passes the checker when `init` does and the fast checker accepts `step`, whose
callees pass. -/
theorem Program.wf_of_chk (p : Program) (hi : p.init.wf = true) (hs : p.stepChk = true)
    (hS : Sites.All Site.Ok (p.step.sites [false])) : p.wf = true := by
  have := p.step.checkBody_of_chkBody [FB.fresh 0 .mut p.State.linear] (by simp [FB.fresh]) hs hS
  simp only [absL, List.map_cons, List.map_nil, FB.abs_fresh] at this
  simp [Program.wf, hi, this]

end Millipede
