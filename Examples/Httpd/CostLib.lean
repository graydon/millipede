module

public import Millipede.Core.CostContract
public import Millipede.Meta.SiteName
meta import Millipede.Core.CostContract
meta import Millipede.Meta.SiteName

@[expose] public section

/-!
# Static costs with some calls charged by their contracts

`Exp.costOv κ ov hb e` is the static cost `Exp.cost κ hb e` except that a call whose name `n` has
`ov n = some c` is charged `c` for its callee's body, so a bound on a function can charge each
call of a search by the bytes that the search covers. A function's cost contract then has the
form `(f.exp).costOv κ ov`, and a caller's own `costOv` charges a call of `f` the same expression,
since `costOv` goes into the bodies of the calls that `ov` leaves alone.
-/

namespace Millipede

/-- The static cost of a term, with the bodies of the calls named in `ov` charged as `ov` says. -/
def Exp.costOv (κ : CostModel) (ov : String → Option Nat) :
    {Γ : List Ty} → {t : Ty} → Hb → Exp Γ t → Nat
  | _, _, hb, .atom (t := t) _ => κ.atom + hb.atomW t * κ.word
  | _, _, hb, .let_ e₁ e₂ => κ.let_ + e₁.costOv κ ov .copy + e₂.costOv κ ov hb.up
  | _, _, hb, .ite _ e₁ e₂ => κ.ite + max (e₁.costOv κ ov hb) (e₂.costOv κ ov hb)
  | _, _, _, .prim p _ => p.cost κ
  | _, _, _, .call (ps := ps) (r := r) name body _ =>
    κ.call + (ctxWords ps + r.words) * κ.word + ((ov name).getD (body.costOv κ ov .copy))
  | _, _, _, .ok (ε := ε) (α := α) _ => κ.ctor + (Ty.result ε α).words * κ.word
  | _, _, _, .err (ε := ε) (α := α) _ => κ.ctor + (Ty.result ε α).words * κ.word
  | _, _, hb, .match_ (ε := ε) (α := α) _ eE eO =>
    κ.match_ + (Ty.result ε α).words * κ.word + max (eE.costOv κ ov hb.up) (eO.costOv κ ov hb.up)
  | _, _, _, .ext _ args => κ.ext + args.cost κ
  | _, _, hb, .extMut _ args k => κ.ext + args.cost κ + k.costOv κ ov hb.up
  | _, _, hb, .mk (ps := ps) (t := t) _ _ => κ.ctor + hb.mkW ps t * κ.word
  | _, _, _, .read (t := t) p => κ.mem + p.depth * κ.place + t.words * κ.word
  | _, _, hb, .assign (t := t) p _ k =>
    κ.mem + p.depth * κ.place + t.words * κ.word + k.costOv κ ov hb
  | _, _, hb, .case (t := t) _ _ eP eQ =>
    κ.match_ + t.words * κ.word + max (eP.costOv κ ov hb.up) (eQ.costOv κ ov hb.up)
  | _, _, hb, .put (t := t) p _ _ k =>
    κ.mem + (p.depth + 1) * κ.place + t.words * κ.word + k.costOv κ ov hb
  | _, _, hb, .take (t := t) (dflt := _) p _ k =>
    κ.mem + (p.depth + 1) * κ.place + t.words * κ.word + k.costOv κ ov hb.up
  | _, _, hb, .borrowShr p body k =>
    κ.ref + p.depth * κ.place + body.costOv κ ov .copy + k.costOv κ ov hb.up
  | _, _, hb, .borrowMut p body k =>
    κ.ref + p.depth * κ.place + body.costOv κ ov .split + k.costOv κ ov hb.up
  | _, _, hb, .callRef (os := os) name _ body args k =>
    κ.call + args.cost κ + ((ov name).getD (body.costOv κ ov (Hb.of !os.isEmpty))) +
      k.costOv κ ov hb.up
  | _, _, _, .guard g => κ.mem + g.depth * κ.place
  | _, _, hb, .loop (ts := ts) (s := s) n _ _ c body k =>
    κ.loop + s.words * κ.word +
      n * (κ.iter + s.words * κ.word + c.costOv κ ov .copy + body.costOv κ ov (Hb.of !ts.isEmpty)) +
      k.costOv κ ov hb.up

/-- With nothing charged by a contract, `costOv` is the static cost. -/
theorem Exp.costOv_none (κ : CostModel) {Γ : List Ty} {t : Ty} (hb : Hb) (e : Exp Γ t) :
    e.costOv κ (fun _ => none) hb = e.cost κ hb := by
  induction e generalizing hb <;> simp_all [Exp.costOv, Exp.cost]

/-- Whether a call of an instance of the definition `n` occurs in a term or in the body of a call
it makes. -/
def Exp.mentions (n : String) : {Γ : List Ty} → {t : Ty} → Exp Γ t → Bool
  | _, _, .let_ e₁ e₂ => e₁.mentions n || e₂.mentions n
  | _, _, .ite _ e₁ e₂ => e₁.mentions n || e₂.mentions n
  | _, _, .call name body _ => siteBase name == n || body.mentions n
  | _, _, .match_ _ eE eO => eE.mentions n || eO.mentions n
  | _, _, .extMut _ _ k => k.mentions n
  | _, _, .assign _ _ k => k.mentions n
  | _, _, .case _ _ eP eQ => eP.mentions n || eQ.mentions n
  | _, _, .put _ _ _ k => k.mentions n
  | _, _, .take (dflt := _) _ _ k => k.mentions n
  | _, _, .borrowShr _ body k => body.mentions n || k.mentions n
  | _, _, .borrowMut _ body k => body.mentions n || k.mentions n
  | _, _, .callRef name _ body _ k => siteBase name == n || body.mentions n || k.mentions n
  | _, _, .loop _ _ _ c body k => c.mentions n || body.mentions n || k.mentions n
  | _, _, _ => false

theorem takeWhile_append_stop {α : Type} (p : α → Bool) (l r : List α) (a : α) (ha : p a = false) :
    (l ++ a :: r).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp [List.takeWhile, ha]
  | cons x l ih => simp only [List.cons_append, List.takeWhile]; split <;> simp_all

/-- An instance of a definition has the definition's name before its keys. -/
theorem siteBase_instName (b : String) (ks : List String) : siteBase (instName b ks) = siteBase b := by
  induction ks generalizing b with
  | nil => rfl
  | cons k ks ih =>
    simp only [instName, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [siteBase, String.toList_append]
    rw [List.append_assoc]
    exact congrArg _ (takeWhile_append_stop _ _ _ _ (by decide))

/-- Charge the calls of every instance of the definition `n` as `c`, and no others. -/
def ovAt (n : String) (c : Nat) : String → Option Nat :=
  fun m => if siteBase m = n then some c else none

/-- A term that makes no call named `n` costs its static cost. -/
theorem Exp.costOv_ovAt_of_mentions (κ : CostModel) (n : String) (c : Nat) {Γ : List Ty} {t : Ty}
    (hb : Hb) (e : Exp Γ t) (h : e.mentions n = false) : e.costOv κ (ovAt n c) hb = e.cost κ hb := by
  induction e generalizing hb <;> simp_all [Exp.mentions, Exp.costOv, Exp.cost, ovAt]

/-- `costOv` grows with the charge of the calls it names. -/
theorem Exp.costOv_mono (κ : CostModel) (n : String) {c c' : Nat} (h : c ≤ c') {Γ : List Ty} {t : Ty}
    (hb : Hb) (e : Exp Γ t) : e.costOv κ (ovAt n c) hb ≤ e.costOv κ (ovAt n c') hb := by
  induction e generalizing hb with
  | @loop _ ts s _ n cs init c body k ihc ihb ihk =>
    simp only [Exp.costOv]
    have := Nat.mul_le_mul_left n (Nat.add_le_add
      (Nat.add_le_add_left (ihc .copy) (κ.iter + s.words * κ.word)) (ihb (Hb.of !ts.isEmpty)))
    have := ihk hb.up
    omega
  | _ => simp_all [Exp.costOv, ovAt] <;> (try split) <;> grind

/-- The static cost of `e.withCount m` grows with `m`. -/
theorem Exp.withCount_cost_mono (κ : CostModel) {a b : Nat} (h : a ≤ b) {Γ : List Ty} {t : Ty}
    (hb : Hb) (e : Exp Γ t) : (e.withCount a).cost κ hb ≤ (e.withCount b).cost κ hb := by
  induction e generalizing hb with
  | let_ e₁ e₂ _ ih₂ => simp only [Exp.withCount, Exp.cost]; have := ih₂ hb.up; omega
  | @loop _ ts s _ n cs init c body k =>
    simp only [Exp.withCount, Exp.cost]
    have := Nat.mul_le_mul_right
      (κ.iter + s.words * κ.word + c.cost κ .copy + body.cost κ (Hb.of !ts.isEmpty)) h
    omega
  | _ => simp [Exp.withCount]

/-- The most calls named `n` that one run of a term can make, with a loop's count multiplying its
body's. -/
def Exp.occ (n : String) : {Γ : List Ty} → {t : Ty} → Exp Γ t → Nat
  | _, _, .let_ e₁ e₂ => e₁.occ n + e₂.occ n
  | _, _, .ite _ e₁ e₂ => max (e₁.occ n) (e₂.occ n)
  | _, _, .call name body _ => if siteBase name = n then 1 else body.occ n
  | _, _, .match_ _ eE eO => max (eE.occ n) (eO.occ n)
  | _, _, .extMut _ _ k => k.occ n
  | _, _, .assign _ _ k => k.occ n
  | _, _, .case _ _ eP eQ => max (eP.occ n) (eQ.occ n)
  | _, _, .put _ _ _ k => k.occ n
  | _, _, .take (dflt := _) _ _ k => k.occ n
  | _, _, .borrowShr _ body k => body.occ n + k.occ n
  | _, _, .borrowMut _ body k => body.occ n + k.occ n
  | _, _, .callRef name _ body _ k => (if siteBase name = n then 1 else body.occ n) + k.occ n
  | _, _, .loop m _ _ c body k => m * (c.occ n + body.occ n) + k.occ n
  | _, _, _ => 0

/-- Raising the charge of the calls named `n` by `δ` raises `costOv` by at most `δ` for each of
them that a run can make. -/
theorem Exp.costOv_ovAt_add (κ : CostModel) (n : String) (c δ : Nat) {Γ : List Ty} {t : Ty}
    (hb : Hb) (e : Exp Γ t) :
    e.costOv κ (ovAt n (c + δ)) hb ≤ e.costOv κ (ovAt n c) hb + e.occ n * δ := by
  induction e generalizing hb with
  | @loop _ ts s _ m cs init cc body k ihc ihb ihk =>
    simp only [Exp.costOv, Exp.occ]
    have h1 := Nat.mul_le_mul_left m (Nat.add_le_add
      (Nat.add_le_add_left (ihc .copy) (κ.iter + s.words * κ.word)) (ihb (Hb.of !ts.isEmpty)))
    have := ihk hb.up
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at h1 this ⊢
    omega
  | ite _ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.costOv, Exp.occ]
    have := ih₁ hb; have := ih₂ hb
    have := Nat.mul_le_mul_right δ (Nat.le_max_left (e₁.occ n) (e₂.occ n))
    have := Nat.mul_le_mul_right δ (Nat.le_max_right (e₁.occ n) (e₂.occ n))
    omega
  | match_ _ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.costOv, Exp.occ]
    have := ih₁ hb.up; have := ih₂ hb.up
    have := Nat.mul_le_mul_right δ (Nat.le_max_left (e₁.occ n) (e₂.occ n))
    have := Nat.mul_le_mul_right δ (Nat.le_max_right (e₁.occ n) (e₂.occ n))
    omega
  | case _ _ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.costOv, Exp.occ]
    have := ih₁ hb.up; have := ih₂ hb.up
    have := Nat.mul_le_mul_right δ (Nat.le_max_left (e₁.occ n) (e₂.occ n))
    have := Nat.mul_le_mul_right δ (Nat.le_max_right (e₁.occ n) (e₂.occ n))
    omega
  | _ =>
    simp only [Exp.costOv, Exp.occ, ovAt, Nat.add_mul] at * <;> (try split) <;>
      (try simp only [Option.getD_some, Option.getD_none, Nat.one_mul] at *) <;>
      (try split at *) <;> grind
/-- The steps of a loop bounded by a potential `Φ` of its state: when each iteration that runs costs
at most what it lowers `Φ` by, the loop takes at most `Φ` of its first state and a last test of the
condition. -/
theorem loopExec_steps_pot {σ : Type} (κ : CostModel) (cond : UInt64 → σ → World → Out Bool)
    (body : UInt64 → σ → World → Out σ) (kc : Nat) (Φ : σ → Nat)
    (hc : ∀ i a w, (cond i a w).steps ≤ kc)
    (hstep : ∀ i a w, (cond i a w).val = true →
      κ.iter + kc + (body i a (cond i a w).world).steps + Φ (body i a (cond i a w).world).val ≤ Φ a) :
    ∀ n i acc w, (loopExec κ cond body n i acc w).steps ≤ Φ acc + κ.iter + kc := by
  intro n
  induction n with
  | zero => intro i acc w; simp [loopExec]
  | succ n ih =>
    intro i acc w
    simp only [loopExec]
    have hci := hc (UInt64.ofNat i) acc w
    cases hcv : (cond (UInt64.ofNat i) acc w).val with
    | false => simp only; omega
    | true =>
      simp only
      have := hstep (UInt64.ofNat i) acc w hcv
      have := ih (i + 1) (body (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).world).val
        (body (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).world).world
      omega

/-- The steps of a loop term bounded by a potential `Φ` of the accumulator and the carried
variables, by `loopExec_steps_pot`: each iteration that runs costs at most what it lowers `Φ` by. -/
theorem Exp.loop_steps_pot {Γ ts : List Ty} {s u : Ty} (ω : Oracle) (κ : CostModel) (hb : Hb)
    (n : Nat) (cs : Carry Γ ts) (init : Atom Γ s) (c : Exp (.u64 :: s :: Γ) .bool)
    (body : Exp (.u64 :: s :: Γ) (.pair s (.tup ts))) (k : Exp (s :: Γ) u) (env : Env Γ)
    (w : World) (Φ : s.carrier × (Ty.tup ts).carrier → Nat)
    (hstep : ∀ i st w,
      (c.exec ω κ .copy (.cons i (.cons st.1 (cs.set env st.2))) w).val = true →
      κ.iter + s.words * κ.word + c.cost κ .copy +
        (body.exec ω κ (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2)))
          (c.exec ω κ .copy (.cons i (.cons st.1 (cs.set env st.2))) w).world).steps +
        Φ (body.exec ω κ (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2)))
          (c.exec ω κ .copy (.cons i (.cons st.1 (cs.set env st.2))) w).world).val ≤ Φ st) :
    ((Exp.loop n cs init c body k).exec ω κ hb env w).steps ≤
      κ.loop + s.words * κ.word + Φ (init.denote env, cs.get env) +
        (κ.iter + s.words * κ.word + c.cost κ .copy) + k.cost κ hb.up := by
  simp only [Exp.exec]
  have hl := loopExec_steps_pot { κ with iter := κ.iter + s.words * κ.word }
    (fun i st w => c.exec ω κ .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
    (fun i st w => body.exec ω κ (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
    (c.cost κ .copy) Φ (fun _ _ _ => Exp.exec_steps_le _ _ _ _ _) hstep
    n 0 (init.denote env, cs.get env) w
  have hk := Exp.exec_steps_le ω κ (hb := hb.up) k
  generalize (loopExec _ _ _ n 0 _ w) = r at hl ⊢
  have := hk (.cons r.val.1 (cs.set env r.val.2)) r.world
  simp only at hl
  omega

end Millipede

/-- Unfolds the steps of a term and its `costOv` bound one construct at a time, with the values
of calls rewritten by the lemmas given. -/
macro "cost_unfold" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Millipede.Exp.exec, Millipede.Exp.exec_val, Millipede.Exp.exec_world,
    Millipede.Exp.costOv, Millipede.RArgs.denote, Millipede.RArgs.writeBack, Millipede.Args.denote,
    Millipede.Atom.denote, Millipede.Env.get, Millipede.Place.get, Millipede.Prim.denote,
    Millipede.ovAt, Millipede.siteBase_instName, ne_eq, not_false_eq_true,
    Option.getD_some, Option.getD_none, Millipede.Hb.of, Bool.not_true, Bool.not_false,
    List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ite_true, ite_false,
    Millipede.Hb.up_copy, Millipede.RArgs.cost, Millipede.Prim.cost,
    Millipede.RArgs.depth, Millipede.RArgs.refs, Millipede.RArgs.ownWords, Millipede.Place.depth,
    Millipede.Place.set, Millipede.Env.set_here, Millipede.Env.set_there,
    $ls,*] <;>
    try simp only [Millipede.siteBase, String.reduceToList, Char.reduceBNe, Bool.and_self,
      List.takeWhile_cons_of_pos, List.takeWhile_nil, String.ofList_cons, String.reduceSingleton,
      String.ofList_nil, String.append_empty, String.reduceAppend, String.reduceEq, ite_true,
      ite_false, Option.getD_some, Option.getD_none])

/-- Splits the paths of an unfolded term and closes each by `omega` with the bounds in context. -/
macro "cost_close" : tactic =>
  `(tactic| (repeat' split) <;>
    (simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at * <;> omega))

/-- `cost_close` with `grind`, which also bounds the calls left by their static costs. -/
macro "cost_close_grind" : tactic =>
  `(tactic| (repeat' split) <;>
    (simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at * <;> grind [Millipede.Exp.exec_steps_le]))
