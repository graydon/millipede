module

public import Millipede.Link.OpenLocal
public import Millipede.Object.Renumber

@[expose] public section

/-!
# A module's functions inside a larger program

Modules compiled one at a time are put together into one program, in which each module's
functions follow those of the modules before it and each call names its callee's number in that
program. A function of a module then runs, in the program's open semantics, as it runs in the
module's own view. `Glued P Q I J π B D` states the correspondence: program `Q` holds each
function of `P` that is not an import at its number `π i`, with its calls renamed, and each import
that such a function calls is an import of `Q` at its new number, which answers with the program's
region base as the view's import answers with the view's. The view's data region is the `P.mem` bytes at `B`, which lie inside the program's
region at `D`, and when `B` differs from `D` no function of the view reads the region's address.

`orun_glued` shows that each state of an open run of `P` from one of its own functions, renumbered,
is a state of the open run of `Q`, and `oreturns_glued` that an open call of `P` that returns is
an open call of `Q` that returns with the same outcome and clock. In the program that the modules
make together, the imports of a module are the functions of the modules before it, and
`orun_closed` then turns the open run of `Q` into its closed run.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-- Import `im'`, called with region base `D`, has the outcome and the cost of import `im` called
with region base `B` (proof-only). An import that reads its region base from an argument word
does not depend on the caller's region base, so the same import agrees with itself across two
bases. -/
def Imp.Agree (B D : UInt64) (im im' : Imp) : Prop :=
  ∀ ω vs h w, im'.mean ω D vs h w = im.mean ω B vs h w ∧ im'.cost ω D vs h w = im.cost ω B vs h w

/-- Import maps `I` and `J` agree at `g` and `g'` across the region bases `B` and `D`: both are
functions of their programs, or both are imports that agree (proof-only). -/
def ImpsAgree (B D : UInt64) (I J : ImpMap) (g g' : Nat) : Prop :=
  (I g = none ∧ J g' = none) ∨ ∃ im im', I g = some im ∧ J g' = some im' ∧ Imp.Agree B D im im'

/-- Import `im` with its region base fixed at `B`: whatever base the caller's semantics passes, it
answers as `im` called with `B`. A module's view runs an export with the export's region base, and
the program that holds the view runs it with the program's base, so the program answers the view's
import calls with the view's base fixed. -/
def Imp.at (im : Imp) (B : UInt64) : Imp :=
  ⟨fun ω _ => im.mean ω B, fun ω _ => im.cost ω B, im.stack⟩

theorem Imp.agree_at (im : Imp) (B D : UInt64) : Imp.Agree B D im (im.at B) :=
  fun _ _ _ _ => ⟨rfl, rfl⟩

theorem Imp.Agree.exec {B D : UInt64} {im im' : Imp} (h : Imp.Agree B D im im') (ω : Oracle)
    (args : List Operand) (d : Nat) (s : State) : im'.exec D ω args d s = im.exec B ω args d s := by
  obtain ⟨h1, h2⟩ := h ω (args.map (Operand.eval s.frame)) s.mem s.world
  simp only [X64.Imp.exec, h1, h2]

/-- Program `Q` with the imports `J` and the data region at `D` holds the functions of program `P`
with the imports `I` and the data region at `B`, renumbered by `π` (proof-only). Each function `i`
of `P` that is not an import sits at `π i` in `Q` with its calls renamed, and each callee of such a
function is an import of `Q` at its new number exactly when it is one of `P`, and the two imports
agree across the region bases `B` and `D`. The `P.mem` bytes at `B` lie in the `Q.mem` bytes at `D`, and when `B` is not `D`
no function of `P` that is not an import reads the region's address. -/
structure Glued (P Q : Lin.Prog) (I J : ImpMap) (π : Nat → Nat) (B D : UInt64) : Prop where
  funs : ∀ i fn, I i = none → P.funs[i]? = some fn → ∃ n, Q.funs[π i]? = some (fn.renN π n)
  calls : ∀ i fn, I i = none → P.funs[i]? = some fn → ∀ g args d, Instr.call g args d ∈ fn.code →
    ImpsAgree B D I J g (π g)
  low : D.toNat ≤ B.toNat
  high : B.toNat + P.mem ≤ D.toNat + Q.mem
  base : B = D ∨ ∀ i fn, I i = none → P.funs[i]? = some fn → ∀ x, Instr.base x ∉ fn.code

/-- The running function and every suspended function of `s` are functions of the program, not
imports. -/
def OwnState (I : ImpMap) (s : State) : Prop :=
  I s.fn = none ∧ ∀ a ∈ s.stack, I a.fn = none

theorem inDataN_mono {B D a : UInt64} {M N n : Nat} (hl : D.toNat ≤ B.toNat)
    (hh : B.toNat + M ≤ D.toNat + N) (h : Lin.inDataN B M a n = true) :
    Lin.inDataN D N a n = true := by
  simp only [Lin.inDataN, decide_eq_true_eq] at h ⊢
  omega

theorem extMemOk_mono {B D : UInt64} {M N : Nat} {fr : Frame} (hl : D.toNat ≤ B.toNat)
    (hh : B.toNat + M ≤ D.toNat + N) :
    ∀ as, Lin.extMemOk B M fr as = true → Lin.extMemOk D N fr as = true
  | [], _ => rfl
  | .mem _ _ :: as, h | .outMem _ _ :: as, h => by
    simp only [Lin.extMemOk, Bool.and_eq_true] at h ⊢
    exact ⟨inDataN_mono hl hh h.1, extMemOk_mono hl hh as h.2⟩
  | .word _ :: as, h | .bytes _ :: as, h | .out _ :: as, h => by
    simp only [Lin.extMemOk] at h ⊢; exact extMemOk_mono hl hh as h

/-- An access inside a data region is inside every region that contains it. -/
theorem memOk_mono {B D : UInt64} {M N : Nat} {fr : Frame} (hl : D.toNat ≤ B.toNat)
    (hh : B.toNat + M ≤ D.toNat + N) {i : Instr} (h : i.memOk B M fr = true) :
    i.memOk D N fr = true := by
  cases i <;> simp only [Lin.Instr.memOk] at h ⊢
  case load => exact inDataN_mono hl hh h
  case store => exact inDataN_mono hl hh h
  case ext => exact extMemOk_mono hl hh _ h

/-- An instruction other than `base` executes alike under every region base. -/
theorem exec_noBase {κ : CostModel} {B D : UInt64} {ω : Oracle} {fn : Lin.Fn} {i : Instr}
    (hi : ∀ x, i ≠ .base x) (s : State) : Lin.exec κ D ω fn i s = Lin.exec κ B ω fn i s := by
  cases i <;> try rfl
  exact absurd rfl (hi _)

namespace Glued

variable {P Q : Lin.Prog} {I J : ImpMap} {π : Nat → Nat} {B D : UInt64}

/-- A step of Lin keeps the running function and the suspended ones functions of the program,
when calls of imports are taken out. -/
theorem exec_own {κ : CostModel} {ω : Oracle} {fn : Lin.Fn} {i : Instr} {s s' : State}
    (hs : OwnState I s) (hc : ∀ g args d, i = .call g args d → I g = none)
    (h : Lin.exec κ B ω fn i s = some s') : OwnState I s' := by
  cases i <;> simp only [Lin.exec, Option.some.injEq] at h
  case call g args d =>
    subst h
    refine ⟨hc g args d rfl, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hs.1
    · exact hs.2 a ha
  case ret =>
    split at h
    · cases h
    · rename_i a st hst
      cases h
      exact ⟨hs.2 a (by simp [hst]), fun x hx => hs.2 x (by simp [hst, hx])⟩
  all_goals (subst h; exact hs)

/-- One step of the open semantics of `P` from a state of its own functions is matched, under
the renumbering, by one step of the open semantics of `Q`. -/
theorem ostep (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} {s s' : State}
    (hs : OwnState I s) (h : ostep κ B P I ω s = some s') :
    OwnState I s' ∧ ostep κ D Q J ω (s.ren π) = some (s'.ren π) := by
  unfold X64.ostep at h ⊢
  by_cases hw : s.world.halted = true
  · simp only [hw, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hs, by simp [Lin.State.ren, hw]⟩
  have hw' : s.world.halted = false := Bool.eq_false_iff.2 hw
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Lin.State.ren, hw, Bool.false_eq_true, ↓reduceIte]
  cases himp : impAt P I s with
  | some x =>
    obtain ⟨im, args, d⟩ := x
    rw [himp] at h
    cases h
    obtain ⟨fn, g, hf, hc, hI⟩ := impAt_eq_some.1 himp
    obtain ⟨n, hq⟩ := G.funs _ _ hs.1 hf
    obtain ⟨im', hJ, hA⟩ : ∃ im', J (π g) = some im' ∧ Imp.Agree B D im im' := by
      rcases G.calls _ _ hs.1 hf g args d (List.mem_of_getElem? hc) with ⟨h0, -⟩ | ⟨a, b, ha, hb, hab⟩
      · rw [hI] at h0; cases h0
      · rw [hI] at ha; cases ha; exact ⟨b, hb, hab⟩
    have : impAt Q J { s with fn := π s.fn, stack := s.stack.map (Lin.Act.ren π) } =
        some (im', args, d) :=
      impAt_eq_some.2 ⟨_, π g, hq, by simp [Lin.Fn.renN, hc, Lin.Instr.ren], hJ⟩
    rw [this]
    refine ⟨hs, ?_⟩
    have := hA.exec ω args d { s with fn := π s.fn, stack := s.stack.map (Lin.Act.ren π) }
    simp only [this]; rfl
  | none =>
    rw [himp] at h
    obtain ⟨fn, i, hf, hi, hm, he⟩ := step_inv hw' h
    obtain ⟨n, hq⟩ := G.funs _ _ hs.1 hf
    have hcall : ∀ g args d, i = .call g args d → I g = none := by
      intro g args d hgi
      subst hgi
      cases hg : I g with
      | none => rfl
      | some im =>
        have := impAt_eq_some.2 ⟨fn, g, hf, hi, hg⟩
        rw [himp] at this; cases this
    have hq' : impAt Q J { s with fn := π s.fn, stack := s.stack.map (Lin.Act.ren π) } = none := by
      cases i with
      | call g args d =>
        have hJ : J (π g) = none := by
          rcases G.calls _ _ hs.1 hf g args d (List.mem_of_getElem? hi) with ⟨-, h0⟩ | ⟨a, -, ha, -⟩
          · exact h0
          · rw [hcall g args d rfl] at ha; cases ha
        simp [impAt, hq, Lin.Fn.renN, hi, Lin.Instr.ren, hJ]
      | _ => simp [impAt, hq, Lin.Fn.renN, hi, Lin.Instr.ren]
    rw [hq']
    have hex : Lin.exec κ D ω fn i s = some s' := by
      rcases G.base with hBD | hnb
      · rw [← hBD]; exact he
      · rw [exec_noBase (B := B) (fun x hx => hnb _ _ hs.1 hf x (hx ▸ List.mem_of_getElem? hi))]
        exact he
    refine ⟨exec_own hs hcall he, ?_⟩
    have hstep := Lin.step_fetch (κ := κ) (D := D) (ω := ω)
      (s := s.ren π) (fn := fn.renN π n) (i := i.ren π) hw' hq
      (by simp [Lin.Fn.renN, Lin.State.ren, hi])
      (by rw [Lin.Instr.memOk_ren]; exact memOk_mono G.low G.high hm)
    simp only [Lin.State.ren] at hstep
    rw [hstep]
    have := Lin.exec_ren π n κ D ω fn i s
    rw [hex] at this
    exact this

/-- An open run of `P` from a state of its own functions is, renumbered, an open run of `Q`. -/
theorem orun (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} :
    ∀ (n : Nat) {s s' : State}, OwnState I s → (osem κ B P I).run ω s n = some s' →
      OwnState I s' ∧ (osem κ D Q J).run ω (s.ren π) n = some (s'.ren π)
  | 0, _, _, hs, h => by cases h; exact ⟨hs, rfl⟩
  | n + 1, s, s', hs, h => by
    rw [Sem.run_succ] at h ⊢
    cases h₁ : X64.ostep κ B P I ω s with
    | none => change (X64.ostep κ B P I ω s).bind _ = _ at h; rw [h₁] at h; cases h
    | some s₁ =>
      change (X64.ostep κ B P I ω s).bind _ = _ at h
      rw [h₁, Option.bind_some] at h
      obtain ⟨hs₁, hq⟩ := G.ostep hs h₁
      have hq' : (osem κ D Q J).step ω (s.ren π) = some (s₁.ren π) := hq
      rw [hq', Option.bind_some]
      exact G.orun n hs₁ h

/-- An open call of a function of `P` that returns is an open call of its function in `Q` that
returns with the same outcome and clock. -/
theorem oreturns (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} {g : Nat} (hg : I g = none)
    {f : Frame} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (hr : OReturns κ B P I ω g f h w o clk) : OReturns κ D Q J ω (π g) f h w o clk := by
  obtain ⟨n, s, hrun, hclk, hmem, hwo, hend⟩ := hr
  obtain ⟨hown, hq⟩ := G.orun n (s := linEntry g f h w) ⟨hg, by simp [linEntry]⟩ hrun
  refine ⟨n, s.ren π, hq, hclk, hmem, hwo, ?_⟩
  rcases hend with hh | ⟨fn, hst, hf, hi, hrets⟩
  · exact .inl hh
  · obtain ⟨m, hq'⟩ := G.funs _ _ hown.1 hf
    refine .inr ⟨fn.renN π m, by simp [Lin.State.ren, hst], hq', ?_, hrets⟩
    simp [Lin.Fn.renN, Lin.State.ren, hi, Lin.Instr.ren]


/-- The function at `π i` in `Q` is the renamed function `i` of `P`, so a call there is a renamed
call of `P`. -/
theorem call_ren {i : Nat} {fn0 fn : Lin.Fn} {m : String} {π : Nat → Nat} {Q : Lin.Prog}
    (hq : Q.funs[π i]? = some (fn0.renN π m)) (hf : Q.funs[π i]? = some fn) {pc G' : Nat}
    {args : List Operand} {d : Nat} (hc : fn.code[pc]? = some (.call G' args d)) :
    ∃ g', fn0.code[pc]? = some (.call g' args d) ∧ π g' = G' := by
  rw [hq] at hf; cases hf
  simp only [Lin.Fn.renN, List.getElem?_map, Option.map_eq_some_iff] at hc
  obtain ⟨i0, h0, he⟩ := hc
  cases i0 <;> simp [Lin.Instr.ren] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨_, h0, rfl⟩

/-- A running state that takes a step of the open semantics runs a function of the program. -/
theorem ostep_funs {κ : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {ω : Oracle}
    {s s' : State} (hw : s.world.halted = false) (h : X64.ostep κ D P I ω s = some s') :
    ∃ fn, P.funs[s.fn]? = some fn := by
  unfold X64.ostep at h
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  cases himp : impAt P I s with
  | some x =>
    obtain ⟨im, args, d⟩ := x
    obtain ⟨fn, -, hf, -⟩ := impAt_eq_some.1 himp
    exact ⟨fn, hf⟩
  | none =>
    rw [himp] at h
    obtain ⟨fn, -, hf, -⟩ := step_inv hw h
    exact ⟨fn, hf⟩

/-- Every call of an import in the open run of `Q` from the renumbered entry of an open call of `P`
that returns is answered, when every call of an import in the open run of `P` is answered at its
renumbered callee. Up to the call's return the run of `Q` is the renumbered run of `P`, and
after it the run of `Q` takes no further step or stays halted. -/
theorem answered (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} {g : Nat} (hg : I g = none)
    {f : Frame} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (hr : OReturns κ B P I ω g f h w o clk)
    (HV : ∀ k y fn g' args d im, (osem κ B P I).run ω (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (π g') = some im →
      im.Answers κ D Q ω (π g') (args.map (Operand.eval y.frame)) y.mem y.world) :
    AnsweredFrom κ D Q J ω (linEntry (π g) f h w) := by
  intro k x fn G' args d im hk hxw hf hc hJ
  obtain ⟨n, s, hrun, -, -, -, hend⟩ := hr
  have hent : (linEntry g f h w).ren π = linEntry (π g) f h w := by
    simp [linEntry, Lin.State.ren]
  have h0 : OwnState I (linEntry g f h w) := ⟨hg, by simp [linEntry]⟩
  -- the state `x` is a renamed state `y` of `P`'s run that steps, or the run's last state
  obtain ⟨k', y, hy, rfl, hstep⟩ : ∃ k' y, (osem κ B P I).run ω (linEntry g f h w) k' = some y ∧
      x = y.ren π ∧ ((∃ y', X64.ostep κ B P I ω y = some y') ∨ y = s) := by
    rcases Nat.lt_or_ge k n with hkn | hnk
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
        (Sem.run_isSome_of_le (Nat.succ_le_of_lt hkn) (by rw [hrun]; rfl))
      obtain ⟨y₁, hy₁⟩ : ∃ y₁, (osem κ B P I).run ω (linEntry g f h w) k = some y₁ :=
        Option.isSome_iff_exists.1 (Sem.run_isSome_of_le (Nat.le_succ k) (by rw [hy]; rfl))
      have hq := (G.orun k h0 hy₁).2
      rw [hent, hk] at hq
      refine ⟨k, y₁, hy₁, (Option.some.inj hq), .inl ?_⟩
      rw [Sem.run_succ_right, hy₁, Option.bind_some] at hy
      exact ⟨y, hy⟩
    · have hq := (G.orun n h0 hrun).2
      rw [hent] at hq
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hnk
      rw [Sem.run_add_of hq] at hk
      have hfin : OFinal Q (s.ren π) := by
        rcases hend with hh | ⟨fn1, hst, hf1, hi1, -⟩
        · exact .inl hh
        · obtain ⟨m, hq1⟩ := G.funs _ _ (G.orun n h0 hrun).1.1 hf1
          exact .inr ⟨_, by simp [Lin.State.ren, hst], hq1,
            by simp [Lin.Fn.renN, Lin.State.ren, hi1, Lin.Instr.ren]⟩
      exact ⟨n, s, hrun, orun_from_final hfin hk, .inr rfl⟩
  have hown := (G.orun k' h0 hy).1
  have hyw : y.world.halted = false := hxw
  obtain ⟨fn0, hf0⟩ : ∃ fn0, P.funs[y.fn]? = some fn0 := by
    rcases hstep with ⟨y', hy'⟩ | rfl
    · exact ostep_funs hyw hy'
    · rcases hend with hh | ⟨fn1, -, hf1, -⟩
      · rw [hh] at hyw; cases hyw
      · exact ⟨fn1, hf1⟩
  obtain ⟨m, hq0⟩ := G.funs _ _ hown.1 hf0
  obtain ⟨g', hc0, rfl⟩ := call_ren hq0 hf hc
  exact HV k' y fn0 g' args d im hy hyw hf0 hc0 hJ

/-- Every call of an import in the open run of `Q` from the renumbered entry of `P`'s open run
is answered before step `n`, when the open run of `P` takes `n` steps and every call of an import in
it is answered at its renumbered callee. Before step `n` the run of `Q` is the renumbered run of
`P`. -/
theorem answered_below (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} {g : Nat}
    (hg : I g = none) {f : Frame} {h : Heap} {w : World} {n : Nat} {s : State}
    (hrun : (osem κ B P I).run ω (linEntry g f h w) n = some s)
    (HV : ∀ k y fn g' args d im, (osem κ B P I).run ω (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (π g') = some im →
      im.Answers κ D Q ω (π g') (args.map (Operand.eval y.frame)) y.mem y.world) :
    AnsweredBelow κ D Q J ω (linEntry (π g) f h w) n := by
  intro k x fn G' args d im hkn hk hxw hf hc hJ
  have hent : (linEntry g f h w).ren π = linEntry (π g) f h w := by
    simp [linEntry, Lin.State.ren]
  have h0 : OwnState I (linEntry g f h w) := ⟨hg, by simp [linEntry]⟩
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1
    (Sem.run_isSome_of_le (Nat.succ_le_of_lt hkn) (by rw [hrun]; rfl))
  obtain ⟨y, hy⟩ : ∃ y, (osem κ B P I).run ω (linEntry g f h w) k = some y :=
    Option.isSome_iff_exists.1 (Sem.run_isSome_of_le (Nat.le_succ k) (by rw [hy']; rfl))
  obtain ⟨hown, hq⟩ := G.orun k h0 hy
  rw [hent, hk] at hq
  cases hq
  rw [Sem.run_succ_right, hy, Option.bind_some] at hy'
  have hyw : y.world.halted = false := hxw
  obtain ⟨fn0, hf0⟩ := ostep_funs hyw hy'
  obtain ⟨m, hq0⟩ := G.funs _ _ hown.1 hf0
  obtain ⟨g', hc0, rfl⟩ := call_ren hq0 hf hc
  exact HV k y fn0 g' args d im hy hyw hf0 hc0 hJ

/-- Each state that the open run of `P` from one of its own functions reaches is, renumbered, a
state that the closed run of `Q` reaches, or both have halted alike, when every call of an import
in the open run of `P` is answered at its renumbered callee. -/
theorem orun_closed (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} {g : Nat}
    (hg : I g = none) {f : Frame} {h : Heap} {w : World} {n : Nat} {s : State}
    (hrun : (osem κ B P I).run ω (linEntry g f h w) n = some s)
    (HV : ∀ k y fn g' args d im, (osem κ B P I).run ω (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (π g') = some im →
      im.Answers κ D Q ω (π g') (args.map (Operand.eval y.frame)) y.mem y.world) :
    ∃ m t, (Lin.sem κ D Q).run ω (linEntry (π g) f h w) m = some t ∧ Same (s.ren π) t := by
  have hent : (linEntry g f h w).ren π = linEntry (π g) f h w := by
    simp [linEntry, Lin.State.ren]
  have hq := (G.orun n ⟨hg, by simp [linEntry]⟩ hrun).2
  rw [hent] at hq
  exact orun_closed_below (G.answered_below hg hrun HV) n _ (Nat.le_refl n) hq

/-- A call of an import at the renumbered state of a state `s` of `P`'s own functions is answered
in `Q` when the call of `P` that it renames is answered at its renumbered callee. -/
theorem answeredAt (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} {s : State}
    (hs : OwnState I s) (hf : ∃ fn, P.funs[s.fn]? = some fn)
    (HV : ∀ fn g' args d im, s.world.halted = false → P.funs[s.fn]? = some fn →
      fn.code[s.pc]? = some (.call g' args d) → J (π g') = some im →
      im.Answers κ D Q ω (π g') (args.map (Operand.eval s.frame)) s.mem s.world) :
    ∀ fn G' args d im, (s.ren π).world.halted = false → Q.funs[(s.ren π).fn]? = some fn →
      fn.code[(s.ren π).pc]? = some (.call G' args d) → J G' = some im →
      im.Answers κ D Q ω G' (args.map (Operand.eval (s.ren π).frame)) (s.ren π).mem
        (s.ren π).world := by
  intro fn G' args d im hw hq hc hJ
  obtain ⟨fn0, hf0⟩ := hf
  obtain ⟨m, hq0⟩ := G.funs _ _ hs.1 hf0
  obtain ⟨g', hc0, rfl⟩ := call_ren hq0 hq hc
  exact HV fn0 g' args d im hw hf0 hc0 hJ

/-- One open step of `P` from a state of its own functions, whose renumbered state a closed state
`u` of `Q` shows the same, is matched by at least one closed step of `Q` from `u` to a state that
shows the same as the next open state renumbered, when a call of an import at the state is answered
at its renumbered callee. Every closed state strictly between has an activation suspended. -/
theorem ostep_align (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} {s s' u : State}
    (hs : OwnState I s) (hst : Same (s.ren π) u)
    (HV : ∀ fn g' args d im, s.world.halted = false → P.funs[s.fn]? = some fn →
      fn.code[s.pc]? = some (.call g' args d) → J (π g') = some im →
      im.Answers κ D Q ω (π g') (args.map (Operand.eval s.frame)) s.mem s.world)
    (h : X64.ostep κ B P I ω s = some s') :
    ∃ j u', 0 < j ∧ (Lin.sem κ D Q).run ω u j = some u' ∧ Same (s'.ren π) u' ∧
      ∀ i x, 0 < i → i < j → (Lin.sem κ D Q).run ω u i = some x → x.stack ≠ [] := by
  obtain ⟨-, hq⟩ := G.ostep hs h
  refine ostep_closed hst (fun fn G' args d im hw hf hc hJ => ?_) hq
  exact G.answeredAt hs (ostep_funs hw h) HV fn G' args d im hw hf hc hJ

/-- A running state of `P`'s own functions that runs a function of `P` steps in the open
semantics of `P` when its renumbered state steps in the closed semantics of `Q`, when the two
programs have one data region. -/
theorem ostep_isSome (G : Glued P Q I J π D D) (hm : P.mem = Q.mem) {κ : CostModel} {ω : Oracle}
    {s : State} (hs : OwnState I s) (hf : ∃ fn, P.funs[s.fn]? = some fn)
    (hq : (Lin.step κ D Q ω (s.ren π)).isSome) : (X64.ostep κ D P I ω s).isSome := by
  unfold X64.ostep
  split
  · rfl
  rename_i hw
  split
  · rfl
  obtain ⟨fn, hf⟩ := hf
  obtain ⟨n, hqf⟩ := G.funs _ _ hs.1 hf
  have hw' : s.world.halted = false := Bool.eq_false_iff.2 hw
  cases hi : fn.code[s.pc]? with
  | none =>
    exfalso
    simp [Lin.step, Lin.State.ren, hw', hqf, Lin.Fn.renN, hi] at hq
  | some i =>
    have hc : (fn.renN π n).code[(s.ren π).pc]? = some (i.ren π) := by
      simp [Lin.Fn.renN, Lin.State.ren, hi]
    by_cases hmo : i.memOk D P.mem s.frame = true
    · rw [Lin.step_fetch hw' hf hi hmo]
      rw [Lin.step_fetch (s := s.ren π) hw' hqf hc (by rw [Lin.Instr.memOk_ren, ← hm]; exact hmo),
        Lin.exec_ren] at hq
      simpa using hq
    · exfalso
      have hw2 : (s.ren π).world.halted = false := hw'
      simp only [Lin.step, hw2, Bool.false_eq_true, ↓reduceIte] at hq
      simp only [Lin.State.ren] at hq
      simp [hqf, Lin.Fn.renN, hi, Lin.Instr.memOk_ren, ← hm, hmo] at hq

end Glued

/-- The running function and every suspended function of `s` are functions of `P`. -/
def FnsIn (P : Lin.Prog) (s : State) : Prop :=
  s.fn < P.funs.length ∧ ∀ a ∈ s.stack, a.fn < P.funs.length

/-- An open step from a state of a module's own functions keeps every function of the state a
function of the module, because a function of the module calls only functions before it. -/
theorem ostep_fnsIn {κ : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp} {ω : Oracle}
    (hd : CallsDownOpen P I) {s s' : State} (hs : FnsIn P s) (ho : I.length ≤ s.fn)
    (h : X64.ostep κ D P I ω s = some s') : FnsIn P s' := by
  unfold X64.ostep at h
  split at h
  · cases h; exact hs
  split at h
  · cases h; exact hs
  rename_i hw _ _
  obtain ⟨fn, i, hf, hi, -, he⟩ := step_inv (Bool.eq_false_iff.2 hw) h
  cases i <;> simp only [Lin.exec, Option.some.injEq] at he
  case call g args d =>
    subst he
    have h1 := hd s.fn fn ho hf g args d (List.mem_of_getElem? hi)
    refine ⟨by have := hs.1; simp only; omega, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hs.1
    · exact hs.2 a ha
  case ret =>
    split at he
    · cases he
    · rename_i a st hst
      cases he
      exact ⟨hs.2 a (by simp [hst]), fun x hx => hs.2 x (by simp [hst, hx])⟩
  all_goals (subst he; exact hs)

/-- The open run of `P` with the imports at base `B` from `s₀` follows the closed run of `Q` at
base `D` under the renumbering `π` (proof-only). Each open step from a state that the run reaches,
whose renumbered state a closed state shows the same, is matched by at least one closed step to a
state that shows the same as the next open state renumbered, and every closed state strictly
between has an activation suspended. -/
def Follows (κ : CostModel) (B : UInt64) (P : Lin.Prog) (I : ImpMap) (D : UInt64) (Q : Lin.Prog)
    (π : Nat → Nat) (ω : Oracle) (s₀ : State) : Prop :=
  ∀ n s s' u, (osem κ B P I).run ω s₀ n = some s → X64.ostep κ B P I ω s = some s' →
    Same (s.ren π) u →
    ∃ j u', 0 < j ∧ (Lin.sem κ D Q).run ω u j = some u' ∧ Same (s'.ren π) u' ∧
      ∀ i x, 0 < i → i < j → (Lin.sem κ D Q).run ω u i = some x → x.stack ≠ []

namespace Glued

variable {P Q : Lin.Prog} {I : List Imp} {J : ImpMap} {π : Nat → Nat} {B D : UInt64}

/-- The open run of `P` from the entry of one of its own functions follows the closed run of `Q`,
when every call of an import in the open run of `P` is answered at its renumbered callee. -/
theorem follows (G : Glued P Q I J π B D) {κ : CostModel} {ω : Oracle} {g : Nat}
    (hg : I.length ≤ g) {f : Frame} {h : Heap} {w : World}
    (HV : ∀ k y fn g' args d im, (osem κ B P I).run ω (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (π g') = some im →
      im.Answers κ D Q ω (π g') (args.map (Operand.eval y.frame)) y.mem y.world) :
    Follows κ B P I D Q π ω (linEntry g f h w) := by
  intro n s s' u hn hs hst
  have hgI : Imp.ofList I g = none := by simpa using hg
  exact G.ostep_align (G.orun n ⟨hgI, by simp [linEntry]⟩ hn).1 hst (HV n s · · · · · hn) hs

/-- Every state of the open run of `P` from the entry of one of its functions runs and suspends
functions of `P` that are not imports, when every function of `P` calls only functions before
it. -/
theorem orun_fnsIn (G : Glued P Q I J π B D) (hd : CallsDownOpen P I) {κ : CostModel}
    {ω : Oracle} {g : Nat} (hg : I.length ≤ g) (hgl : g < P.funs.length) {f : Frame} {h : Heap}
    {w : World} : ∀ n s, (osem κ B P I).run ω (linEntry g f h w) n = some s →
      FnsIn P s ∧ OwnState I s := by
  have hgI : Imp.ofList I g = none := by simpa using hg
  intro n
  induction n with
  | zero =>
    intro s hs; cases hs
    exact ⟨⟨hgl, by simp [linEntry]⟩, hgI, by simp [linEntry]⟩
  | succ n ih =>
    intro s' hs'
    rw [Sem.run_succ_right] at hs'
    cases hn : (osem κ B P I).run ω (linEntry g f h w) n with
    | none => simp [hn] at hs'
    | some s =>
      rw [hn, Option.bind_some] at hs'
      obtain ⟨h1, h2⟩ := ih s hn
      exact ⟨ostep_fnsIn hd h1 (by simpa using h2.1) hs', (G.ostep h2 hs').1⟩

/-- Each state of the open run of `P` from the entry of one of its functions runs a function of
`P` that `Q` holds renumbered at its number. -/
theorem orun_funs (G : Glued P Q I J π B D) (hd : CallsDownOpen P I) {κ : CostModel}
    {ω : Oracle} {g : Nat} (hg : I.length ≤ g) (hgl : g < P.funs.length) {f : Frame} {h : Heap}
    {w : World} {n : Nat} {s : State} (hn : (osem κ B P I).run ω (linEntry g f h w) n = some s) :
    ∃ fn m, P.funs[s.fn]? = some fn ∧ Q.funs[π s.fn]? = some (fn.renN π m) := by
  obtain ⟨hF, hO⟩ := G.orun_fnsIn hd hg hgl n s hn
  obtain ⟨m, hm⟩ := G.funs _ _ hO.1 (List.getElem?_eq_getElem hF.1)
  exact ⟨_, m, List.getElem?_eq_getElem hF.1, hm⟩

/-- The open run of `P` from the entry of one of its functions never gets stuck when the closed
run of `Q` from the renumbered entry never does, the two programs have one data region, every
function of `P` calls only functions before it, and every call of an import in the open run of
`P` is answered at its renumbered callee. Each state of the open run runs functions of `P`, so
when it is stuck its renumbered state, which the closed run reaches, is stuck as well. -/
theorem neverStuck (G : Glued P Q I J π D D) (hm : P.mem = Q.mem) (hd : CallsDownOpen P I)
    {κ : CostModel} {ω : Oracle} {g : Nat} (hg : I.length ≤ g) (hgl : g < P.funs.length)
    {f : Frame} {h : Heap} {w : World}
    (HV : ∀ k y fn g' args d im, (osem κ D P I).run ω (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (π g') = some im →
      im.Answers κ D Q ω (π g') (args.map (Operand.eval y.frame)) y.mem y.world)
    (hN : (Lin.sem κ D Q).NeverStuck ω (linEntry (π g) f h w)) :
    (osem κ D P I).NeverStuck ω (linEntry g f h w) := by
  have hgI : Imp.ofList I g = none := by simpa using hg
  have hinv := G.orun_fnsIn hd hg hgl (κ := κ) (ω := ω) (f := f) (h := h) (w := w)
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Sem.run_succ_right]
    obtain ⟨s, hn⟩ := Option.isSome_iff_exists.1 ih
    rw [hn, Option.bind_some]
    obtain ⟨hF, hO⟩ := hinv n s hn
    obtain ⟨m, u, hm', hst⟩ := G.orun_closed hgI hn HV
    show (X64.ostep κ D P I ω s).isSome
    by_cases hw : s.world.halted = true
    · simp [X64.ostep, hw]
    · obtain rfl : u = s.ren π := hst.resolve_right fun ⟨hh, _⟩ => hw hh
      have hq := hN (m + 1)
      rw [Sem.run_succ_right, hm', Option.bind_some] at hq
      exact G.ostep_isSome hm hO ⟨_, List.getElem?_eq_getElem hF.1⟩ hq

end Glued

/-- An open call that returns is the Lin call of the same function, with the same outcome and
clock, when every call of an import that it makes is answered by the imported function's Lin
call. -/
theorem oreturns_closed {κ : CostModel} {D : UInt64} {Q : Lin.Prog} {J : ImpMap} {ω : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (H : AnsweredFrom κ D Q J ω (linEntry g f h w)) (hr : OReturns κ D Q J ω g f h w o clk) :
    LinReturns κ D Q ω g f h w o clk := by
  obtain ⟨n, s, hrun, hclk, hmem, hwo, hend⟩ := hr
  obtain ⟨m, t, hm, hst⟩ := orun_closed H n s hrun
  rcases hst with rfl | ⟨hh, htw, htm, htc⟩
  · exact ⟨m, t, hm, hclk, hmem, hwo, hend⟩
  · exact ⟨m, t, hm, htc.trans hclk, htm.trans hmem, htw.trans hwo, .inl (by rw [htw]; exact hh)⟩

/-- An open call of function `g` that returns from frame `f` returns with the same outcome and
clock from every frame that agrees with `f` on the locations live at `g`'s entry, when each import
reads only its live argument words and returns its stub's number of words. -/
theorem oreturns_move {κ : CostModel} {D : UInt64} {P : Lin.Prog} {I : List Imp}
    {lf : RegAlloc.LiveFn} {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv)
    (hI : ImpsFlex P lf I) {ω : Oracle} {g : Nat} {f f' : Frame}
    (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Heap} {w : World} {o : Outcome}
    {clk : Nat} (h1 : OReturns κ D P I ω g f h w o clk) : OReturns κ D P I ω g f' h w o clk := by
  obtain ⟨n, s, hr, hclk, hmem, hwo, hend⟩ := h1
  have hfs : OFinal P s := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  obtain ⟨u, hu, hR⟩ := orun_flex hI n (orel_entry hlv hag h w) hr
  have hRw : u.world = s.world ∧ u.mem = s.mem ∧ u.clock = s.clock := by
    rcases hR with hR | ⟨-, hw, hm, hc⟩
    · obtain ⟨-, -, hwu⟩ := (RegAlloc.Live.flex P lf).same hR
      exact ⟨hwu, (R_mem hR).1, (R_mem hR).2⟩
    · exact ⟨hw, hm, hc⟩
  have hc : u.clock = clk := by rw [hRw.2.2, hclk]
  have hm : u.mem = o.bytes := by rw [hRw.2.1, hmem]
  have hwu : u.world = o.world := by rw [hRw.1, hwo]
  by_cases hh : u.world.halted = true
  · exact ⟨n, u, hu, hc, hm, hwu, .inl hh⟩
  obtain ⟨fn, hst, hf, hi⟩ := (hR.final hfs).resolve_left hh
  have h2 : OReturns κ D P I ω g f' h w ⟨fn.ret.map (·.eval u.frame), o.bytes, o.world⟩ clk :=
    ⟨n, u, hu, hc, hm, hwu, .inr ⟨fn, hst, hf, hi, rfl⟩⟩
  have hrets := (oreturns_flex hlv hI hag ⟨n, s, hr, hclk, hmem, hwo, hend⟩ h2).2.2.2
    (by rw [← hwu]; exact Bool.eq_false_iff.2 hh)
  exact ⟨n, u, hu, hc, hm, hwu, .inr ⟨fn, hst, hf, hi, hrets.symm⟩⟩

end Millipede.Comp.X64
