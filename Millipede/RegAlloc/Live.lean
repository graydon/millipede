module

public import Millipede.RegAlloc.Sound

@[expose] public section

/-!
# Validated live sets of an allocated program

The selectors need to know which locations hold a value that is still needed at each position of
the allocated Lin program, because a location that is dead after a call needs no save and one that
is dead after an instruction may be destroyed by it. The live sets give, for each function and
position, the live locations. They are computed by running the allocator's untrusted liveness on
the allocated program, and validated by the allocation checker itself, which checks the program
against itself with the map `{(x, x) | x ∈ live}` at each position.

That check is exactly the consistency of backward dataflow. An operand read at a position is live
there, what is live at a successor is live before the instruction or defined by it, every call's
arguments serve the callee's entry set, the returned operands are live at `ret`, and at a join
every predecessor carries the join's set. No second checker or soundness proof is needed, because
`step_sim` turns the accepted check into a lock-step simulation of the program by itself. Its
relation says only that the live locations agree, in the running frame at its position and in each
suspended frame at its return position for every list of results.

`Live.of P` is the checked sets, or `none` when the check fails, in which case every location
counts as live. `Live.flex P lf` is the self-simulation up to the locations dead under live sets
`lf` that the checker accepts, and `keepCall` is the save set of a call
site. A register location is saved when it is live after the call and is not one of the call's
results, when the caller's frame does not reach it because it belongs to a deeper activation, or
when it is an argument, since the call sequence reads arguments back from the save words. A call
writes only the callee's locations live at its entry (`R_call`).

A convention in which the callee saves what it overwrites needs less. A call then keeps only the
locations live after it that are not its results (`keepLive`, `R_callLive`), and each function
saves the preserved locations its own instructions change (`saveSet`). When every function's
entry live set lies in the argument locations `[k, k + A)`, which `entryIn` checks, a function
reads only argument locations at its entry (`liveIn_entry`).
-/

namespace Millipede.RegAlloc

open Flat (Operand Frame)
open Lin (Instr Prog)

/-- The live locations of each position of each function, held in arrays so that a lookup takes
constant time. -/
abbrev LiveSets := Array (Array (List Nat))

/-- The live set at position `pc` of function `i`, which is `[]` when absent. -/
def liveAt (lv : LiveSets) (i pc : Nat) : List Nat := (lv.getD i #[]).getD pc []

/-- The live sets as location maps of the program to itself, with `(x, x)` for each live `x`. -/
def idMaps (lv : LiveSets) : Array (Array LocMap) := lv.map (·.map (·.map fun x => (x, x)))

theorem mapOf_idMaps (lv : LiveSets) (i pc : Nat) :
    mapOf (idMaps lv) i pc = (liveAt lv i pc).map fun x => (x, x) := by
  simp only [mapOf, idMaps, liveAt, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases lv[i]? <;> simp only [Option.map_none, Option.getD_none, Array.getElem?_empty,
    Option.map_some, Option.getD_some, Array.getElem?_map, List.map_nil]
  rename_i l
  cases l[pc]? <;> rfl

namespace Live

/-- The validated live sets, which are `compute P` if the checker accepts it against `P` itself. -/
def of (P : Prog) : Option LiveSets :=
  let c := compute P
  if check P P (idMaps c) then some c else none

/-- Whether location `x` is live at position `pc` of function `i`, which always holds without live
sets. -/
def liveIn (lvo : Option LiveSets) (i pc x : Nat) : Bool :=
  match lvo with
  | none => true
  | some lv => (liveAt lv i pc).contains x

/-- The save set of a call `call g args d` with `n` results at position `pc` of function `i`, whose
frame has `F` slots. Location `x` is kept when the caller's frame does not reach it, when it is
live after the call and not a result, or when it is an argument. -/
def keepCall (lvo : Option LiveSets) (i pc F d n : Nat) (args : List Operand) (x : Nat) : Bool :=
  lvo.isNone || decide (F ≤ x) || (liveIn lvo i (pc + 1) x && !(decide (d ≤ x) && decide (x < d + n))) ||
    args.contains (.slot x)

/-- The save set of the call `call g args d` at position `pc` of function `i` of `P`, as the
selectors use it, with the caller's frame and the callee's number of results. -/
def callKeep (lvo : Option LiveSets) (P : Prog) (i pc g d : Nat) (args : List Operand) :
    Nat → Bool :=
  keepCall lvo i pc (Sel.calleeFrame P i) d (retLen P g) args

/-- The locations instruction `ins` defines: its destination, or a call's result locations. -/
def defs (P : Prog) : Instr → Nat → Bool
  | .mov x _ => (· == x)
  | .bin _ x _ _ => (· == x)
  | .load _ x _ _ => (· == x)
  | .ext _ _ x _ _ => (· == x)
  | .base x => (· == x)
  | .call g _ d => fun y => decide (d ≤ y) && decide (y < d + retLen P g)
  | _ => fun _ => false

/-- The save set of a call under a convention in which the callee restores what it overwrites:
location `x` must survive the call when it is live after the call and is not one of its `n`
results, and every location must survive without live sets. `keepCall` adds to it what the
caller-saves convention needs. -/
def keepLive (lvo : Option LiveSets) (i pc d n : Nat) (x : Nat) : Bool :=
  lvo.isNone || (liveIn lvo i (pc + 1) x && !(decide (d ≤ x) && decide (x < d + n)))

theorem keepCall_of_keepLive {lvo : Option LiveSets} {i pc F d n : Nat} {args : List Operand}
    {x : Nat} (h : keepLive lvo i pc d n x = true) : keepCall lvo i pc F d n args x = true := by
  simp only [keepLive, Bool.or_eq_true] at h
  simp only [keepCall, Bool.or_eq_true]
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inr h)

/-! ## Callee entry sets in the argument locations

A convention that passes argument `j` in location `k + j` needs each function's entry live set to
lie in `[k, k + A)`, where `A` is the number of argument locations. A call then needs to write
only those locations of the callee. -/

/-- Whether every location live at the entry of every function lies in `[k, k + A)`. -/
def entryOk (k A : Nat) (lv : LiveSets) : Bool :=
  lv.all fun l => (l.getD 0 []).all fun x => decide (k ≤ x) && decide (x < k + A)

theorem entryOk_spec {k A : Nat} {lv : LiveSets} (h : entryOk k A lv = true) {g x : Nat}
    (hx : x ∈ liveAt lv g 0) : k ≤ x ∧ x < k + A := by
  simp only [liveAt, Array.getD_eq_getD_getElem?] at hx
  cases hg : lv[g]? with
  | none => simp [hg] at hx
  | some l =>
    simp only [hg, Option.getD_some] at hx
    simp only [entryOk, Array.all_eq_true, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 hg
    exact h g hlt x (by simpa [Array.getD_eq_getD_getElem?] using hx)

/-- The check of `entryOk` on the validated live sets, which fails without them. -/
def entryIn (k A : Nat) (lvo : Option LiveSets) : Bool :=
  match lvo with
  | some lv => entryOk k A lv
  | none => false

/-- When `entryIn` accepts, a location live at a callee's entry is an argument location. -/
theorem liveIn_entry {k A : Nat} {lvo : Option LiveSets} (h : entryIn k A lvo = true) {g x : Nat}
    (hx : liveIn lvo g 0 x = true) : k ≤ x ∧ x < k + A := by
  cases lvo with
  | none => cases h
  | some lv => exact entryOk_spec h (by simpa [liveIn] using hx)

/-- The argument check: every call passes an argument for each location live at its callee's
entry, so the callee reads no location that the call leaves unset. It fails without live sets. -/
def argsOk (lvo : Option LiveSets) (P : Prog) : Bool :=
  match lvo with
  | none => false
  | some lv => P.funs.all fun fn => fn.code.all fun
      | .call g args _ => (liveAt lv g 0).all fun x => decide (x < args.length)
      | _ => true

/-- When `argsOk` accepts, a location live at a callee's entry is below the number of arguments of
every call of it. -/
theorem argsOk_spec {lvo : Option LiveSets} {P : Prog} (h : argsOk lvo P = true) {i pc g d : Nat}
    {fn : Lin.Fn} {args : List Operand} (hfn : P.funs[i]? = some fn)
    (hi : fn.code[pc]? = some (.call g args d)) {x : Nat} (hx : liveIn lvo g 0 x = true) :
    x < args.length := by
  cases lvo with
  | none => cases h
  | some lv =>
    simp only [argsOk, List.all_eq_true] at h
    have := h fn (List.mem_of_getElem? hfn) _ (List.mem_of_getElem? hi)
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this x (by simpa [liveIn] using hx)

/-- The clobber check: no location live after an instruction is one that the instruction's code
destroys, `kill ins x`, unless the instruction defines it. "After" is position `pc + 1` of the same
function, which for a call is its return position, so a location a call destroys is not live
across the call. It fails without live sets, in which every location counts as live. -/
def clobOk (kill : Instr → Nat → Bool) (lvo : Option LiveSets) (P : Prog) : Bool :=
  match lvo with
  | none => false
  | some lv => all2 (fun i fn _ => all2 (fun pc ins _ =>
      (liveAt lv i (pc + 1)).all fun x => !kill ins x || defs P ins x) 0 fn.code fn.code) 0 P.funs P.funs

/-- `defs P`, with the number of words function `g` returns given by `rl g`. -/
def defsBy (rl : Nat → Nat) (P : Prog) : Instr → Nat → Bool
  | .call g _ d => fun y => decide (d ≤ y) && decide (y < d + rl g)
  | ins => defs P ins

theorem defsBy_retLen (P : Prog) : defsBy (retLen P) P = defs P := by
  funext ins; cases ins <;> rfl

/-! ## Save sets of a callee

Under a convention in which a function saves at entry the preserved locations it overwrites and
restores them at `ret`, function `fn` saves exactly the preserved locations `x < k` that one of
its instructions changes. A call changes only its result locations in the caller, so the
locations a deeper activation changes are saved by that activation. -/

/-- Whether instruction `ins` may change location `x`: it defines `x` and is not the move of `x`
to itself, for which the selectors emit no code. -/
def changes (rl : Nat → Nat) (P : Prog) (ins : Instr) (x : Nat) : Bool :=
  match ins with
  | .mov y (.slot z) => y == x && z != x
  | _ => defsBy rl P ins x

/-- Whether function `fn` saves preserved location `x`, which holds when `x < k` and some
instruction of `fn` changes `x`, where function `g` returns `rl g` words. -/
def saves (rl : Nat → Nat) (P : Prog) (k : Nat) (fn : Lin.Fn) (x : Nat) : Bool :=
  decide (x < k) && fn.code.any fun ins => changes rl P ins x

/-- The preserved locations function `fn` saves, in increasing order. -/
def saveSet (rl : Nat → Nat) (P : Prog) (k : Nat) (fn : Lin.Fn) : List Nat :=
  (List.range k).filter (saves rl P k fn)

theorem mem_saveSet {rl : Nat → Nat} {P : Prog} {k : Nat} {fn : Lin.Fn} {x : Nat} :
    x ∈ saveSet rl P k fn ↔ saves rl P k fn x = true := by
  simp only [saveSet, List.mem_filter, List.mem_range, saves, Bool.and_eq_true, decide_eq_true_eq,
    and_iff_right_iff_imp, and_imp]
  exact fun h _ => h

/-- A preserved location that function `fn` does not save is defined by none of its instructions
other than moves of the location to itself, so the code of `fn` leaves it unchanged. -/
theorem saves_spec {P : Prog} {k : Nat} {fn : Lin.Fn} {x : Nat} (hx : x < k)
    (h : saves (retLen P) P k fn x = false) {ins : Instr} (hi : ins ∈ fn.code)
    (hd : defs P ins x = true) : ins = .mov x (.slot x) := by
  simp only [saves, hx, decide_true, Bool.true_and, List.any_eq_false] at h
  have h' := h ins hi
  cases ins <;> simp_all [changes, defsBy, defs]
  rename_i a
  cases a <;> simp_all

/-- `clobOk` with the returned words in an array, which is what the compiled code runs. -/
def clobOkFast (kill : Instr → Nat → Bool) (lvo : Option LiveSets) (P : Prog) : Bool :=
  let rl := Lin.natAt P.retLens
  match lvo with
  | none => false
  | some lv => all2 (fun i fn _ => all2 (fun pc ins _ =>
      (liveAt lv i (pc + 1)).all fun x => !kill ins x || defsBy rl P ins x) 0 fn.code fn.code) 0 P.funs P.funs

@[csimp] theorem clobOk_eq_fast : @clobOk = @clobOkFast := by
  funext kill lvo P; simp only [clobOk, clobOkFast, natAt_retLens_eq, defsBy_retLen]

theorem clobOk_spec {kill : Instr → Nat → Bool} {lv : LiveSets} {P : Prog}
    (h : clobOk kill (some lv) P = true) {i pc x : Nat} {fn : Lin.Fn} {ins : Instr}
    (hfn : P.funs[i]? = some fn) (hi : fn.code[pc]? = some ins) (hx : x ∈ liveAt lv i (pc + 1))
    (hk : kill ins x = true) : defs P ins x = true := by
  obtain ⟨-, h1⟩ := all2_spec h
  obtain ⟨_, -, h2⟩ := h1 i fn hfn
  obtain ⟨-, h3⟩ := all2_spec h2
  obtain ⟨_, -, h4⟩ := h3 pc ins hi
  simp only [Nat.zero_add, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h4
  rcases h4 x hx with h | h
  · rw [hk] at h; cases h
  · exact h

/-- The relation of states that agree on the locations live under the live sets `lvo`, which is
equality without live sets. -/
def R (P : Prog) : Option LiveSets → Lin.State → Lin.State → Prop
  | some lv => Rel P (idMaps lv)
  | none => Eq

theorem agree_refl (L : List Nat) (f : Frame) : Agree (L.map fun x => (x, x)) f f := by
  intro p hp; simp only [List.mem_map] at hp; obtain ⟨x, -, rfl⟩ := hp; rfl

theorem agree_trans {L : List Nat} {f g h : Frame} (h1 : Agree (L.map fun x => (x, x)) f g)
    (h2 : Agree (L.map fun x => (x, x)) g h) : Agree (L.map fun x => (x, x)) f h := by
  intro p hp
  have e1 := h1 p hp; have e2 := h2 p hp
  simp only [List.mem_map] at hp; obtain ⟨x, -, rfl⟩ := hp
  exact e2.trans e1

theorem stackRel_refl (P : Prog) (lv : LiveSets) : ∀ (g : Nat) (st : List Lin.Act),
    StackRel P (idMaps lv) g st st
  | _, [] => trivial
  | _, a :: st => ⟨rfl, rfl, fun _ _ => by rw [mapOf_idMaps]; exact agree_refl _ _,
      stackRel_refl P lv a.fn st⟩

theorem stackRel_trans (P : Prog) (lv : LiveSets) : ∀ (g : Nat) (s₁ s₂ s₃ : List Lin.Act),
    StackRel P (idMaps lv) g s₁ s₂ → StackRel P (idMaps lv) g s₂ s₃ → StackRel P (idMaps lv) g s₁ s₃
  | _, [], [], [], _, _ => trivial
  | _, a :: s₁, b :: s₂, c :: s₃, ⟨hf, hp, hA, hS⟩, ⟨hf', hp', hA', hS'⟩ => by
    refine ⟨hf'.trans hf, hp'.trans hp, fun vs hl => ?_, ?_⟩
    · have h1 := hA vs hl; have h2 := hA' vs hl
      rw [hf, hp] at h2; rw [mapOf_idMaps] at h1 h2 ⊢; exact agree_trans h1 h2
    · rw [hf] at hS'; exact stackRel_trans P lv a.fn s₁ s₂ s₃ hS hS'
  | _, [], _ :: _, _, h, _ => h.elim
  | _, _ :: _, [], _, h, _ => h.elim
  | _, [], [], _ :: _, _, h => h.elim
  | _, _ :: _, _ :: _, [], _, h => h.elim

theorem rel_refl (P : Prog) (lv : LiveSets) (s : Lin.State) : Rel P (idMaps lv) s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, by rw [mapOf_idMaps]; exact agree_refl _ _, stackRel_refl P lv _ _⟩

theorem rel_trans (P : Prog) (lv : LiveSets) {a b c : Lin.State} (h1 : Rel P (idMaps lv) a b)
    (h2 : Rel P (idMaps lv) b c) : Rel P (idMaps lv) a c := by
  have hfr := h2.frame; have hst := h2.stack
  have hf1 := h1.frame
  rw [h1.fn] at hst; rw [h1.fn, h1.pc] at hfr
  rw [mapOf_idMaps] at hfr hf1
  exact ⟨h2.fn.trans h1.fn, h2.pc.trans h1.pc, h2.mem.trans h1.mem, h2.world.trans h1.world,
    h2.clock.trans h1.clock, by rw [mapOf_idMaps]; exact agree_trans hf1 hfr,
    stackRel_trans P lv _ _ _ _ h1.stack hst⟩

theorem of_check {P : Prog} {lv : LiveSets} (h : of P = some lv) : check P P (idMaps lv) = true := by
  dsimp only [of] at h; split at h
  · cases h; assumption
  · cases h

/-- Live sets for each program, with the evidence that the checker accepts them against the
program itself (data with its proof). Two states whose frames differ only at locations dead under
such live sets then run alike. A program compiled as a whole uses the live sets that `of` computes;
a module compiled on its own uses the live sets its compile computed from the signatures of its
imports. -/
structure _root_.Millipede.RegAlloc.LiveFn where
  live : Prog → Option LiveSets
  ok : ∀ P lv, live P = some lv → check P P (idMaps lv) = true

/-- The live sets of a program compiled as a whole. -/
def _root_.Millipede.RegAlloc.LiveFn.of : LiveFn := ⟨Live.of, fun _ _ h => of_check h⟩

@[simp] theorem _root_.Millipede.RegAlloc.LiveFn.of_live : LiveFn.of.live = Live.of := rfl

/-- The live sets `lv` for every program that the checker accepts with them. -/
def _root_.Millipede.RegAlloc.LiveFn.fixed (lv : LiveSets) : LiveFn where
  live P := if check P P (idMaps lv) then some lv else none
  ok P lv' h := by
    split at h
    · cases h; assumption
    · cases h

/-- The self-simulation of a program up to the locations dead under the live sets `lf`. -/
def flex (P : Prog) (lf : LiveFn := .of) : Flex P where
  R := R P (lf.live P)
  refl s := by
    cases h : lf.live P with
    | none => rfl
    | some lv => exact rel_refl P lv s
  trans {a b c} h1 h2 := by
    cases h : lf.live P <;> simp only [h, R] at h1 h2 ⊢
    · exact h1.trans h2
    · exact rel_trans P _ h1 h2
  step {costModel D oracle s t s'} hR hs := by
    cases h : lf.live P <;> simp only [h, R] at hR ⊢
    · subst hR; exact ⟨s', hs, rfl⟩
    · exact step_sim (checked_of (lf.ok P _ h)) hR hs
  same {s t} hR := by
    cases h : lf.live P <;> simp only [h, R] at hR
    · subst hR; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨hR.fn, hR.pc, hR.world⟩

/-- A state whose running frame has changed only at locations dead at its position is related to
the original. -/
theorem R_frame (P : Prog) {lv : LiveSets} (s : Lin.State) {fr : Frame}
    (h : ∀ x ∈ liveAt lv s.fn s.pc, fr x = s.frame x) : R P (some lv) s { s with frame := fr } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, stackRel_refl P lv _ _⟩
  rw [mapOf_idMaps]
  intro p hp
  simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
  exact h x hx

/-- After an instruction that passed the clobber check, a frame that differs from the next state's
only at locations the instruction destroys and does not define is related to it. -/
theorem R_kill (P : Prog) {lvo : Option LiveSets} {kill : Instr → Nat → Bool}
    (hc : clobOk kill lvo P = true)
    {i pc : Nat} {fn : Lin.Fn} {ins : Instr} (hfn : P.funs[i]? = some fn)
    (hi : fn.code[pc]? = some ins) {fr fr' : Frame} {st : List Lin.Act} {mem : Flat.Heap}
    {w : World} {clk : Nat} (h : ∀ x, kill ins x = false ∨ defs P ins x = true → fr' x = fr x) :
    R P lvo ⟨i, pc + 1, fr, st, mem, w, clk⟩ ⟨i, pc + 1, fr', st, mem, w, clk⟩ := by
  cases lvo with
  | none => cases hc
  | some lv =>
    refine R_frame P ⟨i, pc + 1, fr, st, mem, w, clk⟩ fun x hx => h x ?_
    cases hk : kill ins x
    · exact Or.inl rfl
    · exact Or.inr (clobOk_spec hc hfn hi hx hk)

/-- The callee's entry state whose frame has changed only at locations dead at the callee's
entry, and whose suspended caller's frame has changed only at locations the call does not keep,
is related to the true one, so a call need not write those callee locations or save those caller
locations. -/
theorem R_callLive (P : Prog) {lvo : Option LiveSets} {g i pc d : Nat} {cf cf' fr fr' : Frame}
    {st : List Lin.Act} {mem : Flat.Heap} {w : World} {clk : Nat}
    (hc : ∀ x, liveIn lvo g 0 x = true → cf' x = cf x)
    (h : ∀ x, keepLive lvo i pc d (retLen P g) x = true → fr' x = fr x) :
    R P lvo ⟨g, 0, cf, ⟨i, pc + 1, fr, d⟩ :: st, mem, w, clk⟩
      ⟨g, 0, cf', ⟨i, pc + 1, fr', d⟩ :: st, mem, w, clk⟩ := by
  cases lvo with
  | none =>
    have : fr' = fr := funext fun x => h x (by simp [keepLive])
    have hcf : cf' = cf := funext fun x => hc x (by simp [liveIn])
    subst this hcf; rfl
  | some lv =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, fun vs hl => ?_, stackRel_refl P lv _ _⟩⟩
    · rw [mapOf_idMaps]
      intro p hp
      simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
      exact hc x (by simp [liveIn, hx])
    rw [mapOf_idMaps]
    intro p hp
    simp only [List.mem_map] at hp; obtain ⟨x, hx, rfl⟩ := hp
    show Frame.writes fr' d vs x = Frame.writes fr d vs x
    rw [Sel.writes_apply, Sel.writes_apply]
    split
    · rfl
    · rename_i hn
      refine h x ?_
      simp only [keepLive, liveIn, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, List.contains_iff_mem, hx, true_and]
      exact Or.inr (by rw [← hl] at *; omega)

/-- `R_callLive` for the save set `keepCall` of the caller-saves convention. -/
theorem R_call (P : Prog) {lvo : Option LiveSets} {g i pc d F : Nat} {args : List Operand}
    {cf cf' fr fr' : Frame} {st : List Lin.Act} {mem : Flat.Heap} {w : World} {clk : Nat}
    (hc : ∀ x, liveIn lvo g 0 x = true → cf' x = cf x)
    (h : ∀ x, keepCall lvo i pc F d (retLen P g) args x = true → fr' x = fr x) :
    R P lvo ⟨g, 0, cf, ⟨i, pc + 1, fr, d⟩ :: st, mem, w, clk⟩
      ⟨g, 0, cf', ⟨i, pc + 1, fr', d⟩ :: st, mem, w, clk⟩ :=
  R_callLive P hc fun x hx => h x (keepCall_of_keepLive hx)

/-! ## The argument limit

A convention that passes a call's argument words in `A` locations cannot pass more, so a program
in which a function reads more words at entry is refused with a message that names the function.
The standard calling conventions pass six words in registers, and a function that needs more
takes a reference `&T` to a structure that holds them. -/

/-- The functions of `P` whose entry live set does not lie in the argument locations `k + i`
for `i ∈ L`, each with its index and the number of locations it reads at entry. -/
def overArgs (k : Nat) (L : List Nat) (P : Prog) : List (Nat × Nat) :=
  ((compute P).toList.zipIdx.filter fun (l, _) =>
    !(l.getD 0 []).all fun x => decide (k ≤ x) && L.contains (x - k)).map fun (l, i) =>
      (i, (l.getD 0 []).length)

/-- The message for the functions `fs` of `overArgs k L P`, where `A` is the number of argument
locations. A function that reads more than `A` words at entry is told to take its arguments
through a reference. -/
def overArgsMsg (P : Prog) (A : Nat) (fs : List (Nat × Nat)) : String :=
  let name := fun j => ((P.funs[j]?).map (·.name)).getD s!"#{j}"
  match fs.find? (·.2 > A) with
  | some (i, n) => s!"`{name i}` reads {n} argument words at entry, but a call may pass at most \
    {A} under the standard calling convention; give `{name i}` a parameter `&T` that points to \
    a structure holding the arguments"
  | none => s!"register allocation leaves {fs.map fun (i, _) => name i} reading a location \
    outside the {A} argument locations at entry"

/-- The check of the standard calling convention on the allocated program `P` under `cl`, which
passes when `cl.argWords` is `none`. With `some L`, every function's entry live set lies in the
argument locations `k + i` for `i ∈ L`. -/
def abiCheck (cl : Alloc.Classes) (P : Prog) : Except String Unit :=
  match cl.argWords with
  | none => .ok ()
  | some L => match overArgs cl.k L P with
    | [] => .ok ()
    | fs => .error (overArgsMsg P L.length fs)

end Live

end Millipede.RegAlloc
