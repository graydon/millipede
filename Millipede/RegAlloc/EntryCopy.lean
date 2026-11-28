module

public import Millipede.RegAlloc.Lock

@[expose] public section

/-!
# Entry copies

Under a convention that passes argument `i` in a caller-saved location, a parameter that is still
live after a call inside its function cannot stay in that location, because the call destroys it.
This pass puts an instruction `y := y + 0` for each chosen parameter slot `y` at the entry of
its function and moves every jump target of the function later by the number of these copies. The
copy does not change the frame, but it starts a new value of `y`, so the allocator may give the
parameter at entry its argument location and the value that lives across the calls another one.
A move of a slot to itself would not do, because the allocator treats it as no instruction.

`insert cp P` adds the copies of the slots `cp i` to function `i`, except to `main`, and keeps
only slots inside the function's frame. Its result is a refinement of `P` (`lock`). Each step of
`P` is matched by the same instruction of the result, and a call also by the copies at the
callee's entry, which cost nothing, so the result has the same events and no larger clock. The
pass keeps every frame and every call, so the stack bound is unchanged.
-/

namespace Millipede.RegAlloc.EntryCopy

open Flat (Operand Frame)
open Lin (Instr Prog)

/-- A move of a location to itself leaves the frame unchanged. -/
theorem _root_.Millipede.Flat.Frame.set_self (g : Frame) (x : Nat) : g.set x (g x) = g := by
  funext y; by_cases h : y = x
  · subst h; simp [Frame.set]
  · simp [Frame.set, h]

/-- Instruction `ins` with its jump target `m` positions later. -/
def shift (m : Nat) : Instr → Instr
  | .jmp l => .jmp (l + m)
  | .jz c l => .jz c (l + m)
  | .jcmp cs l => .jcmp cs (l + m)
  | ins => ins

/-- Function `fn` with a copy `y := y + 0` of each slot `y` of `ys` at its entry. -/
def fnWith (ys : List Nat) (fn : Lin.Fn) : Lin.Fn :=
  { fn with code := ys.map (fun y => Instr.bin .add y (.slot y) (.imm 0)) ++ fn.code.map (shift ys.length) }

/-- The slots copied at the entry of function `i` of `P`, which is `fn`: none for `main`, and
otherwise the slots of `cp i` inside the frame. -/
def ysOf (cp : Nat → List Nat) (P : Prog) (i : Nat) (fn : Lin.Fn) : List Nat :=
  if i = P.main then [] else (cp i).filter (· < fn.frame)

/-- The pass: `P` with the entry copies of `cp` in every function. -/
def insert (cp : Nat → List Nat) (P : Prog) : Prog :=
  { P with funs := P.funs.mapIdx fun i fn => fnWith (ysOf cp P i fn) fn }

/-- The number of copies at the entry of function `i`. -/
def off (cp : Nat → List Nat) (P : Prog) (i : Nat) : Nat :=
  ((P.funs[i]?).map fun fn => (ysOf cp P i fn).length).getD 0

variable {cp : Nat → List Nat} {P : Prog}

theorem funs_insert (i : Nat) :
    (insert cp P).funs[i]? = (P.funs[i]?).map fun fn => fnWith (ysOf cp P i fn) fn := by
  simp [insert]

theorem off_of {i : Nat} {fn : Lin.Fn} (h : P.funs[i]? = some fn) : off cp P i = (ysOf cp P i fn).length := by
  simp [off, h]

theorem code_copy (ys : List Nat) (fn : Lin.Fn) {j : Nat} (h : j < ys.length) :
    (fnWith ys fn).code[j]? = some (.bin .add ys[j] (.slot ys[j]) (.imm 0)) := by
  simp only [fnWith]
  rw [List.getElem?_append_left (by simpa using h)]; simp [h]

theorem code_shift (ys : List Nat) (fn : Lin.Fn) (pc : Nat) :
    (fnWith ys fn).code[pc + ys.length]? = (fn.code[pc]?).map (shift ys.length) := by
  simp [fnWith, List.getElem?_append_right]

theorem memOk_shift (D : UInt64) (M : Nat) (fr : Frame) (m : Nat) (ins : Instr) :
    (shift m ins).memOk D M fr = ins.memOk D M fr := by
  cases ins <;> rfl

/-! ## The relation -/

/-- A suspended activation of `insert cp P` returns to the position of the source's, moved by the
copies at its function's entry. -/
def ActRel (cp : Nat → List Nat) (P : Prog) (a b : Lin.Act) : Prop :=
  b.fn = a.fn ∧ b.pc = a.pc + off cp P a.fn ∧ b.frame = a.frame ∧ b.dst = a.dst

/-- The suspended activations of the two programs are related one by one. -/
def StackRel (cp : Nat → List Nat) (P : Prog) : List Lin.Act → List Lin.Act → Prop
  | [], [] => True
  | a :: st, b :: st' => ActRel cp P a b ∧ StackRel cp P st st'
  | _, _ => False

/-- The target is in the source's state, at the source's position moved by the entry copies. -/
structure Rel (cp : Nat → List Nat) (P : Prog) (s t : Lin.State) : Prop where
  fn : t.fn = s.fn
  pc : t.pc = s.pc + off cp P s.fn
  frame : t.frame = s.frame
  stack : StackRel cp P s.stack t.stack
  mem : t.mem = s.mem
  world : t.world = s.world
  clock : t.clock = s.clock

/-- The copies at an entry run to its end without changing anything but the position. -/
theorem run_copies {κ : CostModel} {D : UInt64} {ω : Oracle} {i : Nat} {fn : Lin.Fn}
    (hf : P.funs[i]? = some fn) :
    ∀ (n : Nat) (t : Lin.State), t.fn = i → t.world.halted = false →
      t.pc + n = (ysOf cp P i fn).length →
      (Lin.sem κ D (insert cp P)).run ω t n = some { t with pc := (ysOf cp P i fn).length }
  | 0, t, _, _, h => by cases t; simp at h; simp [Sem.run, h]
  | n + 1, t, hfn, hw, h => by
    have hj : t.pc < (ysOf cp P i fn).length := by omega
    have hs : Lin.step κ D (insert cp P) ω t = some { t with pc := t.pc + 1 } := by
      rw [Lin.step_fetch hw (by rw [funs_insert, hfn, hf]; rfl) (code_copy _ _ hj) rfl]
      simp [Lin.exec, Flat.Operand.eval, Flat.BinOp.eval, Flat.Frame.set_self]
    rw [Sem.run_succ]
    show (Lin.step κ D (insert cp P) ω t).bind _ = _
    rw [hs, Option.bind_some]; exact run_copies hf n _ hfn hw (by simp; omega)

/-- A state at the entry of a function, with the source's frame, stack and world, runs the entry
copies into the relation. -/
theorem enter {κ : CostModel} {D : UInt64} {ω : Oracle} {s t : Lin.State} (hfn : t.fn = s.fn)
    (hpc : t.pc = 0) (hspc : s.pc = 0) (hfr : t.frame = s.frame)
    (hst : StackRel cp P s.stack t.stack) (hm : t.mem = s.mem) (hw : t.world = s.world)
    (hc : t.clock = s.clock) (hh : s.world.halted = false) :
    ∃ t', (Lin.sem κ D (insert cp P)).run ω t (off cp P s.fn) = some t' ∧ Rel cp P s t' := by
  cases hf : P.funs[s.fn]? with
  | none =>
    refine ⟨t, by simp [off, hf], hfn, ?_, hfr, hst, hm, hw, hc⟩
    simp [off, hf, hpc, hspc]
  | some fn =>
    rw [off_of hf]
    refine ⟨_, run_copies hf _ t (hfn.trans rfl) (hw ▸ hh) (by simp [hpc]), hfn, ?_, hfr, hst, hm, hw, hc⟩
    simp [off_of hf, hspc]

/-- One step of `P` is matched by one step of `insert cp P`, and after a call also by the
callee's entry copies. -/
theorem step_sim {κ : CostModel} {D : UInt64} {ω : Oracle} {s t s' : Lin.State} (hR : Rel cp P s t)
    (hs : Lin.step κ D P ω s = some s') :
    ∃ t' n, 0 < n ∧ (Lin.sem κ D (insert cp P)).run ω t n = some t' ∧ Rel cp P s' t' := by
  by_cases hh : s.world.halted = true
  · rw [Lin.step_halted κ D P ω s hh] at hs; cases hs
    exact ⟨t, 1, Nat.one_pos, Sem.run_one (Lin.step_halted κ D _ ω t (hR.world ▸ hh)), hR⟩
  simp only [Bool.not_eq_true] at hh
  simp only [Lin.step, hh, Bool.false_eq_true, ite_false] at hs
  cases hf : P.funs[s.fn]? with
  | none => simp [hf] at hs
  | some fn =>
  simp only [hf] at hs
  cases hi : fn.code[s.pc]? with
  | none => simp [hi] at hs
  | some ins =>
  simp only [hi] at hs
  split at hs
  case isFalse => cases hs
  rename_i hmo
  have hf' : (insert cp P).funs[t.fn]? = some (fnWith (ysOf cp P s.fn fn) fn) := by
    rw [funs_insert, hR.fn, hf]; rfl
  have hi' : (fnWith (ysOf cp P s.fn fn) fn).code[t.pc]? =
      some (shift (ysOf cp P s.fn fn).length ins) := by
    rw [hR.pc, off_of hf, code_shift, hi]; rfl
  have ht := Lin.step_fetch (κ := κ) (D := D) (ω := ω) (hR.world ▸ hh) hf' hi'
    (by rw [memOk_shift, hR.frame]; exact hmo)
  obtain ⟨hfn, hpc, hfr, hst, hm, hw, hc⟩ := hR
  have hoff := off_of (cp := cp) hf
  cases ins with
  | call g args d =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    obtain ⟨t', hrun, hR'⟩ := enter (κ := κ) (D := D) (ω := ω)
      (s := { s with fn := g, pc := 0, frame := Frame.ofList (args.map (Operand.eval s.frame)),
                     stack := ⟨s.fn, s.pc + 1, s.frame, d⟩ :: s.stack })
      (t := { t with fn := g, pc := 0, frame := Frame.ofList (args.map (Operand.eval t.frame)),
                     stack := ⟨t.fn, t.pc + 1, t.frame, d⟩ :: t.stack })
      rfl rfl rfl (by simp [hfr]) ⟨⟨hfn, by simp [hpc]; omega, hfr, rfl⟩, hst⟩ hm hw hc hh
    refine ⟨t', 1 + off cp P g, by omega, ?_, hR'⟩
    rw [Sem.run_add, Sem.run_one ht, Option.bind_some]; exact hrun
  | ret =>
    simp only [shift, Lin.exec] at ht hs
    cases hss : s.stack with
    | nil => simp [hss] at hs
    | cons a st =>
      rw [hss] at hst
      cases hts : t.stack with
      | nil => rw [hts] at hst; exact hst.elim
      | cons b st' =>
      rw [hts] at hst ht
      obtain ⟨⟨hbf, hbp, hbfr, hbd⟩, hst'⟩ := hst
      simp only [hss, Option.some.injEq] at hs; subst hs
      simp only at ht
      refine ⟨_, 1, Nat.one_pos, Sem.run_one ht, ⟨hbf, hbp, ?_, hst', hm, hw, hc⟩⟩
      simp [hbfr, hbd, hfr, fnWith]
  | jmp l =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    exact ⟨_, 1, Nat.one_pos, Sem.run_one ht, ⟨hfn, by simp [hoff], hfr, hst, hm, hw, hc⟩⟩
  | jz c l =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    refine ⟨_, 1, Nat.one_pos, Sem.run_one ht, ⟨hfn, ?_, hfr, hst, hm, hw, hc⟩⟩
    simp only [hoff, hfr, hpc]; split <;> omega
  | jcmp cs l =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    refine ⟨_, 1, Nat.one_pos, Sem.run_one ht, ⟨hfn, ?_, hfr, hst, hm, hw, hc⟩⟩
    simp only [hoff, hfr, hpc]; split <;> omega
  | _ =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    exact ⟨_, 1, Nat.one_pos, Sem.run_one ht,
      ⟨hfn, by simp only [hoff, hpc]; omega, by simp [hfr, hm, hw], hst, by simp [hm, hfr, hw],
        by simp [hw, hfr, hm], by simp [hc]⟩⟩

/-! ## Well-formedness and the stack bound -/

theorem wf_shift {i fr len m : Nat} {ins : Instr} (h : ins.Wf P i fr len) :
    (shift m ins).Wf (insert cp P) i fr (len + m) := by
  cases ins <;> simp only [shift, Lin.Instr.Wf] at h ⊢ <;> try omega
  all_goals first | exact h | exact ⟨h.1, by omega⟩ | skip
  obtain ⟨hg, ha, gf, hgf, hl, hd⟩ := h
  exact ⟨hg, ha, fnWith (ysOf cp P _ gf) gf, by rw [funs_insert, hgf]; rfl, hl, hd⟩

theorem wf (hw : P.Wf) : (insert cp P).Wf := by
  refine ⟨by simpa [insert] using hw.1, fun i fn' hf' => ?_⟩
  rw [funs_insert] at hf'
  obtain ⟨fn, hf, rfl⟩ := Option.map_eq_some_iff.1 hf'
  obtain ⟨hret, hins⟩ := hw.2 i fn hf
  refine ⟨hret, fun ins hm => ?_⟩
  simp only [fnWith, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨y, hy, rfl⟩ | ⟨ins, hm, rfl⟩
  · have : y < fn.frame := by
      unfold ysOf at hy; split at hy
      · simp at hy
      · exact (List.mem_filter.1 hy).2 |> of_decide_eq_true
    exact ⟨this, fun x hx => by simp at hx; subst hx; exact this⟩
  · simpa [fnWith, Nat.add_comm] using wf_shift (m := (ysOf cp P i fn).length) (hins ins hm)

theorem stackBytes_le (φ : FrameModel) : (insert cp P).stackBytes φ ≤ P.stackBytes φ :=
  stackBytes_le_of rfl (by simp [insert]) fun i fn fn' hf hf' => by
    rw [funs_insert, hf] at hf'; cases hf'
    refine ⟨Nat.le_refl _, fun g args d hm => ?_⟩
    simp only [fnWith, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨y, -, h⟩ | ⟨ins, hm, h⟩
    · cases h
    · cases ins <;> simp only [shift, reduceCtorEq] at h
      cases h; exact ⟨_, _, hm⟩

/-! ## The refinement -/

/-- The pass is a refinement counted in whole frames, which matches each source step by the same
instruction and a call also by the callee's entry copies. -/
def lock (cp : Nat → List Nat) (P : Prog) : Lock P (insert cp P) 0 0 where
  Idx := Unit
  lt _ _ := False
  ltWf := ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩
  R _ := Rel cp P
  init := ⟨(), rfl, by simp [Lin.Prog.init, insert, off, ysOf]; cases P.funs[P.main]? <;> rfl, rfl, trivial, rfl, rfl, rfl⟩
  step {_ _ _ _ _ _ _} h hs :=
    let ⟨t', n, hn, ht, hR⟩ := step_sim h hs
    .inl ⟨(), t', n, hn, ht, hR, by rw [hR.clock, h.clock]; omega⟩
  world h := h.world
  boundary {_ s t} h hs hb := by
    obtain ⟨fn, l, hf, hi⟩ := hb
    refine ⟨by have := h.stack; rw [hs] at this; cases ht : t.stack <;> simp_all [StackRel], _,
      l + off cp P s.fn,
      by rw [funs_insert, h.fn, hf]; rfl, ?_⟩
    rw [h.pc, off_of hf, code_shift, hi]; rfl
  stackBytes φ := by rw [FrameModel.words_zero]; exact stackBytes_le φ
  wf := wf

end Millipede.RegAlloc.EntryCopy
