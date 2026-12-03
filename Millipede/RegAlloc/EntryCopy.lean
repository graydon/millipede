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

A function that reads a slot before writing it relies on the frame starting at zero, which a
convention that passes only the arguments does not give at entry. A call starts its callee in a
frame that holds the call's argument words and zero in every slot beyond them, and `main` starts
in the zero frame. The pass therefore puts an instruction `y := 0` at the entry of function `i` for
each slot `y` of a list `zs[i]` in which every call of `i` passes zero, either as the immediate `0`
or by passing fewer words. When `main` starts with a conditional jump, which may be the head of a
reactor loop, it gets no entry instructions at all.

`insert cp zs P` adds the zeros of `zs` and the copies of the slots `cp i` to each function `i`,
keeping only slots inside the function's frame. Its result is a refinement of `P` (`lock`). Each
step of `P` is matched by the same instruction of the result, a call also by the instructions at
the callee's entry, and the first step also by those at `main`'s entry. These instructions change
nothing but the position and cost nothing, so the result has the same events and no larger clock.
The pass keeps every frame and every call, so the stack bound is unchanged.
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

/-- The copy `y := y + 0`. -/
def copyIns (y : Nat) : Instr := .bin .add y (.slot y) (.imm 0)

/-- The instruction `y := 0`. -/
def zeroIns (y : Nat) : Instr := .mov y (.imm 0)

/-- Function `fn` with the instructions `pre` at its entry. -/
def fnWith (pre : List Instr) (fn : Lin.Fn) : Lin.Fn :=
  { fn with code := pre ++ fn.code.map (shift pre.length) }

/-- Whether every call of function `i` in `P` passes zero in slot `y`, as the immediate `0` or by
passing fewer than `y + 1` argument words, so that slot `y` of `i`'s frame is zero when a call
enters `i`. -/
def argsZero (P : Prog) (i y : Nat) : Bool :=
  P.funs.all fun fn => fn.code.all fun
    | .call g args _ => g != i || args.getD y (.imm 0) == .imm 0
    | _ => true

/-- Whether `main` starts with a conditional jump, which may be the head of a reactor loop. -/
def mainJumps (P : Prog) : Bool :=
  match (P.funs[P.main]?).bind (fun fn => fn.code[0]?) with
  | some (Instr.jz _ _) => true
  | _ => false

/-- The copies of the slots of `ys` inside the frame of `fn`. -/
def copyPre (ys : List Nat) (fn : Lin.Fn) : List Instr := (ys.filter (· < fn.frame)).map copyIns

/-- Whether every call of `P` passes zero in each slot of `zs[g]` of its callee `g`, as the
immediate `0` or by passing fewer words. -/
def zerosOk (P : Prog) (zs : List (List Nat)) : Bool :=
  P.funs.all fun fn => fn.code.all fun
    | .call g args _ => (zs.getD g []).all fun y => args.getD y (.imm 0) == .imm 0
    | _ => true

theorem argsZero_of_zerosOk {zs : List (List Nat)} {P : Prog} (h : zerosOk P zs = true) {i y : Nat}
    (hy : y ∈ zs.getD i []) : argsZero P i y = true := by
  simp only [zerosOk, argsZero, List.all_eq_true] at h ⊢
  intro fn hfn ins hins
  have := h fn hfn ins hins
  split
  · rename_i g args d
    by_cases hg : g = i
    · subst hg
      simp only [List.all_eq_true] at this
      simpa using this y hy
    · simp [hg]
  · rfl

/-- The zeros of the slots of `zs[i]` inside the frame of `fn`, when `ok`. -/
def zeroPre (ok : Bool) (zs : List (List Nat)) (i : Nat) (fn : Lin.Fn) : List Instr :=
  if ok then ((zs.getD i []).filter (· < fn.frame)).map zeroIns else []

@[simp] theorem zeroPre_nil (ok : Bool) (i : Nat) (fn : Lin.Fn) : zeroPre ok [] i fn = [] := by
  cases ok <;> simp [zeroPre]

/-- The instructions put at the entry of function `i` of `P`, which is `fn`: the zeros of
`zeroPre`, then a copy of each slot of `cp i` inside the frame. `main` gets none of them when it
starts with a conditional jump. The pass passes `zerosOk P zs` as `ok`, computed once. -/
def preOf (cp : Nat → List Nat) (ok : Bool) (zs : List (List Nat)) (P : Prog) (i : Nat)
    (fn : Lin.Fn) : List Instr :=
  if i = P.main then
    if mainJumps P then [] else zeroPre ok zs i fn ++ copyPre (cp i) fn
  else zeroPre ok zs i fn ++ copyPre (cp i) fn

/-- The pass: `P` with the entry instructions of `cp` and `zs` in every function. -/
def insert (cp : Nat → List Nat) (zs : List (List Nat)) (P : Prog) : Prog :=
  let ok := zerosOk P zs
  { P with funs := P.funs.mapIdx fun i fn => fnWith (preOf cp ok zs P i fn) fn }

/-- The number of instructions at the entry of function `i`. -/
def off (cp : Nat → List Nat) (zs : List (List Nat)) (P : Prog) (i : Nat) : Nat :=
  ((P.funs[i]?).map fun fn => (preOf cp (zerosOk P zs) zs P i fn).length).getD 0

variable {cp : Nat → List Nat} {zs : List (List Nat)} {P : Prog}

theorem funs_insert (i : Nat) :
    (insert cp zs P).funs[i]? = (P.funs[i]?).map fun fn => fnWith (preOf cp (zerosOk P zs) zs P i fn) fn := by
  simp [insert]

theorem off_of {i : Nat} {fn : Lin.Fn} (h : P.funs[i]? = some fn) :
    off cp zs P i = (preOf cp (zerosOk P zs) zs P i fn).length := by
  simp [off, h]

theorem code_pre (pre : List Instr) (fn : Lin.Fn) {j : Nat} (h : j < pre.length) :
    (fnWith pre fn).code[j]? = some pre[j] := by
  simp only [fnWith]
  rw [List.getElem?_append_left h]; simp [h]

theorem code_shift (pre : List Instr) (fn : Lin.Fn) (pc : Nat) :
    (fnWith pre fn).code[pc + pre.length]? = (fn.code[pc]?).map (shift pre.length) := by
  simp [fnWith, List.getElem?_append_right]

theorem memOk_shift (b : Blocks) (fr : Frame) (m : Nat) (ins : Instr) :
    (shift m ins).memOk b fr = ins.memOk b fr := by
  cases ins <;> rfl

/-- The pass keeps every function's block size. -/
theorem data_insert (g : Nat) :
    ((insert cp zs P).funs[g]?.map (·.data)) = P.funs[g]?.map (·.data) := by
  rw [funs_insert]; cases P.funs[g]? <;> rfl

/-- An entry instruction is a copy of a slot of the frame, or a zero of one in which every call of
the function passes zero. -/
theorem mem_preOf {i : Nat} {fn : Lin.Fn} {ins : Instr} (h : ins ∈ preOf cp (zerosOk P zs) zs P i fn) :
    ∃ y, y < fn.frame ∧ (ins = copyIns y ∨ (y ∈ zs.getD i [] ∧ argsZero P i y = true ∧ ins = zeroIns y)) := by
  have hc : ins ∈ zeroPre (zerosOk P zs) zs i fn ++ copyPre (cp i) fn →
      ∃ y, y < fn.frame ∧ (ins = copyIns y ∨ (y ∈ zs.getD i [] ∧ argsZero P i y = true ∧ ins = zeroIns y)) := by
    unfold zeroPre
    split
    · rename_i hok
      simp only [copyPre, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro (⟨y, ⟨hm, hy⟩, rfl⟩ | ⟨y, ⟨-, hy⟩, rfl⟩)
      · exact ⟨y, hy, .inr ⟨hm, argsZero_of_zerosOk hok hm, rfl⟩⟩
      · exact ⟨y, hy, .inl rfl⟩
    · simp only [copyPre, List.nil_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      rintro ⟨y, ⟨-, hy⟩, rfl⟩
      exact ⟨y, hy, .inl rfl⟩
  unfold preOf at h
  split at h
  · split at h
    · simp at h
    · exact hc h
  · exact hc h

/-- Instruction `ins`, run in frame `fr`, changes nothing but the position. -/
def Keeps (fr : Frame) (ins : Instr) : Prop :=
  (∀ b, ins.memOk b fr = true) ∧
    ∀ costModel oracle Q fn (s : Lin.State), s.frame = fr → Lin.exec costModel oracle Q fn ins s = some { s with pc := s.pc + 1 }

/-- The entry instructions of function `i` change nothing but the position in a frame that is
zero in every slot in which every call of `i` passes zero. -/
theorem keeps_pre {i : Nat} {fn : Lin.Fn} {fr : Frame}
    (hz : ∀ y ∈ zs.getD i [], argsZero P i y = true → fr y = 0) :
    ∀ ins ∈ preOf cp (zerosOk P zs) zs P i fn, Keeps fr ins := by
  intro ins h
  obtain ⟨y, -, rfl | ⟨hm, ha, rfl⟩⟩ := mem_preOf h
  · exact ⟨fun _ => rfl, fun costModel oracle Q fn s _ => by
      simp [copyIns, Lin.exec, Flat.Operand.eval, Flat.BinOp.eval, Flat.Frame.set_self]⟩
  · refine ⟨fun _ => rfl, fun costModel oracle Q fn s hs => ?_⟩
    have h0 : s.frame.set y 0 = s.frame := by
      subst hs; have := Flat.Frame.set_self s.frame y; rwa [hz y hm ha] at this
    simp [zeroIns, Lin.exec, Flat.Operand.eval, h0]

/-- A call of function `g` enters it in a frame that is zero in every slot in which every call of
`g` passes zero. -/
theorem argsZero_call {i pc g d : Nat} {fn : Lin.Fn} {args : List Operand} {fr : Frame}
    (hf : P.funs[i]? = some fn) (hi : fn.code[pc]? = some (.call g args d)) {y : Nat}
    (hy : argsZero P g y = true) : Frame.ofList (args.map (Operand.eval fr)) y = 0 := by
  simp only [argsZero, List.all_eq_true] at hy
  have := hy fn (List.mem_of_getElem? hf) _ (List.mem_of_getElem? hi)
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  simp only [Frame.ofList, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
  cases h : args[y]? <;> simp_all [Operand.eval]

/-- The instruction at state `u` of program `Q` is not a call. -/
def NoCall (Q : Prog) (u : Lin.State) : Prop :=
  ∀ fn g args d, Q.funs[u.fn]? = some fn → fn.code[u.pc]? ≠ some (.call g args d)

/-- Each state that the run of `Q` from `t` reaches strictly between its start and its `n`th step is
at an instruction that is not a call. -/
def Inner (costModel : CostModel) (oracle : Oracle) (Q : Prog) (t : Lin.State) (n : Nat) :
    Prop :=
  ∀ m u, 0 < m → m < n → (Lin.sem costModel Q).run oracle t m = some u → NoCall Q u

theorem inner_one {costModel : CostModel} {oracle : Oracle} {Q : Prog} {t : Lin.State} :
    Inner costModel oracle Q t 1 := fun _ _ h0 h1 => absurd h1 (by omega)

/-- An entry instruction is not a call. -/
theorem pre_not_call {i : Nat} {fn : Lin.Fn} {g : Nat} {args : List Operand} {d : Nat} :
    Instr.call g args d ∉ preOf cp (zerosOk P zs) zs P i fn := fun h => by
  obtain ⟨y, -, h | ⟨-, h⟩⟩ := mem_preOf h <;> simp [copyIns, zeroIns] at h

/-- A state among the entry instructions of its function is not at a call. -/
theorem noCall_pre {i : Nat} {fn : Lin.Fn} (hf : P.funs[i]? = some fn) {t : Lin.State} (hfn : t.fn = i)
    (hpc : t.pc < (preOf cp (zerosOk P zs) zs P i fn).length) : NoCall (insert cp zs P) t := by
  intro fn' g args d hf' hc
  rw [funs_insert, hfn, hf] at hf'
  simp only [Option.map_some, Option.some.injEq] at hf'; subst hf'
  rw [code_pre _ _ hpc, Option.some.injEq] at hc
  exact pre_not_call (hc ▸ List.getElem_mem hpc)

/-! ## The relation -/

/-- A suspended activation of `insert cp zs P` returns to the position of the source's, moved by the
copies at its function's entry. -/
def ActRel (cp : Nat → List Nat) (zs : List (List Nat)) (P : Prog) (a b : Lin.Act) : Prop :=
  b.fn = a.fn ∧ b.pc = a.pc + off cp zs P a.fn ∧ b.frame = a.frame ∧ b.dst = a.dst

/-- The suspended activations of the two programs are related one by one. -/
def StackRel (cp : Nat → List Nat) (zs : List (List Nat)) (P : Prog) : List Lin.Act → List Lin.Act → Prop
  | [], [] => True
  | a :: st, b :: st' => ActRel cp zs P a b ∧ StackRel cp zs P st st'
  | _, _ => False

/-- The target is in the source's state, at the source's position moved by the entry copies. -/
structure Rel (cp : Nat → List Nat) (zs : List (List Nat)) (P : Prog) (s t : Lin.State) : Prop where
  fn : t.fn = s.fn
  pc : t.pc = s.pc + off cp zs P s.fn
  frame : t.frame = s.frame
  stack : StackRel cp zs P s.stack t.stack
  mem : t.mem = s.mem
  world : t.world = s.world
  clock : t.clock = s.clock
  blocks : t.blocks = s.blocks

/-- The entry instructions run without changing anything but the position, as far as they
reach. -/
theorem run_pre {costModel : CostModel} {oracle : Oracle} {i : Nat} {fn : Lin.Fn}
    (hf : P.funs[i]? = some fn) :
    ∀ (n : Nat) (t : Lin.State), t.fn = i → t.world.halted = false →
      (∀ ins ∈ preOf cp (zerosOk P zs) zs P i fn, Keeps t.frame ins) → t.pc + n ≤ (preOf cp (zerosOk P zs) zs P i fn).length →
      (Lin.sem costModel (insert cp zs P)).run oracle t n = some { t with pc := t.pc + n }
  | 0, t, _, _, _, _ => by cases t; simp [Sem.run]
  | n + 1, t, hfn, hw, hk, h => by
    have hj : t.pc < (preOf cp (zerosOk P zs) zs P i fn).length := by omega
    have hkj := hk _ (List.getElem_mem hj)
    have hs : Lin.step costModel (insert cp zs P) oracle t = some { t with pc := t.pc + 1 } := by
      rw [Lin.step_fetch hw (by rw [funs_insert, hfn, hf]; rfl) (code_pre _ _ hj) (hkj.1 _)]
      exact hkj.2 costModel oracle _ _ t rfl
    rw [Sem.run_succ]
    show (Lin.step costModel (insert cp zs P) oracle t).bind _ = _
    rw [hs, Option.bind_some]
    have := run_pre (costModel := costModel) (oracle := oracle) hf n { t with pc := t.pc + 1 } hfn hw hk (by simp; omega)
    rw [this]; simp only [Option.some.injEq]; congr 1; omega

/-- A state at the entry of a function, with the source's frame, stack and world, runs the entry
copies into the relation. -/
theorem enter {costModel : CostModel} {oracle : Oracle} {s t : Lin.State} (hfn : t.fn = s.fn)
    (hpc : t.pc = 0) (hspc : s.pc = 0) (hfr : t.frame = s.frame)
    (hst : StackRel cp zs P s.stack t.stack) (hm : t.mem = s.mem) (hw : t.world = s.world)
    (hc : t.clock = s.clock) (hb : t.blocks = s.blocks) (hh : s.world.halted = false)
    (hz : ∀ y ∈ zs.getD s.fn [], argsZero P s.fn y = true → t.frame y = 0) :
    ∃ t', (Lin.sem costModel (insert cp zs P)).run oracle t (off cp zs P s.fn) = some t' ∧ Rel cp zs P s t' ∧
      ∀ m u, m < off cp zs P s.fn → (Lin.sem costModel (insert cp zs P)).run oracle t m = some u →
        NoCall (insert cp zs P) u := by
  cases hf : P.funs[s.fn]? with
  | none =>
    refine ⟨t, by simp [off, hf], ⟨hfn, ?_, hfr, hst, hm, hw, hc, hb⟩, fun m u hm => by simp [off, hf] at hm⟩
    simp [off, hf, hpc, hspc]
  | some fn =>
    rw [off_of hf]
    refine ⟨_, run_pre hf _ t (hfn.trans rfl) (hw ▸ hh) (keeps_pre hz) (by simp [hpc]),
      ⟨hfn, ?_, hfr, hst, hm, hw, hc, hb⟩, fun m u hm hu => ?_⟩
    · simp [off_of hf, hspc, hpc]
    · rw [run_pre hf m t (hfn.trans rfl) (hw ▸ hh) (keeps_pre hz) (by omega)] at hu
      cases hu
      exact noCall_pre hf hfn (by simp [hpc]; exact hm)

/-- One step of `P` is matched by one step of `insert cp zs P`, and after a call also by the
callee's entry copies. -/
theorem step_sim {costModel : CostModel} {oracle : Oracle} {s t s' : Lin.State} (hR : Rel cp zs P s t)
    (hs : Lin.step costModel P oracle s = some s') :
    ∃ t' n, 0 < n ∧ (Lin.sem costModel (insert cp zs P)).run oracle t n = some t' ∧ Rel cp zs P s' t' ∧
      Inner costModel oracle (insert cp zs P) t n := by
  by_cases hh : s.world.halted = true
  · rw [Lin.step_halted costModel P oracle s hh] at hs; cases hs
    exact ⟨t, 1, Nat.one_pos, Sem.run_one (Lin.step_halted costModel _ oracle t (hR.world ▸ hh)), hR, inner_one⟩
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
  have hf' : (insert cp zs P).funs[t.fn]? = some (fnWith (preOf cp (zerosOk P zs) zs P s.fn fn) fn) := by
    rw [funs_insert, hR.fn, hf]; rfl
  have hi' : (fnWith (preOf cp (zerosOk P zs) zs P s.fn fn) fn).code[t.pc]? =
      some (shift (preOf cp (zerosOk P zs) zs P s.fn fn).length ins) := by
    rw [hR.pc, off_of hf, code_shift, hi]; rfl
  have ht := Lin.step_fetch (costModel := costModel) (oracle := oracle) (hR.world ▸ hh) hf' hi'
    (by rw [memOk_shift, hR.frame, hR.blocks]; exact hmo)
  obtain ⟨hfn, hpc, hfr, hst, hm, hw, hc, hb⟩ := hR
  have hoff := off_of (cp := cp) (zs := zs) hf
  cases ins with
  | call g args d =>
    simp only [shift, Lin.exec, data_insert] at ht hs; cases hs
    obtain ⟨t', hrun, hR', hin⟩ := enter (costModel := costModel) (oracle := oracle)
      (s := { s with fn := g, pc := 0, frame := Frame.ofList (args.map (Operand.eval s.frame)),
                     stack := ⟨s.fn, s.pc + 1, s.frame, d⟩ :: s.stack,
                     mem := s.blocks.enterHeap s.mem ((P.funs[g]?.map (·.data)).getD 0),
                     blocks := s.blocks.push ((P.funs[g]?.map (·.data)).getD 0) })
      (t := { t with fn := g, pc := 0, frame := Frame.ofList (args.map (Operand.eval t.frame)),
                     stack := ⟨t.fn, t.pc + 1, t.frame, d⟩ :: t.stack,
                     mem := t.blocks.enterHeap t.mem ((P.funs[g]?.map (·.data)).getD 0),
                     blocks := t.blocks.push ((P.funs[g]?.map (·.data)).getD 0) })
      rfl rfl rfl (by simp [hfr]) ⟨⟨hfn, by simp [hpc]; omega, hfr, rfl⟩, hst⟩ (by simp [hm, hb]) hw hc
      (by simp [hb]) hh
      (fun _ _ hy => argsZero_call hf hi hy)
    refine ⟨t', 1 + off cp zs P g, by omega, ?_, hR', fun m u h0 hm hu => ?_⟩
    · rw [Sem.run_add, Sem.run_one ht, Option.bind_some]; exact hrun
    · obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨m - 1, by omega⟩
      rw [Sem.run_add, Sem.run_one ht, Option.bind_some] at hu
      exact hin m' u (by simpa using hm) hu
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
      refine ⟨_, 1, Nat.one_pos, Sem.run_one ht, ⟨hbf, hbp, ?_, hst', hm, hw, hc, by simp [hb]⟩, inner_one⟩
      simp [hbfr, hbd, hfr, fnWith]
  | jmp l =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    exact ⟨_, 1, Nat.one_pos, Sem.run_one ht, ⟨hfn, by simp [hoff], hfr, hst, hm, hw, hc, hb⟩, inner_one⟩
  | jz c l =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    refine ⟨_, 1, Nat.one_pos, Sem.run_one ht, ⟨hfn, ?_, hfr, hst, hm, hw, hc, hb⟩, inner_one⟩
    simp only [hoff, hfr, hpc]; split <;> omega
  | jcmp cs l =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    refine ⟨_, 1, Nat.one_pos, Sem.run_one ht, ⟨hfn, ?_, hfr, hst, hm, hw, hc, hb⟩, inner_one⟩
    simp only [hoff, hfr, hpc]; split <;> omega
  | _ =>
    simp only [shift, Lin.exec] at ht hs; cases hs
    exact ⟨_, 1, Nat.one_pos, Sem.run_one ht,
      ⟨hfn, by simp only [hoff, hpc]; omega, by simp [hfr, hm, hw, hb], hst, by simp [hm, hfr, hw],
        by simp [hw, hfr, hm], by simp [hc], by simp [hb, hfr]⟩, inner_one⟩

/-! ## Well-formedness and the stack bound -/

theorem wf_shift {i fr len m : Nat} {ins : Instr} (h : ins.Wf P i fr len) :
    (shift m ins).Wf (insert cp zs P) i fr (len + m) := by
  cases ins <;> simp only [shift, Lin.Instr.Wf] at h ⊢ <;> try omega
  all_goals first | exact h | exact ⟨h.1, by omega⟩ | skip
  obtain ⟨hg, ha, gf, hgf, hl, hd⟩ := h
  exact ⟨hg, ha, fnWith (preOf cp (zerosOk P zs) zs P _ gf) gf, by rw [funs_insert, hgf]; rfl, hl, hd⟩

theorem wf (hw : P.Wf) : (insert cp zs P).Wf := by
  refine ⟨by simpa [insert] using hw.1, fun i fn' hf' => ?_⟩
  rw [funs_insert] at hf'
  obtain ⟨fn, hf, rfl⟩ := Option.map_eq_some_iff.1 hf'
  obtain ⟨hret, hins⟩ := hw.2 i fn hf
  refine ⟨hret, fun ins hm => ?_⟩
  simp only [fnWith, List.mem_append, List.mem_map] at hm
  rcases hm with hm | ⟨ins, hm, rfl⟩
  · obtain ⟨y, hy, rfl | ⟨-, -, rfl⟩⟩ := mem_preOf hm
    · exact ⟨hy, fun x hx => by simp at hx; subst hx; exact hy⟩
    · exact ⟨hy, fun x hx => by simp at hx⟩
  · simpa [fnWith, Nat.add_comm] using wf_shift (m := (preOf cp (zerosOk P zs) zs P i fn).length) (hins ins hm)

theorem stackBytes_le (frameModel : FrameModel) : (insert cp zs P).stackBytes frameModel ≤ P.stackBytes frameModel :=
  stackBytes_le_of rfl (by simp [insert]) fun i fn fn' hf hf' => by
    rw [funs_insert, hf] at hf'; cases hf'
    refine ⟨Nat.le_refl _, rfl, fun g args d hm => ?_, fun ins' hm hpos => ?_⟩
    · simp only [fnWith, List.mem_append, List.mem_map] at hm
      rcases hm with hm | ⟨ins, hm, h⟩
      · obtain ⟨y, -, h | ⟨-, -, h⟩⟩ := mem_preOf hm <;> cases h
      · cases ins <;> simp only [shift, reduceCtorEq] at h
        cases h; exact ⟨_, _, hm⟩
    · simp only [fnWith, List.mem_append, List.mem_map] at hm
      rcases hm with hm | ⟨ins, hm, rfl⟩
      · obtain ⟨y, -, h | ⟨-, -, h⟩⟩ := mem_preOf hm <;> subst h <;> simp [Lin.Instr.cStack, copyIns, zeroIns] at hpos
      · exact ⟨ins, hm, by cases ins <;> simp [shift, Lin.Instr.cStack]⟩

/-! ## The refinement -/

/-- A step from the entry of a function with no activation suspended, in a frame that is zero in
every slot in which every call of the function passes zero, is matched by the function's entry
instructions followed by the same step. -/
theorem step_entry {costModel : CostModel} {oracle : Oracle} {s s' : Lin.State}
    (hpc : s.pc = 0) (hst : s.stack = []) (hh : s.world.halted = false)
    (hz : ∀ y ∈ zs.getD s.fn [], argsZero P s.fn y = true → s.frame y = 0)
    (hs : Lin.step costModel P oracle s = some s') :
    ∃ t' n, 0 < n ∧ (Lin.sem costModel (insert cp zs P)).run oracle s n = some t' ∧
      Rel cp zs P s' t' := by
  obtain ⟨t₁, h₁, hR₁, -⟩ := enter (cp := cp) (zs := zs) (costModel := costModel) (oracle := oracle)
    (s := s) (t := s) rfl hpc hpc rfl (by rw [hst]; trivial) rfl rfl rfl rfl hh hz
  obtain ⟨t', n, hn, h', hR', -⟩ := step_sim hR₁ hs
  exact ⟨t', off cp zs P s.fn + n, by omega, by rw [Sem.run_add, h₁, Option.bind_some]; exact h', hR'⟩

/-- The pass is a refinement counted in whole frames. Each source step is matched by the same
instruction, a call also by the callee's entry instructions, and the first step also by `main`'s. -/
def lock (cp : Nat → List Nat) (zs : List (List Nat)) (P : Prog) : Lock P (insert cp zs P) 0 0 where
  Idx := Unit
  lt _ _ := False
  ltWf := ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩
  R _ s t := Rel cp zs P s t ∨ ∃ start, s = P.init start ∧ t = (insert cp zs P).init start
  init start := ⟨(), .inr ⟨start, rfl, rfl⟩⟩
  step {_ _ _ _ _ _} h hs := by
    rcases h with h | ⟨start, rfl, rfl⟩
    · obtain ⟨t', n, hn, ht, hR, -⟩ := step_sim h hs
      exact .inl ⟨(), t', n, hn, ht, .inl hR, by rw [hR.clock, h.clock]; omega⟩
    · obtain ⟨t', n, hn, ht, hR⟩ := step_entry (s := P.init start) rfl rfl rfl (fun _ _ _ => rfl) hs
      exact .inl ⟨(), t', n, hn, ht, .inl hR, by rw [hR.clock]; simp [Lin.Prog.init]⟩
  world h := by
    rcases h with h | ⟨start, rfl, rfl⟩
    · exact h.world
    · rfl
  blocks h := by
    rcases h with h | ⟨start, rfl, rfl⟩
    · exact h.blocks
    · rfl
  boundary {_ s t} h hs hb := by
    obtain ⟨fn, l, hf, hi⟩ := hb
    rcases h with h | ⟨start, rfl, rfl⟩
    · refine ⟨by have := h.stack; rw [hs] at this; cases ht : t.stack <;> simp_all [StackRel], _,
        l + off cp zs P s.fn,
        by rw [funs_insert, h.fn, hf]; rfl, ?_⟩
      rw [h.pc, off_of hf, code_shift, hi]; rfl
    · simp only [Lin.Prog.init] at hf hi
      have hj : mainJumps P = true := by simp [mainJumps, hf, hi]
      have hp : preOf cp (zerosOk P zs) zs P P.main fn = [] := by simp [preOf, hj]
      refine ⟨rfl, _, l, by rw [show ((insert cp zs P).init start).fn = P.main from rfl, funs_insert, hf]; rfl, ?_⟩
      simp only [Lin.Prog.init]
      simp [hp, fnWith, hi, shift]
  stackBytes frameModel := by rw [FrameModel.words_zero]; exact stackBytes_le frameModel
  wf := wf
  mainData := by simp only [Lin.Prog.mainData, insert, List.getElem?_mapIdx, Option.map_map]; cases P.funs[P.main]? <;> rfl

end Millipede.RegAlloc.EntryCopy
