module

public import Millipede.RegAlloc.Lock

@[expose] public section

/-!
# Identity operations as moves

The lowering emits operations that leave their left operand unchanged: `bor x, a, 0` for a byte
widened to a word and `mul i, i, 1` for the index of a byte array. `idOps` rewrites every
`bin op x a (imm w)` whose immediate is a right identity of `op` (`BinOp.rightId`) to `mov x a`.
A move of a location to itself selects to no code, so `bor x, x, 0` and `mul i, i, 1` disappear,
and any other identity operation becomes a copy.

The rewritten instruction executes exactly as the original (`exec_idOp`), and the pass changes no
frame, call, return operand or jump, so the program steps exactly as the original from every
state (`step_idOps`), its stack bound is no larger under every frame model (`stackBytes_idOps`),
and it is a lock-step refinement whose relation is equality (`Lock.idOps`), which `Lock.trans`
puts in front of the allocation.
-/

namespace Millipede.RegAlloc

open Lin (Prog Instr)
open Flat (BinOp Operand)

/-- `w` is a right identity of `op`: `op.eval a w = a` for every `a` (`BinOp.eval_rightId`). -/
def _root_.Millipede.Flat.BinOp.rightId : BinOp → UInt64 → Bool
  | .add, w | .sub, w | .bor, w | .bxor, w | .shl, w | .shr, w => w == 0
  | .mul, w | .udiv, w => w == 1
  | _, _ => false

theorem _root_.Millipede.Flat.BinOp.eval_rightId {op : BinOp} {w : UInt64} (h : op.rightId w = true)
    (a : UInt64) : op.eval a w = a := by
  cases op <;> simp only [BinOp.rightId, beq_iff_eq, Bool.false_eq_true] at h <;> subst h <;>
    simp [BinOp.eval]

/-- An identity operation as a move; every other instruction unchanged. -/
def idOp : Instr → Instr
  | .bin op x a (.imm w) => if op.rightId w then .mov x a else .bin op x a (.imm w)
  | i => i

/-- The function with its identity operations as moves. -/
def idOpsFn (fn : Lin.Fn) : Lin.Fn := { fn with code := fn.code.map idOp }

/-- The program with its identity operations as moves. -/
def idOps (P : Prog) : Prog := { P with funs := P.funs.map idOpsFn }

theorem exec_idOp (costModel : CostModel) (oracle : Oracle) (P : Prog) (fn : Lin.Fn) (i : Instr)
    (s : Lin.State) :
    Lin.exec costModel oracle (idOps P) (idOpsFn fn) (idOp i) s = Lin.exec costModel oracle P fn i s := by
  unfold idOp
  split
  · rename_i op x a w
    split
    · rename_i h
      simp only [Lin.exec, Operand.eval, BinOp.eval_rightId h]
    · rfl
  · cases i <;> first | rfl | simp [Lin.exec, idOps, idOpsFn, Option.map_map, Function.comp_def]

theorem memOk_idOp (b : Blocks) (fr : Flat.Frame) (i : Instr) :
    (idOp i).memOk b fr = i.memOk b fr := by
  unfold idOp; split
  · split <;> rfl
  · rfl

/-- The rewritten program steps exactly as the original from every state. -/
theorem step_idOps (costModel : CostModel) (P : Prog) (oracle : Oracle) (s : Lin.State) :
    Lin.step costModel (idOps P) oracle s = Lin.step costModel P oracle s := by
  simp only [Lin.step, idOps, List.getElem?_map]
  split
  · rfl
  · cases P.funs[s.fn]? with
    | none => rfl
    | some fn =>
      simp only [Option.map_some, idOpsFn, List.getElem?_map]
      cases fn.code[s.pc]? with
      | none => rfl
      | some i =>
        simp only [Option.map_some, memOk_idOp]
        split
        · exact exec_idOp costModel oracle P fn i s
        · rfl

/-- The rewrite keeps every call, so its stack bound is no larger. -/
theorem stackBytes_idOps (frameModel : FrameModel) (P : Prog) : (idOps P).stackBytes frameModel ≤ P.stackBytes frameModel := by
  refine stackBytes_le_of rfl (by simp [idOps]) fun i fn fn' hf hf' => ?_
  simp only [idOps, List.getElem?_map, hf, Option.map_some, Option.some.injEq] at hf'
  subst hf'
  refine ⟨Nat.le_refl _, rfl, fun g a d hm => ⟨a, d, ?_⟩, fun ins' hm _ => ?_⟩
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
    unfold idOp at he
    split at he <;> (try split at he) <;> cases he <;> exact hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    refine ⟨i, hi, ?_⟩
    unfold idOp; split <;> (try split) <;> simp_all [Lin.Instr.cStack]

theorem wf_idOp {P : Prog} {i fr len : Nat} {ins : Instr} (h : ins.Wf P i fr len) :
    (idOp ins).Wf (idOps P) i fr len := by
  unfold idOp
  split
  · split
    · exact ⟨h.1, fun y hy => h.2 y (List.mem_cons.2 (Or.inl (List.mem_singleton.1 hy)))⟩
    · exact h
  · cases ins with
    | call g args d =>
      obtain ⟨h1, h2, gf, h3, h4, h5⟩ := h
      exact ⟨h1, h2, idOpsFn gf, by simp [idOps, h3], h4, h5⟩
    | _ => exact h

/-- The rewritten program is well formed when the original is. -/
theorem wf_idOps {P : Prog} (h : P.Wf) : (idOps P).Wf := by
  refine ⟨by simpa [idOps] using h.1, fun i fn hfn => ?_⟩
  simp only [idOps, List.getElem?_map, Option.map_eq_some_iff] at hfn
  obtain ⟨fn₀, h₀, rfl⟩ := hfn
  obtain ⟨hr, hc⟩ := h.2 i fn₀ h₀
  refine ⟨hr, fun ins hins => ?_⟩
  simp only [idOpsFn, List.mem_map] at hins
  obtain ⟨ins₀, hm, rfl⟩ := hins
  simpa [idOpsFn] using wf_idOp (hc ins₀ hm)

/-- The rewrite is a lock-step refinement whose relation is equality, counted in whole frames. -/
def Lock.idOps (P : Prog) : Lock P (idOps P) 0 0 := LockStep.lock
  { R := Eq
    init _ := rfl
    step := fun h hs => ⟨_, h ▸ (step_idOps _ P _ _).trans hs, rfl⟩
    world := fun h => h ▸ rfl
    blocks := fun h => h ▸ rfl
    clock := fun h => h ▸ rfl
    boundary := fun {s t} h h1 h2 => by
      subst h
      obtain ⟨fn, l, hf, hc⟩ := h2
      exact ⟨h1, idOpsFn fn, l, by simp [RegAlloc.idOps, hf], by simp [idOpsFn, hc, idOp]⟩
    stackBytes := fun frameModel => by rw [FrameModel.words_zero]; exact stackBytes_idOps frameModel P
    wf := wf_idOps
    mainData := by simp only [Lin.Prog.mainData, RegAlloc.idOps, List.getElem?_map, Option.map_map]; cases P.funs[P.main]? <;> rfl }

end Millipede.RegAlloc
