module

public import Millipede.Object.ModuleBudget

@[expose] public section

/-!
# Instruction counts of a renamed function

Selection and the instruction counts read the program at a function's position only through the
function's own frame, its live sets, and the frame, returned words and live set at the entry of
each callee. `CallAgree` says that a function in a module's view and its renamed copy in the
program the modules make together agree on all of these, and the instruction counts of the two
then agree at every instruction, on x64 and on arm64.
-/

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

theorem silentHead_ren (renumbering : Nat → Nat) (x : Instr) (p r : Nat) :
    Sel.silentHead (x.ren renumbering) p r = Sel.silentHead x p r := by
  cases x <;> rfl

theorem tickPrefix_ren (renumbering : Nat → Nat) :
    ∀ (is : List Instr) (p : Nat), Sel.tickPrefix (is.map (Instr.ren renumbering)) p = Sel.tickPrefix is p
  | [], _ => rfl
  | x :: is, p => by simp only [List.map_cons, Sel.tickPrefix, silentHead_ren, tickPrefix_ren renumbering is]

theorem jumpSilent_ren (renumbering : Nat → Nat) (code : List Instr) (p l : Nat) :
    Sel.jumpSilent (code.map (Instr.ren renumbering)) p l = Sel.jumpSilent code p l := by
  simp only [Sel.jumpSilent, ← List.map_drop, tickPrefix_ren]

/-- What selection and the instruction counts read of view `V` with live sets `lv` at function `i`,
whose code is `fn`, agrees with what they read of program `P'` with live sets `lv'` at `i'`, where
`fn` is renamed by `renumbering`: the function's frame and live sets, and at each callee its frame,
returned words and live set at its entry. -/
structure CallAgree (V P' : Lin.Prog) (lv lv' : LiveSets) (i i' : Nat) (renumbering : Nat → Nat)
    (fn : Lin.Fn) : Prop where
  self : V.funs[i]? = some fn
  frame : Sel.calleeFrame P' i' = fn.frame
  row : ∀ pc, RegAlloc.liveAt lv' i' pc = RegAlloc.liveAt lv i pc
  callee : ∀ g a d, Instr.call g a d ∈ fn.code →
    (P'.funs[renumbering g]?).map (fun f => (f.frame, f.ret.length)) =
      (V.funs[g]?).map (fun f => (f.frame, f.ret.length)) ∧
    RegAlloc.liveAt lv' (renumbering g) 0 = RegAlloc.liveAt lv g 0

section
variable {V P' : Lin.Prog} {lv lv' : LiveSets} {i i' : Nat} {renumbering : Nat → Nat} {fn : Lin.Fn}

theorem CallAgree.frame_g (H : CallAgree V P' lv lv' i i' renumbering fn) {g : Nat} {a : List Flat.Operand}
    {d : Nat} (h : Instr.call g a d ∈ fn.code) : Sel.calleeFrame P' (renumbering g) = Sel.calleeFrame V g := by
  have := congrArg (fun o => (o.map Prod.fst).getD 0) (H.callee g a d h).1
  simpa [Sel.calleeFrame, Option.map_map, Function.comp_def] using this

theorem CallAgree.ret_g (H : CallAgree V P' lv lv' i i' renumbering fn) {g : Nat} {a : List Flat.Operand}
    {d : Nat} (h : Instr.call g a d ∈ fn.code) : RegAlloc.retLen P' (renumbering g) = RegAlloc.retLen V g := by
  have := congrArg (fun o => (o.map Prod.snd).getD 0) (H.callee g a d h).1
  simpa [RegAlloc.retLen, Option.map_map, Function.comp_def] using this

theorem CallAgree.liveIn (H : CallAgree V P' lv lv' i i' renumbering fn) (pc : Nat) :
    RegAlloc.Live.liveIn (some lv') i' pc = RegAlloc.Live.liveIn (some lv) i pc := by
  funext x; simp [RegAlloc.Live.liveIn, H.row]

theorem CallAgree.liveIn_g (H : CallAgree V P' lv lv' i i' renumbering fn) {g : Nat} {a : List Flat.Operand}
    {d : Nat} (h : Instr.call g a d ∈ fn.code) :
    RegAlloc.Live.liveIn (some lv') (renumbering g) 0 = RegAlloc.Live.liveIn (some lv) g 0 := by
  funext x; simp [RegAlloc.Live.liveIn, (H.callee g a d h).2]

theorem CallAgree.keep (H : CallAgree V P' lv lv' i i' renumbering fn) {g : Nat} {a : List Flat.Operand}
    {d : Nat} (h : Instr.call g a d ∈ fn.code) (pc : Nat) :
    RegAlloc.Live.callKeep (some lv') P' i' pc (renumbering g) d a =
      RegAlloc.Live.keepCall (some lv) i pc (Lin.natAt V.frames i) d (Lin.natAt V.retLens g) a := by
  have hf : Lin.natAt V.frames i = fn.frame := by
    rw [Sel.natAt_frames_eq]; simp [Sel.calleeFrame, H.self]
  rw [RegAlloc.Live.callKeep, H.frame, H.ret_g h, hf, RegAlloc.natAt_retLens_eq]
  funext x; simp [RegAlloc.Live.keepCall, H.liveIn]

/-- Renaming the callees keeps whether a function makes a call. -/
@[simp] theorem hasCall_renN (renumbering : Nat → Nat) (n : String) (fn : Lin.Fn) :
    Sel.hasCall (fn.renN renumbering n) = Sel.hasCall fn := by
  simp only [Sel.hasCall, Lin.Fn.renN, List.any_map]
  congr 1; funext x; cases x <;> rfl

@[simp] theorem leafRa_renN (pl : RegAlloc.A64Reg.Plat) (renumbering : Nat → Nat) (n : String) (fn : Lin.Fn) :
    RegAlloc.A64Reg.leafRa pl (fn.renN renumbering n) = RegAlloc.A64Reg.leafRa pl fn := by
  simp [RegAlloc.A64Reg.leafRa]

/-- Renaming keeps a function frameless or not and returning or not, because it changes only call
targets and a function with a call is never frameless. -/
theorem abiW_renN (k c : Nat) (renumbering : Nat → Nat) (n : String) (fn : Lin.Fn) :
    X64.abiW k c (fn.renN renumbering n) = X64.abiW k c fn := by
  have : X64.frameless k c (fn.renN renumbering n) = X64.frameless k c fn := by
    simp only [X64.frameless, Lin.Fn.renN, List.all_map, Function.comp_def]
    congr 2; funext ins; cases ins <;> rfl
  have h2 : X64.returns (fn.renN renumbering n) = X64.returns fn := by
    simp only [X64.returns, Lin.Fn.renN, List.contains_eq_any_beq, List.any_map, Function.comp_def]
    congr 1; funext ins; cases ins <;> rfl
  simp only [X64.abiW, this, h2]; rfl

/-- The save set of the renamed function under the standard convention is its module's,
because an instruction changes the same locations in both, a call its callee's returned words. -/
theorem CallAgree.abiSaveList_eq (H : CallAgree V P' lv lv' i i' renumbering fn) (k : Nat) (n : String) :
    Sel.abiSaveList k P' (fn.renN renumbering n) = Sel.abiSaveList k V fn := by
  have key : ∀ x, fn.code.any (fun ins => RegAlloc.Live.changes (RegAlloc.retLen P') P'
      (ins.ren renumbering) x) = fn.code.any (fun ins => RegAlloc.Live.changes (RegAlloc.retLen V) V ins x) := by
    intro x
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun ins => and_congr_right fun hins => ?_
    cases ins with
    | call g a d => simp [Lin.Instr.ren, RegAlloc.Live.changes, RegAlloc.Live.defsBy, H.ret_g hins]
    | _ => rfl
  simp only [Sel.abiSaveList, RegAlloc.Live.saves, Lin.Fn.renN, List.any_map, Function.comp_def,
    key]
  rfl

end

end Millipede.Mod

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LiveSets)

variable {V P' : Lin.Prog} {lv lv' : LiveSets} {i i' : Nat} {renumbering : Nat → Nat} {fn : Lin.Fn}

/-- On x64, the counts of a renamed instruction of a renamed function equal those its module
computes from the arrays of its view. -/
theorem x64_instrs_ren (k c : Nat) (mb : Sel.Flags) (H : CallAgree V P' lv lv' i i' renumbering fn)
    (n : String) {x : Instr} (hx : x ∈ fn.code) (pc : Nat) :
    X64.instrs k c mb (some lv') P' i' pc (fn.renN renumbering n) (x.ren renumbering) =
      X64.instrsArr k c mb (some lv) (Sel.ticksOf V) V.frames V.retLens V i pc fn x := by
  cases x with
  | call g a d =>
    have hg := (H.callee g a d hx).1
    simp only [Lin.Instr.ren, X64.instrs, X64.instrsArr, H.keep hx, H.frame_g hx, H.liveIn_g hx,
      Sel.natAt_frames_eq]
    split
    · cases hv : V.funs[g]? <;> cases hp : P'.funs[renumbering g]? <;> simp only [hv, hp] at hg ⊢ <;>
        simp at hg
      cases (X64.abiOps k c mb).argLd k c 0 (RegAlloc.Live.liveIn (some lv) g 0) (List.drop k a) <;> simp [hg.1, hg.2]
    · rfl
  | ret =>
    simp only [X64.instrs, X64.instrsArr, Sel.jumpLabel, Lin.Instr.ren, H.abiSaveList_eq, abiW_renN]
    rfl
  | jmp l => simp [X64.instrs, X64.instrsArr, Sel.jumpLabel, Sel.jumpSilentAt_eq H.self,
      Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
  | jz o l => simp [X64.instrs, X64.instrsArr, Sel.jumpLabel, Sel.jumpSilentAt_eq H.self,
      Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
  | jcmp cs l => simp [X64.instrs, X64.instrsArr, Sel.jumpLabel, Sel.jumpSilentAt_eq H.self,
      Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
  | ext s nr y a cs =>
    cases cs with
    | some _ => simp [X64.instrs, X64.instrsArr, Sel.jumpLabel, Lin.Instr.ren, X64.selInstr]
    | none =>
    simp only [X64.instrs, X64.instrsArr, Sel.jumpLabel, Lin.Instr.ren]; split <;> first | rfl | simp_all
  | _ => rfl

/-- On arm64, the counts of a renamed instruction of a renamed function equal those its module
computes from the arrays of its view, when no frame of `P'` is far. -/
theorem a64_instrs_ren (k c : Nat) (mb : Sel.Flags) (H : CallAgree V P' lv lv' i i' renumbering fn)
    (hfar : A64.farProg P' = false) (n : String) {x : Instr} (hx : x ∈ fn.code) (pc : Nat) :
    RegAlloc.A64Reg.instrs k c mb (some lv') P' i' pc (fn.renN renumbering n) (x.ren renumbering) =
      RegAlloc.A64Reg.instrsArr k c mb (some lv) false (Sel.ticksOf V) V.frames V.retLens V i pc
        fn x := by
  cases x with
  | call g a d =>
    have hg := (H.callee g a d hx).1
    simp only [Lin.Instr.ren, RegAlloc.A64Reg.instrs, RegAlloc.A64Reg.instrsArr, H.keep hx,
      H.frame_g hx, H.liveIn_g hx, Sel.natAt_frames_eq, hfar]
    split
    · cases hv : V.funs[g]? <;> cases hp : P'.funs[renumbering g]? <;> simp only [hv, hp] at hg ⊢ <;>
        simp at hg
      cases (RegAlloc.A64Reg.abiOps k c mb false).argLd k c 0 (RegAlloc.Live.liveIn (some lv) g 0)
        (List.drop k a) <;> simp [hg.1, hg.2]
    · simp [Sel.CallOps.callIs]
  | ret =>
    simp only [Lin.Instr.ren, RegAlloc.A64Reg.instrs, RegAlloc.A64Reg.instrsArr, hfar,
      RegAlloc.A64Reg.abiRet, H.abiSaveList_eq, leafRa_renN, Sel.CallOps.retBlock,
      RegAlloc.A64Reg.calls_leaf]
    rfl
  | jmp l => simp [RegAlloc.A64Reg.instrs, RegAlloc.A64Reg.instrsArr, Sel.jumpLabel,
      Sel.jumpSilentAt_eq H.self, Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
  | jz o l => simp [RegAlloc.A64Reg.instrs, RegAlloc.A64Reg.instrsArr, Sel.jumpLabel,
      Sel.jumpSilentAt_eq H.self, Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
  | jcmp cs l => simp [RegAlloc.A64Reg.instrs, RegAlloc.A64Reg.instrsArr, Sel.jumpLabel,
      Sel.jumpSilentAt_eq H.self, Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
  | ext s nr y a cs =>
    cases cs with
    | some _ => simp [RegAlloc.A64Reg.instrs, RegAlloc.A64Reg.instrsArr, Sel.jumpLabel, Lin.Instr.ren,
        RegAlloc.A64Reg.selInstr]
    | none =>
    simp only [RegAlloc.A64Reg.instrs, RegAlloc.A64Reg.instrsArr, Sel.jumpLabel, Lin.Instr.ren]
    split <;> first | rfl | simp_all
  | _ => rfl

end Millipede.Mod
