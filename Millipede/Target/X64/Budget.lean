module

public import Millipede.Target.X64.Select
public import Millipede.Target.Budget

@[expose] public section

/-!
# The instruction budget of x64 selected code

The check of a potential certificate is shared by both ISAs, and x64 supplies its instruction
counts with `k` preserved and `c` caller-saved register locations. `instrs k c P fn ins` is the number of machine instructions one
Lin step executes, and `main`'s entry is `sub rsp`, followed by `lea r15` with the option `mb`.
`budgetOk` is the shared
check at these counts and their potential, and it is the check `compile` runs.
-/

namespace Millipede.X64

open Sel (calleeFrame)

/-- The machine instructions executed for Lin instruction `ins` of the running function `fn`
with `k` register locations. It is the length of the selected block, except that a `call` also
runs the callee's entry but not the result moves of its block, a `ret` runs those
moves after its own block, counted as at most `resFuel` of them, and `exit` does not run the store after its
`syscall`. -/
def instrs (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn)
    (ins : Lin.Instr) : Nat :=
  match ins with
  | .call g args d =>
    ((calls k c mb).callOps k c (calleeFrame P g) args (RegAlloc.Live.callKeep lvo P i pc g d args)
      (RegAlloc.Live.liveIn lvo g 0)).length + 2 + (entryBase mb).length
  | .ret => (((calls k c mb).retLd k c fn.ret).getD [] ++ (calls k c mb).restores 0 (min k fn.frame) ++
      (calls k c mb).tail (Sel.frameW k c fn.frame)).length +
      Sel.CallOps.resFuel fn.ret.length
  | .ext "exit" true _ [.word a] => (ldTo k c .rdi a).length + 2
  | .ext "write" false x [.word a, .bytes _] =>
    (ldTo k c .rdi a).length + 1 + ([Instr.movRI .rdx 0, .movRI .rax 1, .syscall] ++ stTo k c x .rax).length
  | .ext "read" false x [.word a, .out 1] =>
    (ldTo k c .rdi a ++ rdPre (x - c) ++ [Instr.syscall] ++ rdFix (x - c) ++ stTo k c x .rcx).length
  | .jmp l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0 else 1
  | .jz o l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0
    else (((brOps k c).jcmpIs l [⟨.ne, o, .imm 0⟩]).getD []).length
  | .jcmp cs l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0
    else (((brOps k c).jcmpIs l cs).getD []).length
  | ins => match selInstr k c mb none P 0 0 fn ins with
    | .ok (b, _) => b.length
    | .error _ => 0

/-- x64's instruction counts with `k` preserved and `c` caller-saved register locations, which are `instrs k c` and one for
`main`'s entry `sub rsp, 8F` and, with the option `mb`, `lea r15, [rip + mp_mem]`. -/
def counts (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) : Sel.Counts :=
  ⟨fun P => instrs k c mb lvo P, fun _ => 1 + (entryBase mb).length⟩

/-- A potential certificate. -/
abbrev Cert := Sel.Cert

/-- The budget check at x64's counts, with the register locations actually used and the cost
model `κ`. -/
def budgetOk (k c : Nat) (κ : CostModel) (P : Lin.Prog) (mb : Sel.Flags := {}) : Bool :=
  let C := counts (kcUsed k c P mb).1 (kcUsed k c P mb).2 mb (RegAlloc.Live.of P)
  Sel.budgetOk C κ P (Sel.potential C κ P).get

/-- `instrs` with the frames and returned words of a call's callee and caller taken from the
arrays `frs` and `rls`, and whether a jump is silent from the tick prefixes `T`. -/
def instrsArr (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (T : Array (Array Nat))
    (frs rls : Array Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) : Lin.Instr → Nat
  | .call g args d =>
    ((calls k c mb).callOps k c (Lin.natAt frs g) args
      (RegAlloc.Live.keepCall lvo i pc (Lin.natAt frs i) d (Lin.natAt rls g) args)
      (RegAlloc.Live.liveIn lvo g 0)).length + 2 + (entryBase mb).length
  | ins => match Sel.jumpLabel ins with
    | some l =>
      if mb.jumps && Sel.jumpSilentAt T i pc l then 0 else instrs k c { mb with jumps := false } lvo P i pc fn ins
    | none => instrs k c mb lvo P i pc fn ins

theorem instrsArr_agree (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog) :
    Sel.InsAgree (instrsArr k c mb lvo (Sel.ticksOf P) P.frames P.retLens P) (instrs k c mb lvo P) 0
      P.funs := by
  intro i fn hfn pc ins
  rw [Nat.zero_add]
  cases ins <;> simp [instrsArr, instrs, Sel.jumpLabel, Sel.jumpSilentAt_eq hfn,
    RegAlloc.Live.callKeep, Sel.calleeFrame, RegAlloc.retLen]

/-- The budget check at the register locations `kc`, with the counts of `instrsArr` on arrays built
once. -/
def budgetAt (kc : Nat × Nat) (κ : CostModel) (P : Lin.Prog) (mb : Sel.Flags := {}) : Bool :=
  let ins := instrsArr kc.1 kc.2 mb (RegAlloc.Live.of P) (Sel.ticksOf P) P.frames P.retLens P
  let rl := Lin.natAt P.retLens
  let N := (Sel.potentialOf ins rl κ P.funs).get
  (match N P.main 0 with
   | some v => decide (((1 + (entryBase mb).length : Nat) : Int) + v ≤ 0)
   | none => false) && Sel.funsOk ins rl κ N 0 P.funs

/-- `budgetOk` through `budgetAt`, which is what the compiled code runs. -/
def budgetOkFast (k c : Nat) (κ : CostModel) (P : Lin.Prog) (mb : Sel.Flags := {}) : Bool :=
  budgetAt (kcUsed k c P mb) κ P mb

@[csimp] theorem budgetOk_eq_fast : @budgetOk = @budgetOkFast := by
  funext k c κ P mb
  have h := instrsArr_agree (kcUsed k c P mb).1 (kcUsed k c P mb).2 mb (RegAlloc.Live.of P) P
  simp only [budgetOk, budgetOkFast, budgetAt, Sel.budgetOk, Sel.potential, counts,
    RegAlloc.natAt_retLens_eq, Sel.potentialOf_congr h, Sel.funsOk_congr h]
  rfl

end Millipede.X64
