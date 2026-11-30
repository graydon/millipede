module

public import Millipede.Target.X64.Select
public import Millipede.Target.Budget

@[expose] public section

/-!
# The instruction budget of x64 selected code

The check of a potential certificate is shared by both ISAs, and x64 supplies its instruction counts
with `k` preserved and `c` caller-saved register locations. `instrs k c P fn ins` is the number of
machine instructions one Lin step executes, and `main`'s entry is `sub rsp`, followed by `lea r15`
with the option `mb`. `budgetOk` is the shared check at these counts and their potential, and it is
the check `compile` runs.
-/

namespace Millipede.X64

open Sel (calleeFrame)

/-- The machine instructions executed for Lin instruction `ins` of the running function `fn`
with `k` register locations. It is the length of the selected block, except that a `call` also
runs the callee's entry but not the result moves of its block, a `ret` runs those
moves after its own block, counted as at most `resFuel` of them, the system-call code of the
platform `pl` runs for `pl.sysSteps` steps, and `exit` runs for `pl.exitSteps` steps and not the
store after them. Under the standard convention a call counts one store for each preserved
location of the callee's frame, which bounds the stores of the callee's entry, so a caller's
counts read of a callee only its frame and returned words. -/
def instrs (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn)
    (ins : Lin.Instr) (pl : Plat := {}) : Nat :=
  match ins with
  | .call g args d =>
    if mb.abi then
      match P.funs[g]?, (abiOps k c mb pl).argLd k c 0 (RegAlloc.Live.liveIn lvo g 0) (args.drop k) with
      | some gf, some al => ((abiOps k c mb pl).callOps c d gf.ret.length al).length + 1 +
          (1 + min k gf.frame)
      | _, _ => 0
    else ((calls k c mb pl).callOps k c (calleeFrame P g) args (RegAlloc.Live.callKeep lvo P i pc g d args)
      (RegAlloc.Live.liveIn lvo g 0)).length + 2
  | .ret =>
    if mb.abi then (List.append (((abiOps k c mb pl).retLd k c fn.ret).getD [])
      (abiTail (abiW k c fn) (Sel.abiSaveList k P fn))).length + Sel.CallOps.resFuel fn.ret.length
    else (((calls k c mb pl).retLd k c fn.ret).getD [] ++ (calls k c mb pl).restores 0 (min k fn.frame) ++
      (calls k c mb pl).tail false (Sel.frameW k c fn.frame)).length +
      Sel.CallOps.resFuel fn.ret.length
  | .ext "exit" true _ [.word a] => (ldTo k c .rdi a).length + 1 + pl.exitSteps
  | .ext "write" false x [.word a, .bytes _] =>
    (ldTo k c .rdi a).length + 1 + (2 + pl.sysSteps + (stTo k c x .rax).length)
  | .ext "read" false x [.word a, .out 1] =>
    (ldTo k c .rdi a ++ rdPre (x - c)).length + pl.sysSteps + (rdFix (x - c) ++ stTo k c x .r10).length
  | .jmp l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0 else 1
  | .jz o l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0
    else (((brOps k c).jcmpIs l [⟨.ne, o, .imm 0⟩]).getD []).length
  | .jcmp cs l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0
    else (((brOps k c).jcmpIs l cs).getD []).length
  | .ext .. => match selInstr k c mb none P 0 0 fn ins pl with
    | .ok (b, _) => b.length + (pl.sysSteps - 1)
    | .error _ => 0
  | ins => match selInstr k c mb none P 0 0 fn ins pl with
    | .ok (b, _) => b.length
    | .error _ => 0

/-- x64's instruction counts with `k` preserved and `c` caller-saved register locations, which are
`instrs k c` and one for `main`'s entry `sub rsp, 8F` (with its saves under the standard
convention). -/
def counts (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (pl : Plat := {}) : Sel.Counts :=
  ⟨fun P i pc fn ins => instrs k c mb lvo P i pc fn ins pl,
    fun P => if mb.abi then
      ((P.funs[P.main]?).map fun fn => (abiEntry (abiW k c fn) (Sel.abiSaveList k P fn)).length).getD 1
    else 1⟩

/-- A potential certificate. -/
abbrev Cert := Sel.Cert

/-- The budget check at x64's counts, with the register locations actually used and the cost
model `costModel`. -/
def budgetOk (k c : Nat) (costModel : CostModel) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) : Bool :=
  let C := counts (kcUsed k c P mb pl).1 (kcUsed k c P mb pl).2 mb (RegAlloc.Live.of P) pl
  Sel.budgetOk C costModel P (Sel.potential C costModel P).get

/-- `instrs` with the frames and returned words of a call's callee and caller taken from the
arrays `frs` and `rls`, and whether a jump is silent from the tick prefixes `T`. -/
def instrsArr (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (T : Array (Array Nat))
    (frs rls : Array Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (ins : Lin.Instr) (pl : Plat := {}) :
    Nat :=
  match ins with
  | .call g args d =>
    if mb.abi then instrs k c mb lvo P i pc fn (.call g args d) pl
    else ((calls k c mb pl).callOps k c (Lin.natAt frs g) args
      (RegAlloc.Live.keepCall lvo i pc (Lin.natAt frs i) d (Lin.natAt rls g) args)
      (RegAlloc.Live.liveIn lvo g 0)).length + 2
  | ins => match Sel.jumpLabel ins with
    | some l =>
      if mb.jumps && Sel.jumpSilentAt T i pc l then 0
      else instrs k c { mb with jumps := false } lvo P i pc fn ins pl
    | none => instrs k c mb lvo P i pc fn ins pl

theorem instrsArr_agreeP (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog)
    (pl : Plat) :
    Sel.InsAgree (fun i pc fn ins => instrsArr k c mb lvo (Sel.ticksOf P) P.frames P.retLens P i pc fn ins pl)
      (fun i pc fn ins => instrs k c mb lvo P i pc fn ins pl) 0 P.funs := by
  intro i fn hfn pc ins
  rw [Nat.zero_add]
  cases ins <;> simp [instrsArr, instrs, Sel.jumpLabel, Sel.jumpSilentAt_eq hfn,
    RegAlloc.Live.callKeep, Sel.calleeFrame, RegAlloc.retLen] <;> intro h1 h2 <;> simp [h1] at h2

theorem instrsArr_agree (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog) :
    Sel.InsAgree (instrsArr k c mb lvo (Sel.ticksOf P) P.frames P.retLens P) (instrs k c mb lvo P) 0
      P.funs :=
  instrsArr_agreeP k c mb lvo P {}

/-- The budget check at the register locations `kc`, with the counts of `instrsArr` on arrays built
once. -/
def budgetAt (kc : Nat × Nat) (costModel : CostModel) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) : Bool :=
  let lvo := RegAlloc.Live.of P
  let T := Sel.ticksOf P
  let frs := P.frames
  let rls := P.retLens
  let ins := fun i pc fn x => instrsArr kc.1 kc.2 mb lvo T frs rls P i pc fn x pl
  let rl := Lin.natAt P.retLens
  let N := (Sel.potentialOf ins rl costModel P.funs).get
  (match N P.main 0 with
   | some v => decide ((((counts kc.1 kc.2 mb lvo pl).entry P : Nat) : Int) + v ≤ 0)
   | none => false) && Sel.funsOk ins rl costModel N 0 P.funs

/-- `budgetOk` through `budgetAt`, which is what the compiled code runs. -/
def budgetOkFast (k c : Nat) (costModel : CostModel) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) : Bool :=
  budgetAt (kcUsed k c P mb pl) costModel P mb pl

@[csimp] theorem budgetOk_eq_fast : @budgetOk = @budgetOkFast := by
  funext k c costModel P mb pl
  have h := instrsArr_agreeP (kcUsed k c P mb pl).1 (kcUsed k c P mb pl).2 mb (RegAlloc.Live.of P) P pl

  simp only [budgetOk, budgetOkFast, budgetAt, Sel.budgetOk, Sel.potential, counts,
    RegAlloc.natAt_retLens_eq, Sel.potentialOf_congr h, Sel.funsOk_congr h]
  rfl

end Millipede.X64
