module

public import Millipede.Link.OpenLin
public import Millipede.Target.X64.ExtEntry
public import Millipede.Target.SelCases
public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# The open Flat semantics of a module

A module's Flat code calls an imported function by a call statement that names it. The open Flat
semantics runs such a call in one step by the import's meaning, as the open Lin semantics `osem`
does: the step writes the meaning's result words to the caller's destination slots, takes the
memory and the world from the meaning's outcome, and advances the clock by the import's cost. The
import map is keyed by the callee (`Flat.Callee`: name, frame size, memory need, lowered body and
return operands), because a Flat call carries its callee but not the number of the Lin function it
becomes, and hoisting gives one name several functions `f#h`. Every other state steps by Flat's
`exec1`, so the open step copies no rule of the closed one, and with no imports it is the closed
step. The open step is the lowering's hooked step `Flat.stepH` for the hooks that run each import by
its meaning (`Imp.hooks`), so an open run setting (`openRun`) carries the lowering's simulation
over to the open step.

Theorem map:
- `impCall_none`: with no imports, no state is at a call of an import.
- `onext_closed` and `onextN_closed`: with no imports, the open step and its iterate are Flat's
  `next` and `nextN`, from `impCall_none`.
- `onext_exec1` and `onext_imp`: a running state that is not at a call of an import steps by
  `exec1`, and one that is steps by the import's meaning (`Imp.flatExec`).
- `onext_eq_stepH` and `onextN_eq_stepHN`: the open step is the hooked step for `Imp.hooks`, since
  `Flat.hookAt` finds the hook of an import exactly where `impCall` finds the import.
- `ReachL.onextN`: a reach in the open run setting `openRun` is an open Flat run, equal to its end
  up to the clock, whose accesses lie in live blocks and whose import calls meet their
  preconditions while the blocks stay apart.
- `push_sep_of_fits`: the push of a block whose gap fits below the running block keeps nested
  blocks apart, which the lowering's guard `Flat.HookSep` asks of a hooked call.
-/

namespace Millipede.Comp.X64

open Flat (Operand Frame Heap Stmt)

/-- The import called by the statement that state `s` runs next, with the call's argument
operands and destination slot, when that statement is a call of a function that `imps` names as
an import. -/
def impCall (imps : Flat.Callee → Option Imp) (s : Flat.State) : Option (Imp × List Operand × Nat) :=
  match s.cur with
  | .call name fr body ret args d _ => (imps ⟨name, fr, body, ret⟩).map fun im => (im, args, d)
  | _ => none

/-- The call of import `im` with argument operands `args` and destination `d` from Flat state `s`,
in one step. It finishes the call statement, writes the outcome's result words from slot `d`, takes
the outcome's memory and world, adds the import's cost to the clock and counts the call as an entry
of the stack oracle, as `Imp.exec` does in Lin. -/
def Imp.flatExec (im : Imp) (oracle : Oracle) (args : List Operand) (d : Nat)
    (s : Flat.State) : Flat.State :=
  let vs := args.map (Operand.eval s.frame)
  let o := im.mean oracle vs s.mem s.world
  { s with cur := .skip, frame := s.frame.writes d o.rets, mem := o.bytes, world := o.world,
           clock := s.clock + im.cost oracle vs s.mem s.world,
           blocks := { s.blocks with calls := s.blocks.calls + 1 } }

/-- One transition of the open Flat semantics with the imports `imps` by name: a halted state
stutters, a call of an import runs its meaning, and every other state steps as in Flat. -/
def onext (costModel : CostModel) (imps : Flat.Callee → Option Imp) (oracle : Oracle)
    (s : Flat.State) : Flat.State :=
  if s.world.halted then s
  else
    match impCall imps s with
    | some (im, args, d) => im.flatExec oracle args d s
    | none => Flat.exec1 costModel oracle s

/-- `n` transitions of the open Flat semantics. -/
def onextN (costModel : CostModel) (imps : Flat.Callee → Option Imp) (oracle : Oracle) :
    Nat → Flat.State → Flat.State
  | 0, s => s
  | n + 1, s => onextN costModel imps oracle n (onext costModel imps oracle s)

/-- With no imports, no state is at a call of an import. -/
theorem impCall_none (s : Flat.State) : impCall (fun _ => none) s = none := by
  unfold impCall; split <;> rfl

/-- With no imports, the open Flat step is Flat's step. -/
theorem onext_closed (costModel : CostModel) (oracle : Oracle) (s : Flat.State) :
    onext costModel (fun _ => none) oracle s = Flat.next costModel oracle s := by
  simp only [onext, impCall_none, Flat.next]

/-- With no imports, `n` open Flat steps are `n` Flat steps. -/
theorem onextN_closed (costModel : CostModel) (oracle : Oracle) :
    ∀ (n : Nat) (s : Flat.State),
      onextN costModel (fun _ => none) oracle n s = Flat.nextN costModel oracle n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [onextN, Flat.nextN, onext_closed, onextN_closed costModel oracle n]

/-- A running state that is not at a call of an import steps as in Flat. -/
theorem onext_exec1 {costModel : CostModel} {imps : Flat.Callee → Option Imp}
    {oracle : Oracle} {s : Flat.State} (hw : s.world.halted = false) (hc : impCall imps s = none) :
    onext costModel imps oracle s = Flat.exec1 costModel oracle s := by
  simp only [onext, hw, hc, Bool.false_eq_true, ite_false]

/-- A running state at a call of import `im` steps by the import's meaning. -/
theorem onext_imp {costModel : CostModel} {imps : Flat.Callee → Option Imp}
    {oracle : Oracle} {s : Flat.State} {im : Imp} {args : List Operand} {d : Nat}
    (hw : s.world.halted = false) (hc : impCall imps s = some (im, args, d)) :
    onext costModel imps oracle s = im.flatExec oracle args d s := by
  simp only [onext, hw, hc, Bool.false_eq_true, ite_false]

/-- Import `im` as a hook of the lowering's run with the oracle `oracle`: its outcome, cost and
precondition are the import's. This is data. -/
def Imp.hook (oracle : Oracle) (im : Imp) : Flat.CallHook where
  out vs h w := let o := im.mean oracle vs h w; ⟨o.rets, o.bytes, o.world⟩
  cost := im.cost oracle
  pre := im.pre oracle

/-- The hooks that run each import of `imps` by its meaning. -/
def Imp.hooks (oracle : Oracle) (imps : Flat.Callee → Option Imp) :
    Flat.Callee → Option Flat.CallHook :=
  fun c => (imps c).map (Imp.hook oracle)

/-- The hooks find a call exactly where `impCall` finds an import, with the import's hook. -/
theorem hookAt_hooks (oracle : Oracle) (imps : Flat.Callee → Option Imp) (s : Flat.State) :
    Flat.hookAt (Imp.hooks oracle imps) s =
      (impCall imps s).map fun x => (x.1.hook oracle, x.2.1, x.2.2) := by
  unfold Flat.hookAt impCall Imp.hooks
  cases s.cur <;> first | rfl | (simp only [Option.map_map]; rfl)

/-- The open Flat step is the lowering's hooked step for the hooks of the imports: both count a call
of an import as one entry of the stack oracle. -/
theorem onext_eq_stepH (costModel : CostModel) (imps : Flat.Callee → Option Imp)
    (oracle : Oracle) (s : Flat.State) :
    onext costModel imps oracle s = Flat.stepH costModel oracle (Imp.hooks oracle imps) s := by
  unfold onext Flat.stepH
  rw [hookAt_hooks]
  cases impCall imps s with
  | none => rfl
  | some x => obtain ⟨im, args, d⟩ := x; rfl

theorem onextN_eq_stepHN (costModel : CostModel) (imps : Flat.Callee → Option Imp)
    (oracle : Oracle) : ∀ (n : Nat) (s : Flat.State),
    onextN costModel imps oracle n s = Flat.stepHN costModel oracle (Imp.hooks oracle imps) n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [onextN, Flat.stepHN, onext_eq_stepH, onextN_eq_stepHN costModel imps oracle n]

/-- The open run setting of a module with the imports `imps`: the lowering's run with each import
call run in one step by the import's meaning. This is data. -/
def openRun (costModel : CostModel) (oracle : Oracle) (imps : Flat.Callee → Option Imp) :
    Flat.RunSetting where
  costModel := costModel
  oracle := oracle
  hooks := some (Imp.hooks oracle imps)

/-- A reach in the open run setting is an open Flat run. Each of its states before the end, if the
blocks stayed apart up to it (`Flat.SepH`), accesses memory in a live block and meets the
precondition of the import it calls, and if the blocks stayed apart up to the end, the end equals
the reached state up to the clock, with a clock at most the reached state's. -/
theorem ReachL.onextN {costModel : CostModel} {oracle : Oracle}
    {imps : Flat.Callee → Option Imp} {s s' : Flat.State}
    (h : Flat.ReachL (openRun costModel oracle imps) s s') :
    ∃ n, (∀ m, m < n → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m s →
        Flat.AccIn (onextN costModel imps oracle m s) ∧
        ((onextN costModel imps oracle m s).world.halted = false →
          ∀ (im : Imp) (args : List Operand) (d : Nat),
            impCall imps (onextN costModel imps oracle m s) = some (im, args, d) →
            im.pre oracle (args.map (Operand.eval (onextN costModel imps oracle m s).frame))
              (onextN costModel imps oracle m s).mem (onextN costModel imps oracle m s).world)) ∧
      (Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n s →
        Flat.eraseClock (onextN costModel imps oracle n s) = Flat.eraseClock s' ∧
        (onextN costModel imps oracle n s).clock ≤ s'.clock) := by
  obtain ⟨n, hm, he⟩ := h
  refine ⟨n, fun m hlt hsep => ?_, fun hsep => ?_⟩
  · -- the hooked run is the open run, and a hooked call is a call of an import
    obtain ⟨hacc, hpre⟩ := hm m hlt hsep
    rw [onextN_eq_stepHN]
    refine ⟨hacc, fun hw im args d hc => ?_⟩
    have hc' := hookAt_hooks oracle imps (Flat.stepHN costModel oracle (Imp.hooks oracle imps) m s)
    rw [hc] at hc'
    exact hpre hw _ _ _ hc'
  · obtain ⟨t, e, c, rfl⟩ := he hsep
    rw [onextN_eq_stepHN]; exact ⟨e, c⟩

/-! ## The separation of an import's block at its call -/

/-- Live blocks nested in a stack below `2 ^ 64`, with none lent, stay apart after the push of a
block whose clamped gap fits below the running block's `below`: the new block ends at or below
`below`, so it is apart from every live block and does not wrap. -/
theorem push_sep_of_fits {b : Blocks} {lo hi data : Nat} (hn : b.Nested lo hi) (hhi : hi < 2 ^ 64)
    (hlent : b.lent = []) (hfit : clampGap data gapCap (b.oracle b.calls).gap ≤ b.cur.below.toNat) :
    (b.push data).Sep := by
  -- the callee base is `below - clamp` without wrapping, and its block ends at or below `below`
  have hge := clampGap_ge_own data gapCap (b.oracle b.calls).gap
  have hbase : (b.calleeBase data).toNat =
      b.cur.below.toNat - clampGap data gapCap (b.oracle b.calls).gap := by
    have := b.cur.below.toNat_lt
    simp only [Blocks.calleeBase, Fill.calleeBase]
    rw [UInt64.toNat_sub_of_le, UInt64.toNat_ofNat_of_lt']
    · first | omega | (simp only [UInt64.size]; omega) | (simp only [UInt64.size] at *; omega)
    · rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt'] <;> first | omega | (simp only [UInt64.size] at *; omega)
  have hend : (b.calleeBase data).toNat + data ≤ b.cur.below.toNat := by omega
  -- the pushed block is apart from every live block, which `NestedList.apart` gives from `[0, hi)`
  have hn0 : NestedList 0 hi b.live := by
    have mono : ∀ l : List Block, NestedList lo hi l → NestedList 0 hi l := by
      intro l; induction l with
      | nil => exact id
      | cons x t ih => cases t with
        | nil => exact fun h => ⟨h.1, Nat.zero_le _, h.2.2⟩
        | cons y r => exact fun h => ⟨h.1, Nat.zero_le _, h.2.2.1, ih h.2.2.2⟩
    exact mono _ hn
  have hap := NestedList.apart (z := ⟨b.calleeBase data, data, 0⟩) (Nat.zero_le _) hn0
    (fun x hx => by
      simp only [Blocks.live, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx; exact hend)
  have hsep := NestedList.sep hn hhi hlent
  have hreach : ∀ b' : Blocks, b'.lent = [] → b'.reach = b'.live := fun b' h => by
    simp [Blocks.reach, h]
  rw [Blocks.Sep, hreach _ hlent] at hsep
  rw [Blocks.Sep, hreach _ (by simpa [Blocks.push] using hlent)]
  refine ⟨List.Pairwise.cons (fun y hy => ?_) hsep.1, fun y hy => ?_⟩
  · have := hap y hy; simpa [Block.Apart, Blocks.push] using this
  · simp only [Blocks.live, Blocks.push, List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · have := b.cur.below.toNat_lt; simp only at *; omega
    · exact hsep.2 _ List.mem_cons_self
    · exact hsep.2 _ (List.mem_cons_of_mem _ hy)

end Millipede.Comp.X64
