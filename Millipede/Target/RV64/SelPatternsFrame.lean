module

public import Millipede.Target.RV64.SelPatternsBody
public import Millipede.Backend.SelReturn

/-!
# RISC-V system call setup and labels on the machine

`setup_runs` of RISC-V's `Backend.SelTarget.Patterns`: the setup of a system call puts its
arguments where `ecall` reads them, by the parallel move of `argMoves_runs`, which is
`SelTarget.parallelMove_runs` with RISC-V's `moveLaws`, then `movImm` of the number into `a7`.
`syscallSetup_ok` says what the setup accepts. `bin_labels` and `pieces_noLabels` say the pieces
define no label, from the `NoLabel` lemmas of each piece.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Lin (Loc)
open Millipede.Backend (SelTarget Spot Src wordOf regMoves Move)

/-- What `syscallSetup` accepts: a constant number of the model, with as many arguments as it
takes, and moves of them that `parallelMove` makes. -/
theorem syscallSetup_ok {ctx : SelCtx} {args : List Src} {code : List Instr}
    (h : syscallSetup ctx args = .ok code) :
    ∃ number rest native argCode, args = .imm number :: rest ∧
      Backend.genericNumber number = some native ∧ linuxSyscallArity number = some rest.length ∧
      moves.parallelMove scratch0 (regMoves syscallArgRegs rest) = .ok argCode ∧
      code = argCode ++ movImm .a7 native := by
  rcases args with _ | ⟨(s | number), rest⟩
  all_goals simp [syscallSetup, Backend.SelCtx.refuse, bind, Except.bind] at h
  split at h <;> try (cases h; done)
  rename_i native arity hn ha
  split at h <;> try (cases h; done)
  rename_i same
  cases hm : moves.parallelMove scratch0 (regMoves syscallArgRegs rest) <;>
    simp [hm, pure, Except.pure] at h
  exact ⟨number, rest, native, _, rfl, hn, same ▸ ha, hm, h.symm⟩

/-- The model's number of a system call names it back, and the number is below `2^64`. -/
theorem genericNumber_canonical {number native : Nat} (h : Backend.genericNumber number = some native) :
    Backend.genericCanonical native = some number ∧ number < 2 ^ 64 := by
  unfold Backend.genericNumber at h; split at h <;> cases h <;> decide

/-- What a `mapM` that succeeds gives: a value for each element. -/
theorem mapM_getElem {α β : Type} {f : α → Option β} : ∀ {l : List α} {vs : List β},
    l.mapM f = some vs → vs.length = l.length ∧
      ∀ i (h : i < l.length) (h' : i < vs.length), f l[i] = some vs[i]
  | [], vs, h => by simp at h; subst h; simp
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨len, each⟩ := mapM_getElem hbs
    refine ⟨by simp [len], fun i h h' => ?_⟩
    cases i with
    | zero => exact hb
    | succ i => exact each i (by simpa using h) (by simpa using h')

/-- A `mapM` of a nonempty list that succeeds gives the first value and the rest. -/
theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {vs : List β}
    (h : (a :: l).mapM f = some vs) : ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ vs = b :: bs := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨b, hb, bs, hbs, rfl⟩ := h
  exact ⟨b, bs, hb, hbs, rfl⟩

/-- RISC-V's moves run, as the parallel move needs. -/
theorem moveLaws : target.MoveLaws :=
  ⟨moveTo_runs, show Reg.t5 ∈ [Reg.t5, .t6, .t4] by decide,
    show Reg.t6 ∈ [Reg.t5, .t6, .t4] by decide, show Reg.t5 ≠ .t6 by decide⟩

/-- A source that holds a word evaluates to it in the store of the state's words. -/
theorem eval_store {state : MachState} {src : Src} {value : BitVec 64}
    (h : target.srcValue state src = some value) :
    src.eval (fun s => (target.spotValue state s).getD 0) = value := by
  rcases src with s | v
  · exact congrArg (·.getD 0) h
  · exact Option.some.inj h

/-- **The moves of a system call's arguments run**: they leave each argument word in its
register, writing only those and scratch registers. It is the parallel move of
`SelTarget.parallelMove_runs` between the argument registers and the operands' spots. -/
theorem argMoves_runs {ctx : SelCtx} {base : BitVec 64} {state : MachState}
    {rest : List (Lin.Operand (Loc Reg))} {restVals : List (BitVec 64)} {argCode : List Instr}
    (body : target.InBody base ctx.frame.stackBytes state)
    (argsOk : ∀ arg ∈ rest, target.OperandOk ctx.frame arg)
    (hvals : (rest.map ctx.src).mapM (target.srcValue state) = some restVals)
    (hmove : moves.parallelMove scratch0 (regMoves syscallArgRegs (rest.map ctx.src)) = .ok argCode) :
    ∃ moved, target.Straight argCode state moved ∧
      (∀ i (h : i < restVals.length) (h' : i < syscallArgRegs.length),
        moved.get syscallArgRegs[i] = some restVals[i]) ∧
      ∃ regs, target.Writes regs [] state moved ∧ ∀ r ∈ regs, r ∈ syscallArgRegs ∨ r ∈ [.t4, .t5, .t6] := by
  obtain ⟨lengths, each⟩ := mapM_getElem hvals
  replace lengths : restVals.length = rest.length := lengths.trans (List.length_map ..)
  have each : ∀ i (h : i < rest.length) (h' : i < restVals.length),
      target.srcValue state (ctx.src rest[i]) = some restVals[i] := fun i h h' => by
    exact (congrArg (target.srcValue state) (List.getElem_map ..)).symm.trans
      (each i ((List.length_map ..).symm ▸ h) h')
  let srcs := rest.map ctx.src
  let moves := regMoves syscallArgRegs srcs
  let known : List Spot := rest.flatMap fun | .loc l => [ctx.spot l] | .imm _ => []
  let place : target.MoveSpots :=
    { base, size := ctx.frame.stackBytes,
      spots := .reg .t5 :: (syscallArgRegs.map .reg ++ known), known := known }
  let store : Spot → BitVec 64 := fun s => (target.spotValue state s).getD 0
  have knownLoc : ∀ s ∈ known, ∃ l, Lin.Operand.loc l ∈ rest ∧ s = ctx.spot l := fun s hs => by
    obtain ⟨arg, harg, hs⟩ := List.mem_flatMap.mp hs
    rcases arg with l | _ <;> simp at hs
    exact ⟨l, harg, hs⟩
  have moveOf : ∀ m ∈ moves, ∃ i, ∃ (h : i < rest.length) (h' : i < syscallArgRegs.length),
      m = { dst := .reg syscallArgRegs[i], src := ctx.src rest[i] } := by
    intro m hm
    obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip, Prod.mk.injEq] at e
    simp only [List.length_zip, Nat.lt_min] at hi
    exact ⟨i, by simpa [srcs] using hi.2, hi.1, by rw [← e.1, ← e.2]; simp [srcs]⟩
  have argReg : ∀ r ∈ syscallArgRegs, r ∈ regConv.allocatable ∧ r ∉ regConv.scratch := by decide
  have allocOk : ∀ r ∈ regConv.allocatable, r ∉ regConv.scratch := by decide
  obtain ⟨moved, run, done⟩ := SelTarget.parallelMove_runs moveLaws place moves
    { tempIn := List.mem_cons_self ..
      distinct := by
        have : moves.map (·.dst) = ((syscallArgRegs.zip srcs).map Prod.fst).map Spot.reg := by
          simp [moves, regMoves]
        have nodup : (moves.map (·.dst)).Nodup := by
          rw [this]
          exact List.Pairwise.map Spot.reg (fun _ _ h e => h (Spot.reg.inj e))
            (SelTarget.nodup_zip_fst (by decide) srcs)
        exact nodup
      noTemp := fun m hm e => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact (argReg _ (List.getElem_mem h')).2
          (by rw [Spot.reg.inj e]; exact show Reg.t5 ∈ [Reg.t5, .t6, .t4] by decide)
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        cases hv : rest[i] with
        | loc l =>
          simp only [hv, Backend.SelCtx.src] at hs; cases hs
          exact List.mem_flatMap.mpr ⟨_, hv ▸ List.getElem_mem h, List.mem_singleton_self _⟩
        | imm _ => simp [hv, Backend.SelCtx.src] at hs }
    (store := store)
    { apart :=
        { regs := fun r hr => by
            rcases List.mem_cons.mp hr with e | hr
            · cases e; exact .inr rfl
            rcases List.mem_append.mp hr with hr | hr
            · obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e; exact .inl (argReg r hr').2
            · obtain ⟨l, hl, e⟩ := knownLoc _ hr
              exact .inl (allocOk r (operandOk_reg (argsOk _ hl) r
                (congrArg Lin.Operand.loc e.symm)))
          apart := fun o o' ho ho' ne _ => by
            have spill : ∀ o, Spot.slot o ∈ place.spots → ∃ n, n < ctx.frame.spillSlots ∧
                o = ctx.frame.spillOffset n := fun o h => by
              rcases List.mem_cons.mp h with e | h
              · cases e
              rcases List.mem_append.mp h with h | h
              · obtain ⟨_, -, e⟩ := List.mem_map.mp h; cases e
              · obtain ⟨l, hl, e⟩ := knownLoc _ h
                cases l with
                | reg _ => cases e
                | stack n => cases e; exact ⟨n, argsOk _ hl, rfl⟩
            obtain ⟨n, hn, rfl⟩ := spill o ho
            obtain ⟨n', hn', rfl⟩ := spill o' ho'
            have := spill_fits ctx.frame hn
            have noWrap := body.noWrap
            show (base + _).toNat + 8 ≤ base.toNat + _ ∨ base.toNat + _ + 8 ≤ (base + _).toNat
            rw [SelTarget.wordAt_addr _ (by omega)]
            have := (Backend.SelTarget.frame_words ctx.frame).2.1 n n' (fun e => ne (by rw [e]))
            omega }
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (List.getElem_mem h')))
      dstOk := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact .inl (argReg _ (List.getElem_mem h')).1
      holds := fun s hs => by
        obtain ⟨l, hl, rfl⟩ := knownLoc s hs
        obtain ⟨i, h, e⟩ := List.getElem_of_mem hl
        have value := each i h (by omega)
        rw [e] at value
        exact value.trans (congrArg some (eval_store (src := .loc (ctx.spot l)) value).symm)
      body }
    hmove
  obtain ⟨regs, writes, which⟩ := done.writes
  -- every destination is an argument register
  have dstOf : ∀ d ∈ moves.map (·.dst), ∃ i, ∃ (h' : i < syscallArgRegs.length),
      d = .reg syscallArgRegs[i] := fun d hd => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, -, h', rfl⟩ := moveOf m hm
    exact ⟨i, h', rfl⟩
  refine ⟨moved, run, fun i h h' => ?_, regs, writes.mono (fun r h => h) (fun w hw => ?_),
    fun (r : Reg) hr => ?_⟩
  · have mem : ({ dst := .reg syscallArgRegs[i], src := ctx.src (rest[i]'(by omega)) } : Move Spot)
        ∈ moves := List.mem_map.mpr ⟨(syscallArgRegs[i], srcs[i]'(by simp [srcs]; omega)),
          List.mem_iff_getElem.mpr ⟨i, by simp [srcs]; omega, by simp⟩, by simp [srcs]⟩
    have value := each i (by omega) h
    exact (done.dsts _ mem).trans (congrArg some (eval_store value))
  · obtain ⟨d, hd, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨i, h', rfl⟩ := dstOf d hd
    cases hw
  · rcases which r hr with h | h
    · obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
      obtain ⟨i, h', rfl⟩ := dstOf d hd
      have h : r ∈ [syscallArgRegs[i]] := h
      exact .inl (List.mem_singleton.mp h ▸ List.getElem_mem h')
    · have h : r ∈ [Reg.t5, .t6, .t4] := h
      simp at h
      exact .inr (by show r ∈ [Reg.t4, Reg.t5, Reg.t6]; rcases h with rfl | rfl | rfl <;> decide)

/-- **The setup of a system call** puts its arguments in `a0` to `a5` and the model's number in
`a7`, where `ecall` reads them, writing only those, which are in the save order, and scratch
registers: the parallel move of `argMoves_runs`, then `movImm` of the number. -/
theorem setup_runs : ∀ (ctx : SelCtx) base state (args : List (Lin.Operand (Loc Reg))) code vals,
    target.kit.syscallSetup ctx (args.map ctx.src) = .ok code →
    target.InBody base ctx.frame.stackBytes state → (∀ arg ∈ args, target.OperandOk ctx.frame arg) →
    (args.map ctx.src).mapM (target.srcValue state) = some vals →
    ∃ next, target.Straight code state next ∧ target.trapReady next vals ∧
      ∃ regs, target.Writes regs [] state next ∧
        ∀ r ∈ regs, r ∈ target.kit.saveOrder ∨ r ∈ target.kit.conv.scratch := by
  intro ctx base (state : MachState) args code vals hcode body argsOk hvals
  obtain ⟨number, srcs, native, argCode, hargs, hn, harity, hmove, rfl⟩ := syscallSetup_ok hcode
  obtain ⟨canonical, small⟩ := genericNumber_canonical hn
  cases args with
  | nil => cases hargs
  | cons first rest =>
  obtain ⟨hfirst, rfl⟩ := List.cons.inj hargs
  -- the number's word, then the argument words
  rw [List.map_cons] at hvals
  obtain ⟨numberWord, restVals, hnumber, hrest, rfl⟩ := mapM_cons_some hvals
  rw [hfirst] at hnumber; cases hnumber
  have lengths : restVals.length = rest.length := (mapM_getElem hrest).1.trans (List.length_map ..)
  have harity : linuxSyscallArity number = some rest.length :=
    harity.trans (congrArg some (List.length_map ..))
  obtain ⟨moved, run, args, regs, writes, which⟩ := argMoves_runs body
    (fun arg h => argsOk arg (List.mem_cons_of_mem _ h)) hrest hmove
  obtain ⟨next, runNumber, numberHolds⟩ := movImm_runs (dst := .a7) (by decide) (by decide) native
    moved
  refine ⟨next, run.append runNumber.straight, ⟨_, restVals, native, rfl, ?_, numberHolds, ?_,
    fun i h h' => ?_⟩, regs ++ [.a7], writes.trans runNumber.writes, fun (r : Reg) hr => ?_⟩
  · simpa [Nat.mod_eq_of_lt small] using canonical
  · simpa [Nat.mod_eq_of_lt small, lengths] using harity
  · rw [runNumber.get ((show ∀ r ∈ syscallArgRegs, r ∉ [Reg.a7] by decide) _ (List.getElem_mem h'))]
    exact args i h h'
  · rcases List.mem_append.mp hr with hr | hr
    · rcases which r hr with h | h
      · exact .inl ((show ∀ r ∈ syscallArgRegs, r ∈ saveOrder by decide) r h)
      · exact .inr ((show ∀ r ∈ [Reg.t4, .t5, .t6], r ∈ [Reg.t5, .t6, .t4] by decide) r h)
    · exact .inl ((show ∀ r ∈ [Reg.a7], r ∈ saveOrder by decide) r hr)


/-! ## Labels -/

@[simp] theorem toReg_noLabel (scratch : Reg) (src : Src) : NoLabel (toReg scratch src).code := by
  unfold toReg; split <;> (try split) <;> simp

@[simp] theorem moveSp_noLabel (down : Bool) (bytes : Nat) : NoLabel (moveSp down bytes) := by
  unfold moveSp; split <;> (try split) <;> simp

/-- **A binary operation defines no label of its own**, as RISC-V's patterns define none. -/
theorem bin_labels : ∀ (ctx : SelCtx) pc dst op lhs rhs,
    ∀ instr ∈ target.kit.bin ctx pc dst op lhs rhs, ∀ l, target.ctl instr = .label l →
      l = ctx.freshBase + pc := by
  intro ctx pc (dst : Spot) op (lhs : Src) (rhs : Src) instr mem l hctl
  have none : NoLabel (selectBin dst op lhs rhs) := by
    unfold selectBin binOpCode finish
    split <;> simp <;> (try split) <;> (try simp) <;> (try split) <;> (try simp)
  exact absurd hctl (none.noLabels instr mem l)

/-- **The pieces other than binary operations define no label.** -/
theorem pieces_noLabels : ∀ (ctx : SelCtx), (∀ dst total code,
      target.kit.frameAddr ctx dst total = .ok code → target.NoLabels code) ∧
    (∀ dst width addr offset code, target.kit.load ctx dst width addr offset = .ok code →
      target.NoLabels code) ∧
    (∀ width addr offset src code, target.kit.store ctx width addr offset src = .ok code →
      target.NoLabels code) ∧
    (∀ src l, target.NoLabels (target.kit.jnz src l)) ∧
    (∀ cmp lhs rhs l, target.NoLabels (target.kit.jcmp cmp lhs rhs l)) ∧
    (∀ args code, target.kit.syscallSetup ctx args = .ok code → target.NoLabels code) ∧
    target.NoLabels target.kit.trapPost ∧ (∀ frame, target.NoLabels (target.kit.enter frame)) ∧
    (∀ frame, target.NoLabels (target.kit.leave frame)) := by
  intro ctx
  refine ⟨fun (dst : Spot) total code h => ?_, fun (dst : Spot) width (addr : Src) offset code h => ?_,
    fun width (addr : Src) offset (src : Src) code h => ?_, fun (src : Src) l => ?_,
    fun cmp (lhs : Src) (rhs : Src) l => ?_,
    fun (args : List Src) code h => ?_, ?_, fun (frame : Frame) => ?_, fun (frame : Frame) => ?_⟩
  all_goals try (cases h)
  all_goals apply NoLabel.noLabels
  · simp [selectFrameAddr, finish]
  · simp [selectLoad, finish]
  · simp [selectStore]
  · simp [kit]
  · simp only [target_kit, kit, noLabel_append, toReg_noLabel, true_and]
    cases cmp <;> simp [branchOf]
  · obtain ⟨_, _, _, _, -, -, -, hmove, rfl⟩ := syscallSetup_ok h
    obtain ⟨seq, -, rfl⟩ := SelTarget.parallelMove_seq (t := target) hmove
    exact (noLabel_append _ _).mpr ⟨(noLabel_flatMap _ _).mpr fun _ _ => moveTo_noLabel _ _,
      movImm_noLabel _ _⟩
  · simp [kit]
  · simp [kit, enter, pushRecord, storeSlot]
  · simp [kit, leave, loadSlot]

end Millipede.RV64
