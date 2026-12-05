module

public import Millipede.Compile.LowerSig
public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The simulation of a call by signature

A call by signature (`callSigCode`) names a callee that an open run hooks, so the call runs in one
step as the hook (`MSimAt.hook_step`). This module states what the hook must do for the call to
simulate the Core call `.call m args`, whose meaning is the callee environment's
`calleeSems.get m` and whose cost is the call's own charge plus `calleeCosts.get m`.

The hook receives the call's argument words. Its contract (`SigHookSound`) speaks of every entry
whose argument words and memory hold a well-formed environment of the callee's parameters
(`ArgsHold`) that meets the callee's precondition, and whose writable lent ranges (`sigLent`) are apart and do not
wrap. A word parameter's word holds its value, and any other parameter's word is the address of
bytes that represent it. From such an entry the hook meets its own precondition, leaves the world
of the callee's meaning, costs at most the callee's bound, keeps every byte outside the lent
ranges, and leaves the meaning's result in its returned words or at the result address
(`SigRetAt`).

`LowerCallSig.Statement` says that under that contract the lowered call simulates the Core call,
from every call site that meets `CallSiteHyp`, the part of the lowering's hypotheses `MHyp` that a
call reads. The arguments' well-formedness comes from the term's obligations in `MHyp`, which are
those of `Exp.safeArgs`. `lowerCallSig_sound` proves it. The argument passing runs as a plain call's does
(`sigArgs_runs`), which leaves the parameters in the argument words (`argsHold_of_words`) and its
copies apart above the watermark (`copyRanges_temps`, `rangesApart_sigLent`). The call then runs
in one step as its hook (`sigHook_step`), and the result is stored from the returned words or loaded
from its temporary as the tail mode wants it.
-/

namespace Millipede.Flat

/-- The callee of a call of `tg` with parameters `ps` and result `r`, as an open run's hooks see
it. Its body is empty, because the open run runs the call as its hook. -/
def importCallee (tg : CallTarget) (ps : List Ty) (r : Ty) : Callee :=
  ⟨tg.sym, sigFrame tg.conv ps r, .skip, sigRet tg.conv r⟩

/-- The argument words `ws`, parameter number `j` first, and the memory `h` hold the environment
`penv`: a word parameter's word holds its value, and any other parameter's word is the address of
bytes that represent it. Parameter `i` of the list is parameter `j + i` of the callee, and `wp`
says which parameters are words. -/
def ArgsHold (wp : Nat → Bool) (h : Heap) : {ps : List Ty} → Env ps → List UInt64 → Nat → Prop
  | _, .nil, [], _ => True
  | _, .cons (t := t) v env, w :: ws, j =>
    (if wp j then WordRel t v w else Data.reprBytes v (rd h w.toNat t.size)) ∧
      ArgsHold wp h env ws (j + 1)
  | _, _, _, _ => False

/-- The argument words of a call by signature of convention `c`, from the parameters' words `ws`,
parameter 0 first, and the result address `rp`: zero in the fixed slots, the result address when
the result comes back through memory, and the parameters' words, the last parameter's first. -/
def sigWords (c : SigConv) (ws : List UInt64) (rp : UInt64) : List UInt64 :=
  List.replicate FR 0 ++ ((if c.retPtr then [rp] else []) ++ ws.reverse)

/-- The copies that a call passes by address, each as its address and its size, for the
parameters `ps` from number `j` with words `ws`. -/
def copyRanges (wp : Nat → Bool) : List Ty → List UInt64 → Nat → List (Nat × Nat)
  | t :: ts, w :: ws, j => (if wp j then [] else [(w.toNat, t.size)]) ++ copyRanges wp ts ws (j + 1)
  | _, _, _ => []

/-- The ranges that a call by signature of convention `c` lends its callee to write: the result's
bytes at `rp` when the result comes back through memory, and the copies of the parameters passed
by address. -/
def sigLent (c : SigConv) (ps : List Ty) (r : Ty) (ws : List UInt64) (rp : UInt64) :
    List (Nat × Nat) :=
  (if c.retPtr then [(rp.toNat, r.size)] else []) ++ copyRanges c.wordParam ps ws 0

/-- The ranges are pairwise apart and none runs past the top of the address space. -/
def RangesApart (ranges : List (Nat × Nat)) : Prop :=
  ranges.Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) ∧ ∀ x ∈ ranges, x.1 + x.2 ≤ 2 ^ 64

/-- The outcome `out` of a call by signature of convention `c` holds the result `v` of type `r`: in
the bytes at the result address `rp` when the result comes back through memory, where the callee
returns the one word `rp` as C's convention asks, and otherwise in its returned words. A function
that `Mod.addFn` compiles returns `rp` from its slot `RA`, which it reloads from where its entry saved
it. -/
def SigRetAt (c : SigConv) (r : Ty) (v : r.carrier) (rp : UInt64) (out : HookOut) : Prop :=
  if c.retPtr then out.rets = [rp] ∧ Data.reprBytes v (rd out.mem rp.toNat r.size)
  else out.rets.length = r.slotN ∧ WordsRel r v (Frame.ofList out.rets) 0

/-- What the hook `hk` gives back from the argument words `vs`, memory `h` and world `w` of a call
by signature of convention `c`, when the callee's meaning gives `out` there: the hook's precondition
holds, the hook leaves the meaning's world and costs at most `bound`, and in a running world it
keeps every byte outside the lent ranges `lent` and holds the meaning's result. This is proof-only
evidence. -/
structure SigHookAnswers (c : SigConv) (r : Ty) (hk : CallHook) (out : r.carrier × World)
    (bound : Nat) (lent : List (Nat × Nat)) (rp : UInt64) (vs : List UInt64) (h : Heap) (w : World) :
    Prop where
  /-- the call meets the hook's precondition -/
  pre : hk.pre vs h w
  /-- the hook leaves the world of the callee's meaning -/
  world : (hk.out vs h w).world = out.2
  /-- the hook costs at most the callee's bound -/
  cost : hk.cost vs h w ≤ bound
  /-- in a running world the hook keeps every byte outside the lent ranges -/
  keeps : (hk.out vs h w).world.halted = false → ∀ a, a < 2 ^ 64 → (∀ x ∈ lent, ¬ InR x.1 x.2 a) →
    (hk.out vs h w).mem (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- in a running world the hook holds the meaning's result -/
  result : (hk.out vs h w).world.halted = false → SigRetAt c r out.1 rp (hk.out vs h w)

/-- The hook `hk` realizes the meaning `sem` of a function with parameters `ps`, result `r`,
precondition `req`, convention `c` and call charge `bound`. From every running entry whose parameter
words `ws` and memory hold a well-formed environment `penv` that meets `req`, and whose lent ranges
are apart,
the hook answers as the meaning does (`SigHookAnswers`) within the charge at `penv`, the smaller of
`bound.atArgs penv` and `bound.ceil`. This is proof-only evidence. -/
def SigHookSound (c : SigConv) {ps : List Ty} {r : Ty} (req : Env ps → Prop)
    (sem : Env ps → World → r.carrier × World) (bound : CallCost ps) (hk : CallHook) : Prop :=
  ∀ (penv : Env ps) (ws : List UInt64) (rp : UInt64) (h : Heap) (w : World),
    ArgsHold c.wordParam h penv ws 0 → penv.wf → req penv → w.halted = false →
    RangesApart (sigLent c ps r ws rp) →
    SigHookAnswers c r hk (sem penv w) (min (bound.atArgs penv) bound.ceil) (sigLent c ps r ws rp) rp (sigWords c ws rp) h w

/-- The facts at a call site of a call by signature with arguments `args`, result `r` and callee
precondition `req`, delivered in tail mode `tm` at destination `dest` of a frame `shape`, from the
frame `frame`, memory `heap` and world `world` in the block state `bl`. They are the facts of
`MHyp` that a call reads, with the callee's precondition in place of the term's safety. This is
proof-only evidence. -/
structure CallSiteHyp (bl : Blocks) {varTypes ps : List Ty} (r : Ty) (req : Env ps → Prop)
    (args : Args varTypes ps) (tm : Tl) (shape : FrameShape) (dest : Nat) (env : Env varTypes)
    (frame : Frame) (heap : Heap) (world : World) : Prop where
  /-- the frame lies in the running block as the layout invariant says -/
  layout : FrameLayout bl varTypes shape
  /-- the call delivers its value at the destination, or into slots when its type is
  slot-resident -/
  tail : tm = .none ∨ ∃ k, tm = .word k ∧ r.slotTy = true
  /-- a word destination is free -/
  tmOk : tm.Ok shape.writable shape.locations
  /-- the destination lies below the watermark -/
  dn : dest + tm.dsz r ≤ shape.frameBytes
  /-- the destination overlaps no variable's storage -/
  away : Away shape.frameBase dest (tm.dsz r) varTypes shape.locations shape.slotInfo
  /-- slot `BP` holds the frame base -/
  bpOk : frame BP = UInt64.ofNat shape.frameBase
  /-- memory represents the values of the variables that live in memory -/
  envRel : MEnvRel heap shape.frameBase env shape.locations shape.slotInfo
  /-- the slot-resident variables are numbered from `FR` in binding order -/
  slots : SlotsOk shape.locations
  /-- the frame slots represent the slot-resident variables -/
  frameRel : FEnvRel frame env shape.locations shape.slotInfo
  /-- no argument reads a variable with a hole -/
  noHole : args.NoHole shape.slotInfo
  /-- no argument is a slice view -/
  noExt : args.NoExt shape.slotInfo
  /-- the arguments are well formed -/
  wf : (args.denote env).wf
  /-- the arguments meet the callee's precondition -/
  req : req (args.denote env)
  /-- the program has not halted -/
  notHalted : world.halted = false
  /-- the copies of the arguments and the result fit in the running block above the watermark -/
  room : shape.frameBytes + ctxBytes ps + r.size ≤ bl.cur.size

/-- The lowered call by signature of member `m` of the callee signatures simulates the Core call
`.call m args` in every open run whose hook for the callee realizes the member's meaning
`calleeSems.get m` within its charge `calleeCosts.get m` (`SigHookSound`), when the convention fits
the member's types, from every call site that meets `CallSiteHyp`. The simulation is the one that
`MSoundAt` asks of a term. -/
def LowerCallSig.Statement : Prop :=
  ∀ (run : RunSetting) (hooks : Callee → Option CallHook), run.hooks = some hooks →
  ∀ {fnSigs : List FSig} {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (calleeSems : FEnv fnSigs) (calleeCosts : CostEnv fnSigs) (m : FMem ⟨ps, r, req⟩ fnSigs)
    (args : Args varTypes ps) (tg : CallTarget) (hk : CallHook),
    tg.conv.Fits ps r → hooks (importCallee tg ps r) = some hk →
    SigHookSound tg.conv req (calleeSems.get m) (calleeCosts.get m) hk →
    ∀ (tm : Tl) (shape : FrameShape) (d : Nat) (env : Env varTypes) (k : List Kont) (f : Frame)
      (h : Heap) (w : World) (cl : Nat) (bl : Blocks),
      CallSiteHyp bl r req args tm shape d env f h w →
      MSimAt run bl ⟨callSigCode tg r args tm (shape.code d), k, f, h, w, cl, Blocks.any⟩ k
        (TQ tm shape.frameBase d shape.locations shape.slotInfo r)
        (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz r) varTypes shape.slotInfo
          shape.writable)
        ((Exp.call m args).exec run.oracle calleeSems run.costModel calleeCosts tm.hb env w)
        (SProt shape.locations shape.writable)


section
variable {run : RunSetting} {bl : Blocks}

/-! ## The argument words -/

/-- The words in the scratch slots of the parameters `ps` from number `j`, parameter `j` first. -/
def argWords (f : Frame) : List Ty → Nat → List UInt64
  | [], _ => []
  | _ :: ts, j => f (REXT + j) :: argWords f ts (j + 1)

theorem argWords_congr {f f' : Frame} : ∀ (ps : List Ty) (j : Nat),
    (∀ j', j ≤ j' → f' (REXT + j') = f (REXT + j')) → argWords f' ps j = argWords f ps j
  | [], _, _ => rfl
  | _ :: ts, j, h => by
    simp only [argWords, h j (Nat.le_refl _), argWords_congr ts (j + 1) fun j' hj' => h j' (by omega)]

/-- The words of every parameter, last parameter first, are the argument words reversed. -/
theorem paramWords_true_eval (f : Frame) : ∀ (ps : List Ty) (j : Nat),
    (paramWords (fun _ => true) ps j).map (Operand.eval f) = (argWords f ps j).reverse
  | [], _ => rfl
  | _ :: ts, j => by simp [paramWords, argWords, paramWords_true_eval f ts (j + 1)]

/-- The operands of a call by signature evaluate to its argument words, with the result address
in slot `RRES`. -/
theorem sigOps_eval (c : SigConv) (ps : List Ty) (f : Frame) :
    (sigOps c ps).map (Operand.eval f) = sigWords c (argWords f ps 0) (f RRES) := by
  cases h : c.retPtr <;> simp [sigOps, callOpsB, sigWords, h, paramWords_true_eval]

/-- After the argument passing, the argument words and memory hold the parameters: a word
parameter's word holds its value, and any other parameter's word is the address of its copy. -/
theorem argsHold_of_words {varTypes : List Ty} {wp : Nat → Bool} {env : Env varTypes} {f : Frame}
    {h : Heap} {bp' : Nat} : ∀ {ps : List Ty} (args : Args varTypes ps) (o A j : Nat),
    args.Words wp env f A j →
    MEnvRel h bp' (args.denote env) (paramLocs wp ps o j) (paramS wp bp' ps o A j) →
    A + tempBytes wp ps j < 2 ^ 64 →
    ArgsHold wp h (args.denote env) (argWords f ps j) j
  | _, .nil, _, _, _, _, _, _ => trivial
  | _, .cons (t := t) a as, o, A, j, hw, hm, hA => by
    simp only [Args.denote, argWords, paramLocs, paramS, MEnvRel, ArgsHold, tempBytes] at hm hA ⊢
    refine ⟨?_, argsHold_of_words as _ _ _ hw.2.2 hm.2.2 (by omega)⟩
    cases hj : wp j
    · simp only [hj, Bool.false_eq_true, ite_false] at hm hA ⊢
      rw [hw.2.1 hj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact (hm.1 (Or.inl rfl)).exact rfl
    · simp only [ite_true]; exact hw.1 hj

/-- The copies that the argument passing makes are apart and lie one after another from `A`. -/
theorem copyRanges_temps {varTypes : List Ty} {wp : Nat → Bool} {env : Env varTypes} {f : Frame} :
    ∀ {ps : List Ty} (args : Args varTypes ps) (A j : Nat), args.Words wp env f A j →
    A + tempBytes wp ps j < 2 ^ 64 →
    (copyRanges wp ps (argWords f ps j) j).Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) ∧
    ∀ x ∈ copyRanges wp ps (argWords f ps j) j, A ≤ x.1 ∧ x.1 + x.2 ≤ A + tempBytes wp ps j
  | _, .nil, _, _, _, _ => by simp [copyRanges]
  | _, .cons (t := t) a as, A, j, hw, hA => by
    simp only [argWords, copyRanges, tempBytes] at hA ⊢
    obtain ⟨hp, hi⟩ := copyRanges_temps as _ (j + 1) hw.2.2 (by omega)
    cases hj : wp j
    · simp only [hj, Bool.false_eq_true, ite_false] at hA hp hi ⊢
      rw [hw.2.1 hj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      refine ⟨List.pairwise_cons.2 ⟨fun y hy => Or.inl (hi y hy).1, hp⟩, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only; omega
      · have := hi x hx; omega
    · simp only [hj, ite_true, List.nil_append, Nat.add_zero, Nat.zero_add] at hA hp hi ⊢
      exact ⟨hp, hi⟩


/-! ## The argument passing at a call site -/

/-- What the argument passing of a call by signature of convention `c` leaves, from the frame `f`
and memory `h` of a call site in `shape` to the frame `f₁` and memory `h₁`. This is proof-only
evidence. -/
structure SigArgsRan (run : RunSetting) (bl : Blocks) (c : SigConv) (shape : FrameShape)
    {varTypes ps : List Ty} (args : Args varTypes ps) (penv : Env ps) (f : Frame) (h : Heap)
    (f₁ : Frame) (h₁ : Heap) : Prop where
  /-- the argument passing runs from `f` and `h` to `f₁` and `h₁` -/
  runs : Runs run bl (argsPass c.wordParam args shape.locations shape.frameBytes 0) f h f₁ h₁
  /-- slot `BP` is kept -/
  bp : f₁ BP = f BP
  /-- memory changes only in the copies above the watermark -/
  keep : ∀ a, a < UInt64.size → ¬ (shape.frameBase + shape.frameBytes ≤ a ∧
    a < shape.frameBase + shape.frameBytes + tempBytes c.wordParam ps 0) →
    h₁ (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- the argument words and the memory hold the parameters -/
  hold : ArgsHold c.wordParam h₁ penv (argWords f₁ ps 0) 0
  /-- the copies are apart -/
  apart : (copyRanges c.wordParam ps (argWords f₁ ps 0) 0).Pairwise
    (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1)
  /-- the copies lie in the temporaries above the watermark -/
  within : ∀ x ∈ copyRanges c.wordParam ps (argWords f₁ ps 0) 0,
    shape.frameBase + shape.frameBytes ≤ x.1 ∧
      x.1 + x.2 ≤ shape.frameBase + shape.frameBytes + tempBytes c.wordParam ps 0

/-- At a call site that meets `CallSiteHyp`, the argument passing of a call by signature whose
convention fits the types runs and leaves the parameters in the argument words and memory. -/
theorem sigArgs_runs {c : SigConv} {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    {args : Args varTypes ps} {tm : Tl} {shape : FrameShape} {dest : Nat} {env : Env varTypes}
    {f : Frame} {h : Heap} {w : World} (hF : c.Fits ps r)
    (H : CallSiteHyp bl r req args tm shape dest env f h w) :
    ∃ f₁ h₁, SigArgsRan run bl c shape args (args.denote env) f h f₁ h₁ := by
  have htc := tempBytes_le_ctxBytes c.wordParam ps 0
  have hroom := H.room
  have hlt := H.layout.sep.2 bl.cur List.mem_cons_self
  have hbase := H.layout.base
  obtain ⟨f₁, h₁, hr, hb, -, hout, hrel, hws⟩ := argsPass_runs (run := run) (n := shape.frameBytes)
    (bp := shape.frameBase) (env := env) c.wordParam H.layout.lay args 0 0 f h
    (fun i hi => hF.words i (by simpa using hi)) (by simpa using hF.slots) hbase (by omega) H.bpOk
    H.envRel H.frameRel H.noHole H.noExt H.layout.live H.layout.sep
  simp only [Nat.add_zero] at hr hout hrel hws
  have hA : shape.frameBase + shape.frameBytes + tempBytes c.wordParam ps 0 < 2 ^ 64 := by omega
  obtain ⟨hp, hi⟩ := copyRanges_temps args _ 0 hws hA
  exact ⟨f₁, h₁, hr, hb, hout, argsHold_of_words args 0 _ 0 hws (hrel h₁ (fun _ _ _ => rfl) 0 0) hA,
    hp, hi⟩

/-- The lent ranges of a call by signature are apart when the copies are apart and lie in
`[A, B)`, and the result's bytes lie wholly below `A` or from `B` on. -/
theorem rangesApart_sigLent {c : SigConv} {ps : List Ty} {r : Ty} {ws : List UInt64} {rp : UInt64}
    {A B : Nat}
    (hp : (copyRanges c.wordParam ps ws 0).Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1))
    (hi : ∀ x ∈ copyRanges c.wordParam ps ws 0, A ≤ x.1 ∧ x.1 + x.2 ≤ B) (hB : B ≤ 2 ^ 64)
    (hR : c.retPtr = true → (rp.toNat + r.size ≤ A ∨ B ≤ rp.toNat) ∧ rp.toNat + r.size ≤ 2 ^ 64) :
    RangesApart (sigLent c ps r ws rp) := by
  unfold RangesApart sigLent
  cases hc : c.retPtr
  · simp only [Bool.false_eq_true, ite_false, List.nil_append]
    exact ⟨hp, fun x hx => by have := hi x hx; omega⟩
  · obtain ⟨h1, h2⟩ := hR hc
    simp only [ite_true, List.singleton_append, List.pairwise_cons, List.mem_cons]
    refine ⟨⟨fun y hy => ?_, hp⟩, ?_⟩
    · have := hi y hy; omega
    · rintro x (rfl | hx)
      · exact h2
      · have := hi x hx; omega

/-! ## The hooked call -/

/-- A hook's outcome that holds a result returns as many words as the callee's return operands. -/
theorem SigRetAt.length {c : SigConv} {r : Ty} {v : r.carrier} {rp : UInt64} {out : HookOut}
    (h : SigRetAt c r v rp out) : out.rets.length = (sigRet c r).length := by
  unfold SigRetAt at h; unfold sigRet
  cases hc : c.retPtr <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at h ⊢
  · simp [retSlots, h.1]
  · simp [h.1]

/-- Returned words that hold a value hold it in the frame slots they are written to. -/
theorem WordsRel.writes {t : Ty} {v : t.carrier} {rets : List UInt64}
    (hv : WordsRel t v (Frame.ofList rets) 0) (hl : rets.length = t.slotN) (f : Frame) (d : Nat) :
    WordsRel t v (f.writes d rets) d := by
  obtain ⟨B, hB, hW⟩ := hv
  refine ⟨B, hB, wordsAt_iff.2 fun j hj => ?_⟩
  rw [Frame.writes_at _ _ _ _ (by omega), ← wordsAt_iff.1 hW j hj]
  simp [Frame.ofList]

/-- A call by signature in an open run whose hook realizes the callee's meaning `sem`, from a frame
`f₂` whose argument words and memory `h₁` hold the parameters `penv`, runs in one step and charges
the callee's bound at `penv`. Every protected byte lies outside the lent ranges, so the hook keeps
it, and the returned words land at `dst`, above `BP` and clear of the protected slots. The
continuation `c₂` then runs from any outcome that holds the meaning's result. -/
theorem sigHook_step {hooks : Callee → Option CallHook} (hh : run.hooks = some hooks)
    {tg : CallTarget} {ps : List Ty} {r : Ty} {req : Env ps → Prop}
    {sem : Env ps → World → r.carrier × World} {bound : CallCost ps} {hk : CallHook}
    (hc : hooks (importCallee tg ps r) = some hk) (hS : SigHookSound tg.conv req sem bound hk)
    {penv : Env ps} {f₂ : Frame} {h₁ : Heap} {w : World} {cl dst : Nat} {c₂ : Stmt}
    {k : List Kont} {β : Type} {Q : β → Frame → Heap → Prop} {prot pf : Nat → Prop} {r₂ : Out β}
    (hargs : ArgsHold tg.conv.wordParam h₁ penv (argWords f₂ ps 0) 0) (hwf : penv.wf) (hreq : req penv)
    (hw : w.halted = false)
    (hap : RangesApart (sigLent tg.conv ps r (argWords f₂ ps 0) (f₂ RRES)))
    (hprot : ∀ a, prot a → InLive bl a →
      ∀ x ∈ sigLent tg.conv ps r (argWords f₂ ps 0) (f₂ RRES), ¬ InR x.1 x.2 a)
    (hsep : bl.Sep) (hdst : BP < dst)
    (hpf : ∀ x, FR ≤ x → pf x → x < dst ∨ dst + (sigRet tg.conv r).length ≤ x)
    (hhalt : (sem penv w).2.halted = true → r₂.world = (sem penv w).2)
    (h₂ : ∀ out : HookOut, out.world = (sem penv w).2 → out.world.halted = false →
      SigRetAt tg.conv r (sem penv w).1 (f₂ RRES) out →
      (∀ a, prot a → InLive bl a → out.mem (UInt64.ofNat a) = h₁ (UInt64.ofNat a)) →
      MSimAt run bl ⟨c₂, k, f₂.writes dst out.rets, out.mem, out.world,
        cl + min (bound.atArgs penv) bound.ceil, Blocks.any⟩ k Q prot r₂ pf) :
    MSimAt run bl ⟨.seq (.call tg.sym (sigFrame tg.conv ps r) .skip (sigRet tg.conv r)
        (sigOps tg.conv ps) dst 0) c₂, k, f₂, h₁, w, cl, Blocks.any⟩ k Q prot
      ⟨r₂.val, r₂.world, min (bound.atArgs penv) bound.ceil + r₂.steps⟩ pf := by
  have A := hS penv _ (f₂ RRES) h₁ w hargs hwf hreq hw hap
  rw [← sigOps_eval] at A
  have hkeep : (hk.out ((sigOps tg.conv ps).map (Operand.eval f₂)) h₁ w).world.halted = false →
      ∀ a, prot a → InLive bl a →
        (hk.out ((sigOps tg.conv ps).map (Operand.eval f₂)) h₁ w).mem (UInt64.ofNat a) =
          h₁ (UInt64.ofNat a) :=
    fun hx a ha hl => A.keeps hx a (hl.lt64 hsep) (hprot a ha hl)
  refine MSimAt.hook_step (bl := bl) hh hc hw A.pre A.cost
    (fun hx => by rw [A.world] at hx ⊢; exact hhalt hx) hkeep
    (fun _ => Frame.writes_out _ _ _ _ (Or.inl hdst))
    (fun hx x hx' hp => Frame.writes_out _ _ _ _ (by rw [(A.result hx).length]; exact hpf x hx' hp))
    fun hx => h₂ _ A.world hx (A.result hx) (hkeep hx)


/-- A byte outside `[A, B)`, which holds the copies, and outside the result's bytes lies in no
lent range. -/
theorem not_inR_sigLent {c : SigConv} {ps : List Ty} {r : Ty} {ws : List UInt64} {rp : UInt64}
    {a A B : Nat} (hi : ∀ x ∈ copyRanges c.wordParam ps ws 0, A ≤ x.1 ∧ x.1 + x.2 ≤ B)
    (ha : a < A ∨ B ≤ a) (hR : c.retPtr = true → ¬ InR rp.toNat r.size a) :
    ∀ x ∈ sigLent c ps r ws rp, ¬ InR x.1 x.2 a := by
  intro x hx
  unfold sigLent at hx
  rcases List.mem_append.1 hx with hx | hx
  · cases hc : c.retPtr <;> simp only [hc, Bool.false_eq_true, ite_false, ite_true,
      List.not_mem_nil, List.mem_singleton] at hx
    subst hx; exact hR hc
  · have := hi x hx; unfold InR; omega

/-- The call by signature simulates the Core call: `LowerCallSig.Statement` holds. The argument
passing runs as a plain call's does (`sigArgs_runs`) and leaves the parameters in the argument
words, the call runs as its hook (`sigHook_step`), and the result is moved to where the tail mode
wants it: stored from the returned words or loaded from the result's temporary. -/
theorem lowerCallSig_sound : LowerCallSig.Statement := by
  intro run hooks hh fnSigs varTypes ps r req calleeSems calleeCosts m args tg hk hF hc hS tm shape d
    env k f h w cl bl H
  obtain ⟨f₁, h₁, R⟩ := sigArgs_runs (run := run) hF H
  have hroom := H.room
  have htc := tempBytes_le_ctxBytes tg.conv.wordParam ps 0
  have hlt := H.layout.sep.2 bl.cur List.mem_cons_self
  have hbase := H.layout.base
  have hb₁ : f₁ BP = UInt64.ofNat shape.frameBase := R.bp.trans H.bpOk
  -- the copies of the argument passing are not protected
  have hkeep₁ : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz r) varTypes
      shape.slotInfo shape.writable a → InLive bl a → h₁ (UInt64.ofNat a) = h (UInt64.ofNat a) :=
    fun a ha hl => R.keep a (hl.lt64 H.layout.sep) (by unfold Prot at ha; omega)
  -- the Core call's result, and its charge beyond the call tick
  let res : Out r.carrier := ⟨(calleeSems.get m (args.denote env) w).1,
    (calleeSems.get m (args.denote env) w).2, 0⟩
  let charge := min ((calleeCosts.get m).atArgs (args.denote env)) (calleeCosts.get m).ceil
  rcases H.tail with rfl | ⟨K, rfl, hts⟩ <;> cases hrp : tg.conv.retPtr
  all_goals simp only [callSigCode, hrp, ite_true, Bool.false_eq_true, ite_false]
  · -- in memory from words: the returned words are stored at the destination
    have hdn : d + r.size ≤ shape.frameBytes := by simpa [Tl.dsz] using H.dn
    refine (MSimAt.tick (r := ⟨res.val, res.world, charge + 0⟩) H.notHalted
      (MSimAt.runs H.notHalted R.runs R.bp hkeep₁ ?_)).of_eq rfl rfl (by simp [Exp.exec, Tick.cost, charge])
    refine sigHook_step (r₂ := res) hh hc hS R.hold H.wf H.req H.notHalted
      (rangesApart_sigLent R.apart R.within (by omega) fun e => by simp [hrp] at e)
      (fun a ha hl => not_inR_sigLent R.within (by unfold Prot at ha; omega) fun e => by simp [hrp] at e)
      H.layout.sep (by decide) (fun x hx _ => Or.inr ?_) (fun _ => rfl) fun out hwo hx hret _ => ?_
    · rcases hF.ret hrp with h2 | h2
      · simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [FR] at hx; simp [sigRet, hrp, retSlots, REXT]; omega
      · simp only [FR] at hx; simp [sigRet, hrp, retSlots, Ty.slotN, h2, REXT]; omega
    simp only [SigRetAt, hrp, Bool.false_eq_true, ite_false] at hret
    have hv := WordsRel.writes hret.2 hret.1 f₁ REXT
    rcases hF.ret hrp with hw2 | hz
    · have hts : r.slotTy = true := by simp only [refWordRet, Bool.and_eq_true] at hw2; exact hw2.1
      obtain ⟨B, hBl, hBr, hrun⟩ := stSlots_words (run := run) (bl := bl) (o := d) hts
        ((Frame.writes_out _ _ _ _ (Or.inl (by decide))).trans hb₁) hv
        (Blocks.Covers.cur (by omega) (by omega)) (by show _ ≤ 2 ^ 64; omega)
      refine MSimAt.done (h' := wr out.mem (shape.frameBase + d) B) hx hrun hwo.symm rfl rfl ?_
        fun x hx' hl => ?_
      · show Data.reprBytes _ (rd _ _ r.size)
        rw [← hBl, rd_wr _ _ _ (by rw [hBl]; show _ ≤ 2 ^ 64; omega)]; exact hBr
      · obtain ⟨_, h2, _⟩ := hx'
        simp only [Tl.dsz] at h2
        exact wr_out (by rw [hBl]; show _ ≤ 2 ^ 64; omega) (hl.lt64 H.layout.sep)
          (by unfold InR at h2; omega)
    · -- a result of no bytes
      have hn : r.slotN = 0 := by simp [Ty.slotN, hz]
      obtain ⟨B, hB, -⟩ := hret.2
      have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by rw [Data.reprBytes_length hB]; exact hz)
      subst hB0
      rw [hn]
      refine MSimAt.done hx (Runs.skip _ _) hwo.symm rfl rfl ?_ fun _ _ _ => rfl
      show Data.reprBytes _ (rd _ _ r.size)
      rw [hz]; exact hB
  · -- in memory through the result address: the callee writes the destination
    have hdn : d + r.size ≤ shape.frameBytes := by simpa [Tl.dsz] using H.dn
    refine (MSimAt.tick (r := ⟨res.val, res.world, charge + 0⟩) H.notHalted
      (MSimAt.runs H.notHalted R.runs R.bp hkeep₁ (MSimAt.runs H.notHalted (Runs.bin _ _ _ _ _ _)
        (Frame.set_ne _ _ (by decide)) (fun _ _ _ => rfl) ?_))).of_eq rfl rfl
        (by simp [Exp.exec, Tick.cost, charge])
    have hws : argWords (f₁.set RRES (BinOp.add.eval ((Operand.slot BP).eval f₁)
        ((Operand.imm (UInt64.ofNat d)).eval f₁))) ps 0 = argWords f₁ ps 0 :=
      argWords_congr ps 0 fun j' _ => Frame.set_ne _ _ (by simp only [RRES, RY, REXT]; omega)
    have hR : (f₁.set RRES (BinOp.add.eval ((Operand.slot BP).eval f₁)
        ((Operand.imm (UInt64.ofNat d)).eval f₁))) RRES = UInt64.ofNat (shape.frameBase + d) := by
      rw [Frame.set_same]; simp only [BinOp.eval, eval_slot, eval_imm, hb₁, ofNat_add_ofNat]
    have hRn : (UInt64.ofNat (shape.frameBase + d)).toNat = shape.frameBase + d := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine sigHook_step (r₂ := res) hh hc hS (by rw [hws]; exact R.hold) H.wf H.req H.notHalted ?_ ?_
      H.layout.sep (by decide) (fun x hx _ => Or.inr (by simp only [FR] at hx; simp [sigRet, hrp, REXT]; omega)) (fun _ => rfl)
      fun out hwo hx hret _ => ?_
    · rw [hws, hR]
      exact rangesApart_sigLent R.apart R.within (by omega) fun _ => by rw [hRn]; omega
    · rw [hws, hR]
      exact fun a ha hl => not_inR_sigLent R.within (by unfold Prot at ha; omega) fun _ => by
        rw [hRn]; unfold Prot at ha; simpa [Tl.dsz] using ha.2.1
    simp only [SigRetAt, hrp, ite_true, hR, hRn] at hret
    exact MSimAt.done hx (Runs.skip _ _) hwo.symm rfl rfl hret.2 fun _ _ _ => rfl
  · -- in slots from words: the callee returns straight into the destination slots
    have hK : FR ≤ K := H.tmOk.1
    refine (MSimAt.tick (r := ⟨res.val, res.world, charge + 0⟩) H.notHalted
      (MSimAt.runs H.notHalted R.runs R.bp hkeep₁ ?_)).of_eq rfl rfl (by simp [Exp.exec, Tick.cost, charge])
    refine sigHook_step (r₂ := res) hh hc hS R.hold H.wf H.req H.notHalted
      (rangesApart_sigLent R.apart R.within (by omega) fun e => by simp [hrp] at e)
      (fun a ha hl => not_inR_sigLent R.within (by unfold Prot at ha; omega) fun e => by simp [hrp] at e)
      H.layout.sep (by simp only [BP, FR] at hK ⊢; omega) (fun x _ hp => Or.inl (SProt.lt_word H.tmOk hp))
      (fun _ => rfl) fun out hwo hx hret _ => ?_
    simp only [SigRetAt, hrp, Bool.false_eq_true, ite_false] at hret
    exact MSimAt.done hx (Runs.skip _ _) hwo.symm rfl rfl (WordsRel.writes hret.2 hret.1 f₁ K)
      fun _ _ _ => rfl
  · -- in slots through the result address: the callee writes a temporary, which is loaded
    have hK : FR ≤ K := H.tmOk.1
    refine (MSimAt.tick (r := ⟨res.val, res.world, charge + 0⟩) H.notHalted
      (MSimAt.runs H.notHalted R.runs R.bp hkeep₁ (MSimAt.runs H.notHalted (Runs.bin _ _ _ _ _ _)
        (Frame.set_ne _ _ (by decide)) (fun _ _ _ => rfl) ?_))).of_eq rfl rfl
        (by simp [Exp.exec, Tick.cost, charge])
    -- the frame at the call, with the temporary's address in `RRES`
    generalize hF₁ : f₁.set RRES (BinOp.add.eval ((Operand.slot BP).eval f₁)
        ((Operand.imm (UInt64.ofNat (shape.frameBytes + tempBytes tg.conv.wordParam ps 0))).eval f₁))
      = F₁
    have hws : argWords F₁ ps 0 = argWords f₁ ps 0 := by
      rw [← hF₁]; exact argWords_congr ps 0 fun j' _ => Frame.set_ne _ _ (by simp only [RRES, RY, REXT]; omega)
    have hR : F₁ RRES =
        UInt64.ofNat (shape.frameBase + (shape.frameBytes + tempBytes tg.conv.wordParam ps 0)) := by
      rw [← hF₁, Frame.set_same]; simp only [BinOp.eval, eval_slot, eval_imm, hb₁, ofNat_add_ofNat]
    have hRn : (UInt64.ofNat (shape.frameBase + (shape.frameBytes + tempBytes tg.conv.wordParam ps 0))).toNat =
        shape.frameBase + (shape.frameBytes + tempBytes tg.conv.wordParam ps 0) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine sigHook_step (r₂ := res) hh hc hS (by rw [hws]; exact R.hold) H.wf H.req H.notHalted ?_ ?_
      H.layout.sep (by decide) (fun x hx _ => Or.inr (by simp only [FR] at hx; simp [sigRet, hrp, REXT]; omega)) (fun _ => rfl)
      fun out hwo hx hret _ => ?_
    · rw [hws, hR]
      exact rangesApart_sigLent R.apart R.within (by omega) fun _ => by rw [hRn]; omega
    · rw [hws, hR]
      exact fun a ha hl => not_inR_sigLent (A := shape.frameBase + shape.frameBytes)
        (B := shape.frameBase + shape.frameBytes + tempBytes tg.conv.wordParam ps 0 + r.size)
        (fun x hx => by have := R.within x hx; omega) (by unfold Prot at ha; omega) fun _ => by
          rw [hRn]; unfold InR; unfold Prot at ha; omega
    simp only [SigRetAt, hrp, ite_true, hR, hRn] at hret
    obtain ⟨f', hld, hfb, hlo, hwv⟩ := load_words (run := run) (bl := bl) (K := K)
      (o := shape.frameBytes + tempBytes tg.conv.wordParam ps 0) (f := F₁.writes REXT out.rets) hts
      (by rw [Frame.writes_out _ _ _ BP (Or.inl (by decide)), ← hF₁, Frame.set_ne (x := RRES) (y := BP) _ _ (by decide)]
          exact hb₁) (by decide) hK hret.2
      (Blocks.Covers.cur (by omega) (by omega)) (by show _ ≤ 2 ^ 64; omega)
    exact MSimAt.reaches_done hx hld hwo.symm rfl hfb hwv (fun _ _ _ => rfl)
      fun x _ hp => hlo x (SProt.lt_word H.tmOk hp)

end

end Millipede.Flat
