module

public import Millipede.Top.CompileOther
public import Millipede.Object.ModuleCost
public import Millipede.Object.PruneSel

@[expose] public section

/-!
# The arm64 module backend

The arm64 part of a module compile and its lemmas. It is frozen in the library `MillipedeOther`
until the standard calling convention is in place on arm64.
-/

namespace Millipede.Mod

/-- The arm64 backend's part of a module compile under options `o`. A module refuses a frame of
more than 4096 slots, so that no function of the linked program has one and the arm64 return
sequence is the short one in every module. Under the standard convention it allocates parameters
to their argument locations and checks the arguments of each function, as on x64. -/
def a64Tgt (o : Compile.Options) : Tgt :=
  let k := Compile.a64K o
  let c := Compile.a64C o
  { target := arm64Linux, arch := A64.arch, asm := A64.asm, k, c,
    cls := RegAlloc.A64Reg.cls k c (Compile.a64Pins o), cls0 := RegAlloc.A64Reg.cls k 0,
    guard := true,
    maxFrame := 4096,
    selFast := fun lvo V T fs frs rls =>
      { RegAlloc.A64Reg.selector k c o.selA64 lvo (P := V) with
        instr := fun P => RegAlloc.A64Reg.selInstrArr k c o.selA64 lvo false T fs frs rls P }
    counts := fun lvo => RegAlloc.A64Reg.counts k c o.selA64 lvo
    insFast := fun lvo T frs rls V => RegAlloc.A64Reg.instrsArr k c o.selA64 lvo false T frs rls V
    argsOk := fun lv base p => !o.abi || (p.zipIdx base).all fun x => argsFn k c lv x.2 x.1
    costModel := A64.costModel
    linkCfg := Link.Config.a64Linux
    opts := ⟨"arm64-linux", o⟩
    cEntry := fun _ => false
    entryPinsOk := fun _ _ => true }

end Millipede.Mod
-- from Millipede/Object/ModuleSym.lean
/-- On arm64, the block of a call is the same after renaming for two callees with the same frame,
returned words and live set at the entry, when the renamings agree on the callees' names. -/
theorem a64_callBlock_ren (k c : Nat) {lvo lvo' : Option LiveSets} (mb far : Bool) {g g' : Nat}
    (a : List Flat.Operand) (d : Nat) (keep : Nat → Bool) {gf gf' : Option Lin.Fn}
    {symRen symRen' : String → String} (hg : gf'.map (fun f => (f.frame, f.ret.length)) =
      gf.map (fun f => (f.frame, f.ret.length)))
    (hl : RegAlloc.Live.liveIn lvo' g' 0 = RegAlloc.Live.liveIn lvo g 0)
    (hs : symRen' (Sel.fnSym g') = symRen (Sel.fnSym g)) :
    ((RegAlloc.A64Reg.calls k c mb far).callBlock k c g' a d keep (RegAlloc.Live.liveIn lvo' g' 0)
        gf').map (renB Asm.WSI.ren symRen') =
      ((RegAlloc.A64Reg.calls k c mb far).callBlock k c g a d keep (RegAlloc.Live.liveIn lvo g 0)
        gf).map (renB Asm.WSI.ren symRen) := by
  cases gf <;> cases gf' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at hg
  · rfl
  rename_i f f'
  simp only [Sel.CallOps.callBlock, hl, hg.1, hg.2]
  split
  · split <;> simp [Except.map, renB, Sel.CallOps.callIs, RegAlloc.A64Reg.calls,
      RegAlloc.A64Reg.selOps, Asm.WSI.ren, Asm.Ref.ren, hs]
  · rfl

/-- On arm64 under the standard convention, the block of a call is the same after renaming for two
callees with the same frame, returned words and live set at the entry, when the renamings agree on
the callees' names. -/
theorem a64_abiCallBlock_ren (k c : Nat) {lvo lvo' : Option LiveSets} (mb far : Bool) {g g' : Nat}
    (a : List Flat.Operand) (d : Nat) {gf gf' : Option Lin.Fn} {symRen symRen' : String → String}
    (hg : gf'.map (fun f => (f.frame, f.ret.length)) = gf.map (fun f => (f.frame, f.ret.length)))
    (hl : RegAlloc.Live.liveIn lvo' g' 0 = RegAlloc.Live.liveIn lvo g 0)
    (hs : symRen' (Sel.fnSym g') = symRen (Sel.fnSym g)) :
    ((RegAlloc.A64Reg.abiOps k c mb far).callBlock k c g' a d (RegAlloc.Live.liveIn lvo' g' 0) gf').map
        (renB Asm.WSI.ren symRen') =
      ((RegAlloc.A64Reg.abiOps k c mb far).callBlock k c g a d (RegAlloc.Live.liveIn lvo g 0) gf).map
        (renB Asm.WSI.ren symRen) := by
  cases gf <;> cases gf' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq, Prod.mk.injEq] at hg
  · rfl
  simp only [Sel.AbiOps.callBlock, hl, hg.1, hg.2]
  split
  · split <;> simp [Except.map, renB, RegAlloc.A64Reg.abiOps, RegAlloc.A64Reg.selOps, Asm.WSI.ren,
      Asm.Ref.ren, hs]
  · rfl

/-- On arm64 under the standard convention, renaming leaves the block of a `ret` unchanged. -/
theorem a64_abiRet_ren (k c : Nat) (mb far : Bool) (P : Lin.Prog) (fn : Lin.Fn) (symRen : String → String) :
    (RegAlloc.A64Reg.abiRet k c mb far P fn).map (renB Asm.WSI.ren symRen) =
      RegAlloc.A64Reg.abiRet k c mb far P fn := by
  unfold RegAlloc.A64Reg.abiRet; split <;> simp [Except.map, renB]

/-- On arm64, renaming leaves the block of a `ret` unchanged. -/
theorem a64_retBlock_ren (k c : Nat) (mb far : Bool) (fn : Lin.Fn) (symRen : String → String) :
    ((RegAlloc.A64Reg.calls k c mb far).retBlock k c fn).map (renB Asm.WSI.ren symRen) =
      (RegAlloc.A64Reg.calls k c mb far).retBlock k c fn := by
  unfold Sel.CallOps.retBlock; split <;> simp [Except.map, renB, RegAlloc.A64Reg.selOps]

/-- On arm64, the selected code of a renamed instruction of a renamed function, renamed by
`symRen'`, is the code its module selects from the arrays of its view, renamed by `symRen`, when no
frame of `P'` is far and the renamings agree on the callees, the instruction's buffer and the data
region. -/
theorem a64_selInstr_ren (k c : Nat) (mb : Sel.Flags) (H : CallAgree V P' lv lv' i i' renumbering fn)
    (hfar : A64.farProg P' = false) (n : String) {x : Instr} (hx : x ∈ fn.code) (pc : Nat)
    {symRen symRen' : String → String}
    (hfun : ∀ g a d, Instr.call g a d ∈ fn.code → symRen' (Sel.fnSym (renumbering g)) = symRen (Sel.fnSym g))
    (hdat : symRen' (Sel.dataSym i' pc) = symRen (Sel.dataSym i pc))
    (hmem : (∃ y, x = .base y) → symRen' Sel.memSym = symRen Sel.memSym) :
    (RegAlloc.A64Reg.selInstr k c mb (some lv') P' i' pc (fn.renN renumbering n) (x.ren renumbering)).map
        (renB Asm.WSI.ren symRen') =
      (RegAlloc.A64Reg.selInstrArr k c mb (some lv) false (Sel.ticksOf V) V.funs.toArray V.frames
        V.retLens V i pc fn x).map (renB Asm.WSI.ren symRen) := by
  cases x with
  | call g a d =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Lin.Instr.ren, H.keep hx,
      List.getElem?_toArray, hfar]
    split
    · exact a64_abiCallBlock_ren k c mb false a d (H.callee g a d hx).1 (H.liveIn_g hx) (hfun g a d hx)
    · exact a64_callBlock_ren k c mb false a d _ (H.callee g a d hx).1 (H.liveIn_g hx) (hfun g a d hx)
  | ret =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Lin.Instr.ren, hfar]
    split
    · erw [a64_abiRet_ren, a64_abiRet_ren]
      simp only [RegAlloc.A64Reg.abiRet, H.abiSaveList_eq, leafRa_renN]; rfl
    · erw [a64_retBlock_ren, a64_retBlock_ren]
      simp only [Sel.CallOps.retBlock, RegAlloc.A64Reg.calls_leaf, leafRa_renN]; rfl
  | ext s nr y as cs =>
    cases cs with
    | some _ => simp [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel,
        Lin.Instr.ren, Except.map]
    | none =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel, Lin.Instr.ren]
    split <;> (try split) <;> simp [Except.map, renB, Asm.WSI.ren, Asm.Ref.ren, hdat,
      RegAlloc.A64Reg.memAddrR, A64.symAddr]
  | jmp l | jcmp cs l =>
    have h := fun s cs => brBlock_ren (RegAlloc.A64Reg.brOps k c) (ren := Asm.WSI.ren) (f := symRen)
      (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) s cs l
    have h' := fun s cs => brBlock_ren (RegAlloc.A64Reg.brOps k c) (ren := Asm.WSI.ren) (f := symRen')
      (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) s cs l
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel,
      Sel.jumpSilentAt_eq H.self, Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
    first | erw [(h' _ [] ).2] | erw [(h' _ _).1]
    cases hs : (mb.jumps && Sel.jumpSilent fn.code pc l)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      first | erw [(h _ []).2] | erw [(h _ _).1]
    · rfl
  | jz o l =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel,
      Sel.jumpSilentAt_eq H.self, Lin.Instr.ren, Lin.Fn.renN, jumpSilent_ren]
    split
    · rfl
    · try simp only [RegAlloc.A64Reg.selInstr]
      try split
      all_goals simp_all [Except.map, renB, Asm.WSI.ren, Asm.Ref.ren]
  | _ =>
    simp only [RegAlloc.A64Reg.selInstr, RegAlloc.A64Reg.selInstrArr, Sel.jumpLabel,
      Lin.Instr.ren]
    all_goals (try split) <;> (try split) <;>
      simp [Except.map, renB, List.map_append, A64.symAddr,
        Asm.WSI.ren, Asm.Ref.ren, hmem]

-- from Millipede/Object/ModuleSel.lean
@[simp] theorem leafRa_renN (pl : RegAlloc.A64Reg.Plat) (renumbering : Nat → Nat) (n : String) (fn : Lin.Fn) :
    RegAlloc.A64Reg.leafRa pl (fn.renN renumbering n) = RegAlloc.A64Reg.leafRa pl fn := by
  simp [RegAlloc.A64Reg.leafRa]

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

-- from Millipede/Object/ModuleSelect.lean
theorem a64_entry_ren (f g : String → String) (l : List A64.Instr) :
    (A64.ops l).map (Asm.WSI.ren f) = (A64.ops l).map (Asm.WSI.ren g) := by
  simp

/-- No allocated function of the modules is far on arm64. -/
theorem Run.a64_far (R : Run (a64Tgt o) o srcs outs pss) (Q0 : Lin.Prog) :
    A64.farProg { Q0 with funs := funsP srcs pss } = false := by
  simp only [A64.farProg, List.any_eq_false, decide_eq_true_eq, Nat.not_lt]
  exact fun f hf => R.frame_le hf

/-- On arm64, the block of a module's allocated functions in the program the modules make together
is selected, and each function and buffer selected from it is, after renaming into the names of
the linked program, one that the module selected, renamed by the module's renaming. -/
theorem Run.a64_block (R : Run (a64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main < (funsP srcs pss).length) {m : Nat} {s : Src} {out : Out} {ps : Passes}
    (hs : srcs[m]? = some s) (ho : outs[m]? = some out) (hp : pss[m]? = some ps)
    {sel : List (Asm.Fn A64.arch × List (String × List UInt8))}
    (hsel : (ps.p.zipIdx out.imports.length).mapM
      (fun x => Sel.selFn (selOf (a64Tgt o) out ps) (viewP out ps) x.2 x.1) = .ok sel) :
    ∃ fs ds, Sel.selFns (RegAlloc.A64Reg.selector (Compile.a64K o) (Compile.a64C o) o.selA64
        (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) {} (Sel.fnSym Q0.main)
        { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss }
        (offAt Src.len srcs m) (renBlock (atM srcs m s) ps.p (s.lin.map (·.name))) = .ok (fs, ds) ∧
      (∀ f ∈ fs, ∃ r ∈ sel, renFn Asm.WSI.ren (globName srcs outs) f =
        renFn Asm.WSI.ren (fwdOf s out) r.1) ∧
      (∀ d ∈ ds, ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2)) := by
  obtain ⟨out', ho', M, F⟩ := R.ps_at hs hp
  rw [ho] at ho'; cases ho'
  rw [R.live_of Q0 hmain]
  refine selFns_block (atM srcs m s) ps.p (s.lin.map (·.name)) out.imports.length
    (offAt Src.len srcs m) sel (by simpa [Src.len] using F.lengths.2.2.1) (fun j fn n r hf hn h => ?_) hsel
  have hj : j < s.len := by
    have := (List.getElem?_eq_some_iff.1 hf).1; have := F.lengths.2.2.1; simp only [Src.len]; omega
  have H := R.callAgree Q0 hs ho hp hf
  have hw := F.wf_p hf
  refine selFn_ren n (fun pc x hx => ?_) ?_ rfl ?_ h (fun _ _ => rfl)
  · refine a64_selInstr_ren _ _ _ H (R.a64_far Q0) n hx pc (fun g a d hc => ?_) ?_ (by simp)
    · exact R.fwd_callee hs ho hp (by have := wfFn_call hw hc; omega)
    · exact fwd_data out hs hj pc
  · simp only [RegAlloc.A64Reg.selector, selOf, a64Tgt, H.abiSaveList_eq, RegAlloc.A64Reg.abiEntry,
      leafRa_renN]
    exact a64_entry_ren _ _ _
  · rw [← atM_own srcs m s j, ← M.base]
    exact R.fwd_callee hs ho hp (by omega)

theorem Run.a64_abiArgs (R : Run (a64Tgt o) o srcs outs pss) (ha : o.abi = true) (Q0 : Lin.Prog) :
    RegAlloc.A64Reg.abiArgs (Compile.a64K o) (Compile.a64C o) (some (liveP srcs pss))
      { Q0 with funs := funsP srcs pss } = true :=
  R.entryArgs (fun _ _ _ h => by simpa [a64Tgt, ha] using h) Q0

/-- On arm64, the allocated program the modules make together is selected, and each function and
buffer of the selected program is, after renaming into the names of the linked program, one that
a module selected, renamed by the module's renaming. -/
theorem Run.a64_select (R : Run (a64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main < (funsP srcs pss).length) :
    ∃ A, RegAlloc.A64Reg.select (Compile.a64K o) (Compile.a64C o) { Q0 with funs := funsP srcs pss }
        o.selA64 = .ok A ∧
      A.main = Q0.main ∧ A.bss = [(Sel.memSym, Q0.mem)] ∧
      (∀ f ∈ A.funs, ∃ m s out ps sel, ModSel (a64Tgt o) srcs outs pss m s out ps sel ∧
        ∃ r ∈ sel, renFn Asm.WSI.ren (globName srcs outs) f = renFn Asm.WSI.ren (fwdOf s out) r.1) ∧
      (∀ d ∈ A.data, ∃ m s out ps sel, ModSel (a64Tgt o) srcs outs pss m s out ps sel ∧
        ∃ r ∈ sel, ∃ e ∈ r.2, (globName srcs outs d.1, d.2) = (fwdOf s out e.1, e.2)) := by
  obtain ⟨fs, ds, h, hf, hd⟩ := R.selFns_all Q0 _ Asm.WSI.ren fun m s out ps sel hm =>
    R.a64_block Q0 hmain hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  refine ⟨{ funs := fs, data := ds, main := Q0.main, bss := [(Sel.memSym, Q0.mem)] }, ?_, rfl, rfl,
    hf, hd⟩
  have hcl : Compile.a64C o = 0 ∨ RegAlloc.Live.clobOk
      (RegAlloc.A64Reg.cls (Compile.a64K o) (Compile.a64C o)).across
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss } = true := by
    by_cases hc : Compile.a64C o = 0
    · exact Or.inl hc
    · rw [R.live_of Q0 hmain]; exact Or.inr (R.clob hc (a64_across_ren o) Q0)
  have hsel : Sel.select (RegAlloc.A64Reg.selector (Compile.a64K o) (Compile.a64C o) o.selA64
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) {} (Sel.fnSym Q0.main)
      { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss } =
      .ok { funs := fs, data := ds, main := Q0.main, bss := [(Sel.memSym, Q0.mem)] } := by
    simp only [Sel.select, hmain, ↓reduceIte]; erw [h]
    simp [bind, Except.bind, pure, Except.pure, RegAlloc.A64Reg.selector]; erw [List.append_nil]
  have hab : ¬(o.selA64.abi = true ∧ RegAlloc.A64Reg.abiArgs (Compile.a64K o) (Compile.a64C o)
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss }) { Q0 with funs := funsP srcs pss } = false) := by
    rintro ⟨h1, h2⟩
    simp only [Compile.Options.selA64] at h1
    rw [R.live_of Q0 hmain, R.a64_abiArgs h1] at h2
    cases h2
  simp only [RegAlloc.A64Reg.select, hab, hcl, ↓reduceIte]
  exact hsel


-- from Millipede/Object/ModuleCost.lean
/-- On arm64, the allocated program the modules make together passes the budget check with the
modules' potentials, when the module that holds the entry comes last. -/
theorem Run.a64_budget (R : Run (a64Tgt o) o srcs outs pss) (Q0 : Lin.Prog)
    (hmain : Q0.main + 1 = (funsP srcs pss).length) {s : Src} (hlast : srcs.getLast? = some s)
    (ht : s.top.isSome = true) :
    Sel.budgetOk (RegAlloc.A64Reg.counts (Compile.a64K o) (Compile.a64C o) o.selA64
      (RegAlloc.Live.of { Q0 with funs := funsP srcs pss })) A64.costModel { Q0 with funs := funsP srcs pss }
      (potG srcs pss) = true := by
  have hfar : A64.farProg { Q0 with funs := funsP srcs pss } = false := by
    simp only [A64.farProg, List.any_eq_false, decide_eq_true_eq, Nat.not_lt]
    exact fun f hf => R.frame_le hf
  rw [R.live_of Q0 (by omega)]
  simp only [Sel.budgetOk, Bool.and_eq_true]
  obtain ⟨v, hv, hle⟩ := R.entryOk Q0 hmain hlast ht
    ((RegAlloc.A64Reg.counts (Compile.a64K o) (Compile.a64C o) o.selA64 (some (liveP srcs pss))).entry
      { Q0 with funs := funsP srcs pss })
    (fun V lv renumbering fn n H hg => by
      simp only [a64Tgt, RegAlloc.A64Reg.counts, Sel.calleeFrame, Sel.calleeFn_eq H.self, H.self,
        Option.map_some, Option.getD_some, ← H.frame, Sel.calleeFn_eq (P := { Q0 with funs := funsP srcs pss }) hg,
        leafRa_renN, hg, H.abiSaveList_eq])
  refine ⟨?_, R.funsOk Q0 _ fun V lv i i' renumbering fn H n x pc hx =>
    a64_instrs_ren _ _ _ H hfar n hx pc⟩
  rw [hv]; exact decide_eq_true hle

-- from Millipede/Object/PruneSel.lean
theorem a64_abiArgs_keepOnly {k c : Nat} {P : Lin.Prog} {keep : Nat → Bool} (hk : keepOk P keep = true)
    (h : RegAlloc.A64Reg.abiArgs k c (some (RegAlloc.Live.compute P)) P = true) :
    RegAlloc.A64Reg.abiArgs k c (some (RegAlloc.Live.compute (P.keepOnly keep))) (P.keepOnly keep) = true :=
  entryArgs_keepOnly hk h

/-- No frame of the pruned program is far when none of the program's is. -/
theorem farProg_keepOnly {P : Lin.Prog} {keep : Nat → Bool} (hfar : A64.farProg P = false) :
    A64.farProg (P.keepOnly keep) = false := by
  simp only [A64.farProg, List.any_eq_false, decide_eq_true_eq, Nat.not_lt] at hfar ⊢
  intro f hf
  obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.1 hf
  obtain ⟨i, fn, hfi, -, -, rfl⟩ := keepOnly_inv hk'
  exact hfar fn (List.mem_of_getElem? hfi)

/-- On arm64, the pruned program is selected when the program is and none of its frames is far,
and each function and data item it selects is one the program selects at a kept number, after
renaming symbols. -/
theorem a64_select_keepOnly {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {keep : Nat → Bool}
    {A : Asm.Prog A64.arch} {symRen symRen' : String → String} (hk : keepOk P keep = true)
    (hl : RegAlloc.Live.of P = some (RegAlloc.Live.compute P)) (hfar : A64.farProg P = false)
    (hρ : SymAgree keep P.funs.length symRen symRen') (hA : RegAlloc.A64Reg.select k c P mb = .ok A) :
    ∃ A', RegAlloc.A64Reg.select k c (P.keepOnly keep) mb = .ok A' ∧
      KeptSel Asm.WSI.ren keep P A A' symRen symRen' := by
  have hl' := liveOf_keepOnly hk hl
  have hfar' : A64.farProg (P.keepOnly keep) = false := farProg_keepOnly hfar
  have hsel : Sel.select (RegAlloc.A64Reg.selector k c mb (some (RegAlloc.Live.compute P)) (P := P)) P =
      .ok A := by
    have h := hA
    unfold RegAlloc.A64Reg.select at h
    split at h; · cases h
    split at h
    · rw [hl] at h; exact h
    · cases h
  obtain ⟨A', h, H⟩ := sel_keepOnly (D' := RegAlloc.A64Reg.selector k c mb (some (RegAlloc.Live.compute
    (P.keepOnly keep))) (P := P.keepOnly keep)) (ren := Asm.WSI.ren) (symRen := symRen) (symRen' := symRen') hk hsel rfl rfl rfl
    fun i fn r hki hf hr => by
      have hi := (List.getElem?_eq_some_iff.1 hf).1
      have Hc := callAgree_keepOnly hk hki hf
      refine selFn_ren fn.name (fun pc x hx => ?_) ?_ rfl (hρ.1 i hki hi).1 hr (fun _ _ => rfl)
      · have := a64_selInstr_ren k c mb Hc hfar' fn.name hx pc (symRen := symRen) (symRen' := symRen')
          (fun g a d hg => (hρ.1 g (keep_call hk hki hf hg).2.1 (keep_call hk hki hf hg).2.2).1)
          ((hρ.1 i hki hi).2 pc) (fun _ => hρ.2)
        have e := RegAlloc.A64Reg.selInstrArr_eq k c mb (some (RegAlloc.Live.compute P)) hf pc x
        rw [hfar] at e
        rw [e] at this
        exact this
      · simp only [RegAlloc.A64Reg.selector, Hc.abiSaveList_eq, RegAlloc.A64Reg.abiEntry, leafRa_renN]
        exact a64_entry_ren _ _ _
  refine ⟨A', ?_, H⟩
  unfold RegAlloc.A64Reg.select at hA ⊢
  simp only [hl']
  split at hA
  · cases hA
  rename_i hab
  rw [if_neg fun ⟨h1, h2⟩ => hab ⟨h1, by
    cases hb : RegAlloc.A64Reg.abiArgs k c (RegAlloc.Live.of P) P
    · rfl
    · rw [hl] at hb; rw [a64_abiArgs_keepOnly hk hb] at h2; cases h2⟩]
  split at hA
  · rename_i hc
    rw [ite_eq_left (hc.imp id fun h => ?_)]
    · exact h
    rw [hl] at h
    exact clobOk_keepOnly (fun renumbering ins x => by cases ins <;> rfl) hk h
  · cases hA

/-- On arm64, the budget check of the pruned program passes when the program's does and none of
its frames is far. -/
theorem a64_budget_keepOnly {k c : Nat} {mb : Sel.Flags} {N : Sel.Cert} (hk : keepOk P keep = true)
    (hl : RegAlloc.Live.of P = some (RegAlloc.Live.compute P)) (hfar : A64.farProg P = false)
    (h : Sel.budgetOk (RegAlloc.A64Reg.counts k c mb (RegAlloc.Live.of P)) A64.costModel P N = true) :
    Sel.budgetOk (RegAlloc.A64Reg.counts k c mb (RegAlloc.Live.of (P.keepOnly keep))) A64.costModel
      (P.keepOnly keep) (fun g => N (unrank keep P.funs.length g)) = true := by
  have hfar' : A64.farProg (P.keepOnly keep) = false := farProg_keepOnly hfar
  rw [liveOf_keepOnly hk hl]
  rw [hl] at h
  obtain ⟨hm, -, -⟩ := Lin.keepOk_spec hk
  refine budgetOk_keepOnly hk ?_ (fun i fn hki hf pc x hx => ?_) h
  · obtain ⟨-, hml, -⟩ := Lin.keepOk_spec hk
    obtain ⟨fn, hf⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    simp only [RegAlloc.A64Reg.counts]
    rw [show (P.keepOnly keep).main = rank keep P.main from rfl, keepOnly_frame hm]
    simp only [keepOnly_get hf hm, hf, Option.map_some, Option.getD_some,
      (callAgree_keepOnly hk hm hf).abiSaveList_eq, Sel.calleeFn_eq (keepOnly_get hf hm),
      Sel.calleeFn_eq hf, leafRa_renN]
  have := a64_instrs_ren k c mb (callAgree_keepOnly hk hki hf) hfar' fn.name hx pc
  simp only [RegAlloc.A64Reg.counts]
  rw [this]
  have := RegAlloc.A64Reg.instrsArr_agree k c mb (some (RegAlloc.Live.compute P)) P i fn hf pc x
  rw [hfar] at this
  simpa using this


-- from ModuleSym
namespace Millipede.RegAlloc.A64Reg

open A64

@[simp] theorem ops_ren (f : String → String) (l : List A64.Instr) :
    (ops l).map (Asm.WSI.ren f) = ops l := by
  simp [ops, Asm.WSI.ren]

@[simp] theorem ren_comp_op (f : String → String) :
    Asm.WSI.ren f ∘ (Asm.WSI.op : A64.Instr → A64.SI) = Asm.WSI.op := rfl

@[simp] theorem memX_ren (f : String → String) (k c : Nat) (mb : Bool) (a : Flat.Operand)
    (off : UInt64) : (memX k c mb a off).map (Asm.WSI.ren f) = memX k c mb a off := by
  unfold memX memAddrR; split <;> simp

end Millipede.RegAlloc.A64Reg


-- from Millipede/Object/ModuleBudget.lean
/-- Renaming a call changes no location that an arm64 instruction destroys. -/
theorem a64_across_ren (o : Compile.Options) (renumbering : Nat → Nat) (ins : Lin.Instr) (x : Nat) :
    (a64Tgt o).cls.across (ins.ren renumbering) x = (a64Tgt o).cls.across ins x := by
  cases ins <;> rfl

-- from Millipede/Object/ModuleSym.lean
/-- The symbolic instruction of a word ISA with its symbol renamed by `f`. -/
def WSI.ren {I : Type} (f : String → String) : WSI I → WSI I
  | .op i => .op i
  | .fix k i r => .fix k i (r.ren f)

-- from Millipede/Object/ModuleAsm.lean
/-- Renaming an arm64 symbolic instruction keeps what assembly reads of it. -/
theorem a64_renLaws : RenLaws A64.asm Asm.WSI.ren where
  size _ _ := rfl
  asmSI f lab off si := by
    cases si with
    | op i => simp only [Asm.WSI.ren, A64.asm, Asm.wordAsm, Asm.wordSI]; split <;> rfl
    | fix k i r =>
      cases r <;> simp only [Asm.WSI.ren, Asm.Ref.ren, A64.asm, Asm.wordAsm, Asm.wordSI] <;>
        cases A64.W.word i <;> cases A64.W.fixable k i <;> simp [Except.map, renR] <;> split <;>
          (try split) <;> (try split) <;> simp_all
  resolve f symRen a si := by cases si <;> rfl

