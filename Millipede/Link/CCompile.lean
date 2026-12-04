module

public import Millipede.Link.CDriveProof
public import Millipede.Top.Sound

@[expose] public section

/-!
# Soundness of a compiled program with C calls

`objLinkC_sound` states that a program which `Compile.objLinkC` compiles to an object runs as its
source under C-ABI conformance, when every C function it declares gives a cost and a stack. The
object is the assembly of a selected program `A`, and a
loader that starts `A` with the object's linker settings gives a machine whose traces collapse
onto the source's, within the source's stack bound and, per reactor step, the source's cost plus
the declared cost of its C calls.

## Theorem map

- `objLinkCands_ok` finds the candidate that the compile took, `lowerAt_ok` its lowered program,
  and `objOfLowered_ok` the stages of its backend: the allocated Lin program, the selected code,
  the budget check and the assembler.
- `guarded_chk` says that an accepted guarded selection passed its check, which for the backend on
  `cPlat` is `cCallsOk`, so `CFnsOf.of_cCallsOk` gives the program's C functions.
- `init16_of_start` gives the backend's `Init` state, with a stack region that ends at a multiple
  of 16, from the loader's start, and `initC_of_start` is its case for a selection on `cPlat`.
- `objLinkC_sound` applies `ccallSound` to the candidate, and carries its traces, stack bound and
  step costs to the source by the optimiser's simulation `Program.Sim`.
-/

namespace Millipede.Comp.X64

open Millipede.Compile (Lowered objOfLowered x64BackendC)

/-- A fold over candidates that keeps the first accepted one ends accepted only if it started
accepted or the backend accepted one of the candidates. -/
theorem objLinkCands_ok {β : Type} {get : β → Except String Lowered} {o : Compile.Options}
    {exts : List (String × CExt)} {r : Obj × Link.Config} :
    ∀ {cands : List (Opt.Config × β)} {acc : Except String (Obj × Link.Config)},
      cands.foldl (fun acc cand => match acc with
        | .ok r => .ok r
        | .error _ => (get cand.2).bind (objOfLowered (x64BackendC o exts))) acc = .ok r →
      acc = .ok r ∨ ∃ cand ∈ cands, (get cand.2).bind (objOfLowered (x64BackendC o exts)) = .ok r
  | [], _, h => .inl h
  | cand :: cands, acc, h => by
    rw [List.foldl_cons] at h
    rcases objLinkCands_ok h with h' | ⟨c', hm, hc⟩
    · cases acc with
      | ok r' => exact .inl h'
      | error e => exact .inr ⟨cand, List.mem_cons_self, h'⟩
    · exact .inr ⟨c', List.mem_cons_of_mem _ hm, hc⟩

/-- A program that `lowerAt` lowers passes the checks, and its lowered program is its Flat lowering
in table form with the size of `main`'s data. -/
theorem lowerAt_ok {q : Program} {l : Lowered} (h : Compile.lowerAt q = .ok l) :
    Compile.checks q = true ∧ ∃ fp, Flat.lower q = .ok fp ∧ l = ⟨Flat.hoist fp, q.mainData⟩ := by
  unfold Compile.lowerAt at h
  cases hm : Compile.checks q with
  | false => simp [hm] at h; cases h
  | true =>
    simp only [hm, Bool.true_eq_false, ↓reduceIte] at h
    cases hl : Flat.lower q with
    | error => simp [hl] at h; cases h
    | ok fp =>
      simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨rfl, fp, rfl, h.symm⟩

/-- The stages of a backend that `objOfLowered` passes: the Lin passes make `P`, selection makes
`A`, the budget check accepts `P`, and `A` assembles to the object, returned with `P`'s linker
settings. -/
theorem objOfLowered_ok {B : Backend} {l : Lowered} {r : Obj × Link.Config}
    (h : objOfLowered B l = .ok r) : ∃ P A obj, B.prep (Lin.linearizeTab l.tab l.mainData) = .ok P ∧
      B.select P = .ok A ∧ B.budgetOk P = true ∧ B.assemble A = .ok obj ∧
      r = (obj, B.linkConfig P) := by
  simp only [objOfLowered, bind, Except.bind, pure, Except.pure] at h
  split at h; · cases h
  rename_i P hP
  split at h; · cases h
  rename_i A hA
  cases hb : B.budgetOk P
  · simp [hb, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hb, Bool.true_eq_false, ↓reduceIte] at h
    split at h; · cases h
    rename_i obj ho
    cases h
    exact ⟨P, A, obj, hP, hA, hb, ho, rfl⟩

/-- A guarded computation that succeeds passed its check. -/
theorem guarded_chk {ε α : Type} {chk : Except ε Unit} {x : Except ε α} {a : α}
    (h : Compile.guarded chk x = .ok a) : chk = .ok () := by
  cases chk <;> simp_all [Compile.guarded, Except.bind]

/-- The own functions of a selection on `cPlat` have distinct names, `fnSym i` for function `i`. -/
theorem ownNames_nodupC {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    (hs : Millipede.X64.select k c P mb Compile.cPlat = .ok A) :
    ((A.funs.take P.funs.length).map (·.name)).Nodup := by
  have he : (A.funs.take P.funs.length).map (·.name) = (List.range P.funs.length).map Sel.fnSym := by
    obtain ⟨-, -, hlen, hk, -⟩ := Sel.select_spec (Millipede.X64.select_okP hs)
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_map, List.length_take] at h1
    obtain ⟨f, hf, hsf⟩ := hk i _ (List.getElem?_eq_getElem (by simp at h2; exact h2))
    simp only [List.getElem_map, List.getElem_take, List.getElem_range]
    rw [(List.getElem_eq_iff _).2 hf, hsf.name]
  rw [he]; unfold List.Nodup; rw [List.pairwise_map]
  exact List.nodup_range.imp fun hne e => hne (Mod.fnSym_inj e)

/-- The loader's start of a selected program `A` of `P` is an `Init` state whose stack region ends
at a multiple of 16, when the entry symbol names `A`'s function of `P`'s entry, the stack holds
`P`'s bound and the names of `A`'s functions of `P` are distinct. The stack region ends at Linux's
stack top, which is a multiple of 16. -/
theorem init16_of_start {k c : Nat} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {entry : String} {sz : Nat} {s₀ : MState Millipede.X64.Regs}
    (hld : A.Loaded symTab s₀.mem ∧ s₀.mem.WxorX) (hen : ∃ f, A.funs[P.main]? = some f ∧ f.name = entry)
    (hsz : P.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz)
    (hnd : ((A.funs.take P.funs.length).map (·.name)).Nodup)
    (hS : Start ⟨A, [], []⟩ symTab entry sz s₀) :
    ∃ lo N, Millipede.X64.Init k c P A symTab lo N s₀ ∧ (lo + 8 * N) % 16 = 0 := by
  obtain ⟨lo, N, hI⟩ := init_of_start (k := k) (c := c) hld hen hsz hnd hS
  refine ⟨lo, N, hI, ?_⟩
  have h1 : (Sel.wa lo N).toNat = lo + 8 * N := by
    have := hI.region.top; simp only [Sel.wa, UInt64.toNat_ofNat']; omega
  have h2 : Sel.wa lo N = Millipede.X64.linux.stackTop := by
    obtain ⟨a, -, hr⟩ := hS.regs
    rw [← hI.sp, hr]; rfl
  rw [h2] at h1; rw [← h1]; rfl

/-- The loader's start of the selected program `A` of `P'` on `cPlat` is an `Init` state of the
backend whose stack region ends at a multiple of 16, when the entry symbol names `A`'s function of
`P'`'s entry and the stack holds `P'`'s bound: `init16_of_start`, with the names of `A`'s functions
distinct by `ownNames_nodupC`. -/
theorem initC_of_start {k c : Nat} {mb : Sel.Flags} {P' : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {entry : String} {sz : Nat} {s₀ : MState Millipede.X64.Regs}
    (hsel : Millipede.X64.select k c P' mb Compile.cPlat = .ok A)
    (hld : A.Loaded symTab s₀.mem ∧ s₀.mem.WxorX) (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz)
    (hS : Start ⟨A, [], []⟩ symTab entry sz s₀) :
    ∃ lo N, Millipede.X64.Init k c P' A symTab lo N s₀ ∧ (lo + 8 * N) % 16 = 0 :=
  init16_of_start hld hen hsz (ownNames_nodupC hsel) hS

/-- From the start state `s₀`, the machine runs as program `p`, whose compiled Lin program is
`P'`, with each C call of `P'` one event. For every oracle of the machine there is a source oracle
under which the machine never gets stuck, its trace collapses onto the source's events with each C
call's own system calls folded into the call's event, its stack stays within the source's bound,
and each reactor step runs within the source's cost plus the declared cost of its C calls. -/
def CSoundFrom (p : Program) (P' : Lin.Prog) (s₀ : MState Millipede.X64.Regs) : Prop :=
  ∀ oracle : Oracle,
    let m := Machine.run x64Linux s₀ oracle
    let cSyms := (cFns p.cExts P').map CFn.sym
    let costModel := { x64Linux.costModel with sys := x64Linux.costModel.sys.withC p.cExts }
    ∃ oracle' : Oracle,
      m.NeverStuck ∧ CTraceEq cSyms m.trace (p.events oracle') ∧
      m.StackWithin (p.stackOwn x64Linux.frameModel) ∧
      ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
        CCollapse cSyms (m.trace (marks (k + 1))) (p.events oracle' k) ∧
        m.instrs (marks (k + 1)) - m.instrs (marks k) ≤
          p.stepCost k oracle' x64Linux.costModel +
            (costModel.sys.trace (p.events oracle' k) -
              costModel.sys.trace (eventsBefore p oracle' k))

/-- A program that `Compile.objLinkC` compiles to an object runs as its source under C-ABI
conformance, when every C function it declares gives a cost and a stack. The compile allocates a
Lin program `P'` and selects code `A` that assembles to the object, with `P'`'s linker settings.
For every placement of `A` by `symTab`, every context `Ctx` of memories in which `A` is loaded, and every C code
that conforms to the C ABI as `CAbi` states for the C functions `cFns p.cExts P'` and lies outside
`A`'s code, a machine
started at the object's entry symbol with its stack size runs as the source `p`, as
`CSoundFrom` states. The proof takes the candidate that the compile
accepted, whose check `cCallsOk` gives the C functions by `CFnsOf.of_cCallsOk`, takes the
backend's start from the loader's by `initC_of_start`, applies `ccallSound` to it, and carries the result to `p` because the candidate is an optimisation of `p`
with the same events, no larger stack bound and no larger step costs. -/
theorem objLinkC_sound {p : Program} {o : Compile.Options} {r : Obj × Link.Config}
    (h : Compile.objLinkC p o = .ok r) (hs : p.Safe) (hd : cDeclared p.cExts = true) :
    ∃ (P' : Lin.Prog) (A : Asm.Prog Millipede.X64.arch),
      (x64BackendC o p.cExts).assemble A = .ok r.1 ∧
      r.2 = Compile.linkConfigW (Compile.x64K o) (Compile.x64C o) P' ∧
      (∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx →
          (∀ m, Ctx m → A.Loaded symTab m ∧ m.WxorX) →
          CAbi symTab Ctx (CodeAt A symTab) (cFns p.cExts P') →
          ∀ s₀ : MState Millipede.X64.Regs, Ctx s₀.mem →
            Start ⟨A, [], []⟩ symTab r.2.entry r.2.stackSize s₀ →
          CSoundFrom p P' s₀) := by
  -- the candidate the compile accepted, an optimisation `q` of `p`, and its backend's stages
  unfold Compile.objLinkC Compile.objLinkCands at h
  rcases objLinkCands_ok h with h0 | ⟨⟨cfg, l⟩, hmem, hc⟩
  · cases h0
  obtain ⟨hg, -⟩ := Compile.front_mem hmem
  have hq := cfg.optimize_sim x64Linux.costModel x64Linux.frameModel p
  generalize cfg.optimize x64Linux.costModel x64Linux.frameModel p = q at hg hq
  simp only [hg] at hc
  cases hlw : Compile.lowerAt q with
  | error e => rw [hlw] at hc; cases hc
  | ok lw =>
  rw [hlw] at hc
  obtain ⟨hm, fp, hl, rfl⟩ := lowerAt_ok hlw
  obtain ⟨P', A, obj, hP, hA, hb, ho, rfl⟩ := objOfLowered_ok hc
  -- the allocation's refinement, the register locations, and the selection's check
  have L := Compile.prep_lock o _ _ hP
  rw [Compile.x64Cls_k, Compile.x64Cls_c] at L
  have hkc : Millipede.X64.KC (Compile.x64K o) (Compile.x64C o) :=
    ⟨by unfold Compile.x64K; (try split) <;> omega, by unfold Compile.x64C; decide⟩
  have hA1 := Compile.guarded_ok hA
  have hcc : cCallsOk p.cExts P' = .ok () := guarded_chk hA1
  have hA2 := Compile.guarded_ok hA1
  obtain ⟨-, hml, -, hfk, -⟩ := Sel.select_spec (Millipede.X64.select_okP hA2)
  obtain ⟨f, hf, hsf⟩ := hfk P'.main _ (List.getElem?_eq_getElem hml)
  refine ⟨P', A, ho, rfl, fun symTab Ctx hCtx hld habi s₀ hs₀ hst oracle => ?_⟩
  -- the backend's start, from the loader's
  obtain ⟨lo, N, hI, htop⟩ := initC_of_start (k := Compile.x64K o) (c := Compile.x64C o) hA2
    (hld _ hs₀) ⟨f, hf, hsf.name⟩ (Nat.le_refl _) hst
  -- the candidate's soundness, carried to `p`
  obtain ⟨oracle', h1, h2, h3, marks, h0, h4⟩ := ccallSound q fp _ _ P' o.sel A
    (cFns p.cExts P') p.cExts hm hl (Opt.Sim.safe hq hs) hkc L hA2 hb (CFnsOf.of_cCallsOk hcc hd)
    symTab Ctx lo N hCtx hld habi s₀ hs₀ hI htop oracle
  have hev : ∀ k, eventsBefore q oracle' k = eventsBefore p oracle' k := by
    intro k; cases k <;> simp [eventsBefore, Opt.Sim.events hq]
  intro m cSyms costModel
  refine ⟨oracle', h1, by rwa [Opt.Sim.events hq] at h2, h3.mono (Opt.Sim.stackOwn_le _ _ _ _ hq), marks, h0,
    fun k => ?_⟩
  obtain ⟨h5, h6, h7⟩ := h4 k
  rw [Opt.Sim.events hq] at h6 h7; rw [hev] at h7
  exact ⟨h5, h6, Nat.le_trans h7 (Nat.add_le_add_right (Opt.Sim.stepCost_le hq k oracle') _)⟩

end Millipede.Comp.X64
