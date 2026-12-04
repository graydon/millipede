module

public import Millipede.Link.HeadlineC
public import Millipede.Link.C.EntryC
public import Millipede.Link.C.SelectC

@[expose] public section

/-!
# A root module that calls C functions, linked by the system linker

A module that holds the root program, imports nothing and declares C functions is compiled by
`Mod.build` with `Mod.compileC` and written by `Mod.objectC` as one relocatable object. This file
proves `ModuleC.Statement`, that the processes the system linker starts from that object run as the
root program, from two statements about the module's compile. `ModCSel.Statement` says what the
compile and the object give the machine: a view `P` of the module's passes cut down to the functions
the entry reaches, its selection `A` on `Mod.cPlatMod`, whose objects the object file holds with
their symbols renamed by `symRen` and with C names for some of them, and the facts `RootCSel` the
machine's run reads. `ModCSrc.Statement` says what the view's Lin run gives the source: the laws of
the states it reaches and the collapse of each of its runs of `CStep` onto the root program's
events, bundled as `RootCSrc`.

The process runs the renamed selection, and the backend's theorems speak of `A` itself under the
linker's placement composed with `symRen`, which places `A`'s functions where the process has them.

Theorem map.
- `build_okC`: a build of a module that declares C functions gives the compile's facts `ModRunC` on
  `Mod.x64TgtC`.
- `codeAt_ren`, `cAbi_ren`, `start_ren`: the code addresses, the C-ABI conformance and the loader's
  start of the renamed selection are those of `A` under the composed placement.
- `RootCSel.arm`: the facts `CArm` of the module run on `cPlatMod`, with the alignment from
  `align_of_alignOkMod`.
- `orcMain_boundary`: at a reactor-step boundary the potential of a state related by `ORcMain` is
  `0`, from the budget and the entry's check.
- `moduleC_of`: `ModuleC.Statement` from `ModCSel.Statement` and `ModCSrc.Statement`, by
  `start_ren` and `init16_of_start` for the backend's start, `cDriveMain`, `RootCSrc.reach` and
  `RootCSrc.collapse`, as `cRun_of` joins the two halves of a whole program.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-- The view `P` is the allocated view of the compile of the module `m`, which imports nothing,
under options `o` for the system linker, cut down to the functions that a set `keep` closed under
calls marks: the front gives the unit `s`, the passes of `Mod.x64TgtC o` on `s` give `ps`, and `P`
keeps the functions of `ps`'s view that `keep` marks. -/
def ModCView (o : Compile.Options) (m : ModSrc) (P : Lin.Prog) : Prop :=
  ∃ (s : Mod.Src) (out : Mod.Out) (ps : Mod.Passes) (keep : Nat → Bool), Mod.front o m = .ok s ∧
    out.imports = [] ∧
    Mod.passes (Mod.x64TgtC o) o (out.imports.toArray[·]?) 0 (Mod.argWordsAt s.words 0) s.lin =
      .ok ps ∧ Lin.keepOk (Mod.viewP out ps) keep = true ∧ P = (Mod.viewP out ps).keepOnly keep

/-- What the compile of a root module and its object give the machine's run (proof-only
evidence). `P` is the module's view and `A` its selection on `Mod.cPlatMod` with the flags `mb`,
the live sets `lf` and the certificate of potentials `Ct`, under the register counts `k` and `c`;
the object file `obj` holds `A` with its symbols renamed by `symRen`, and `p` is the root program,
whose C functions in `P` are `fns`. -/
structure RootCSel (k c : Nat) (p : Program) (obj : Compile.SysObject) (P : Lin.Prog)
    (A : Asm.Prog Millipede.X64.arch) (symRen : String → String) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (Ct : Sel.Cert)
    (fns : List CFn) : Prop where
  /-- the register counts are within x64's -/
  kc : Millipede.X64.KC k c
  /-- `A` is the selection of `P` on `cPlatMod` with the live sets `lf` -/
  sel : Millipede.X64.SelectedWith k c mb lf P A Mod.cPlatMod
  /-- `P` is well formed -/
  wf : P.Wf
  /-- every certified position passes its local budget check -/
  budget : Sel.funsOk ((Millipede.X64.counts k c mb (lf.live P) Mod.cPlatMod).ins P)
    (RegAlloc.retLen P) x64Linux.costModel Ct 0 P.funs = true
  /-- the entry is certified and its potential pays for `main`'s entry sequence -/
  entry : ∃ v, Ct P.main 0 = some v ∧
    ((Millipede.X64.counts k c mb (lf.live P) Mod.cPlatMod).entry P : Int) + v ≤ 0
  /-- every function has code -/
  code : ∀ g, Sel.HasCode P g
  /-- every function selects to code of positive size -/
  size : Sel.CodeSized P A
  /-- the names of `A`'s functions of `P` are distinct -/
  names : ((A.funs.take P.funs.length).map (·.name)).Nodup
  /-- the renaming keeps the names of `A`'s functions apart -/
  renInj : ∀ f ∈ A.funs, ∀ g ∈ A.funs, symRen f.name = symRen g.name → f.name = g.name
  /-- the renaming keeps the symbol of each C function -/
  cSyms : ∀ x ∈ fns, symRen x.sym = x.sym
  /-- the object's entry symbol is the renamed name of `A`'s function of `P`'s entry -/
  entrySym : ∃ f, A.funs[P.main]? = some f ∧ symRen f.name = obj.entry
  /-- the object's stack holds `P`'s bound -/
  stack : P.stackBytes (Millipede.X64.frameModel.words k c) ≤ obj.stack
  /-- `P`'s bound is within the root program's -/
  stackOwn : P.stackBytes (Millipede.X64.frameModel.words k c) ≤ p.stackOwn x64Linux.frameModel
  /-- `P`'s entry block has the size of the root program's entry data -/
  mainData : (Sel.calleeFn P P.main).data = p.mainData
  /-- `P`'s `main` is the entry function -/
  mainName : (Sel.calleeFn P P.main).name = Mod.entrySym
  /-- no call reaches a function named as the entry function -/
  noCallMain : ∀ (i : Nat) (fi : Lin.Fn) (pc g : Nat) (args : List Flat.Operand) (d : Nat),
    P.funs[i]? = some fi → fi.code[pc]? = some (.call g args d) →
    (Sel.calleeFn P g).name ≠ Mod.entrySym
  /-- the C functions of `P` are those the root program declares -/
  cfns : CFnsOf p.cExts P fns

/-- What the Lin run of a root module's view `P` gives the source (proof-only evidence), for the
root program `p` whose C functions in `P` are `fns`. From a start whose root block has the size of
`p`'s entry data and whose blocks are apart, the states that the runs of `CStep` reach meet
`CReachLaws` and keep their blocks apart, and every run of `CStep` along which the blocks stay
apart collapses onto `p`'s events, as `CEnv.Statement` states for a whole program. -/
structure RootCSrc (p : Program) (P : Lin.Prog) (fns : List CFn) : Prop where
  /-- the laws of the reached states, which contain the start and keep the blocks apart -/
  reach : ∀ (oracle : Oracle) (st : Millipede.Start), st.root.size = p.mainData → (P.init st).blocks.Sep →
    ∃ Inv : Lin.State → Prop, CReachLaws x64Linux.costModel P fns oracle Inv ∧ Inv (P.init st) ∧
      ∀ s, Inv s → s.blocks.Sep
  /-- each run of `CStep` collapses onto `p`'s events, with marks at reactor-step boundaries -/
  collapse : ∀ (oracle : Oracle) (st : Millipede.Start) (run : Nat → Lin.State),
    st.root.size = p.mainData → CRunOf x64Linux.costModel P fns oracle st run →
    (∀ i, (run i).blocks.Sep) →
    let cSyms := fns.map CFn.sym
    let costModel' := { x64Linux.costModel with sys := x64Linux.costModel.sys.withC p.cExts }
    ∃ oracle' : Oracle,
      (∀ i, ∃ k ss, CCollapse cSyms (run i).world.events ss ∧ ss <+: p.events oracle' k) ∧
      (∀ k, ∃ i ss, p.events oracle' k <+: ss ∧ CCollapse cSyms (run i).world.events ss) ∧
      ∃ β : Nat → Nat, β 0 = 0 ∧ ∀ k, β k ≤ β (k + 1) ∧ AtBoundary P (run (β (k + 1))) ∧
        CCollapse cSyms (run (β (k + 1))).world.events (p.events oracle' k) ∧
        (run (β (k + 1))).clock - (run (β k)).clock ≤ p.stepCost k oracle' x64Linux.costModel +
          (costModel'.sys.trace (p.events oracle' k) - costModel'.sys.trace (eventsBefore p oracle' k))

/-- The compile side of `ModuleC.Statement`: a root module without imports, compiled by `Mod.build`
and written by `Mod.objectC`, gives a view `P` of its passes, a selection `A` of it on `cPlatMod`
whose objects, with their symbols renamed by some `symRen` and further names for some of them, the
object file holds in one relocatable ELF file, and the facts `RootCSel`. -/
def ModCSel.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrc) (out : Mod.Out) (p : Program) (obj : Compile.SysObject),
    m.imports = [] → m.cImports ≠ [] → m.root = some p → p.Coh m.own → p.Safe →
    cDeclared m.cImports = true → Mod.build o m (fun _ => none) = .ok out →
    Mod.objectC (Mod.x64TgtC o) [out] = .ok obj →
    ∃ (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch) (symRen : String → String)
      (objs objs' : List Obj) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (Ct : Sel.Cert),
      Asm.ObjectsOf Millipede.X64.asm (Mod.renP Millipede.X64.SI.ren symRen A) objs ∧
      Obj.AliasedAll objs objs' ∧
      ElfRel.writeByteArray ElfRel.x64 (Obj.concat objs') = .ok obj.bytes ∧
      RootCSel (Compile.x64K o) (Compile.x64C o) p obj P A symRen mb lf Ct (cFns p.cExts P) ∧
      ModCView o m P

/-- The source side of `ModuleC.Statement`: the view `P` of a root module without imports, whose
C functions are the root program's, runs as the root program, as `RootCSrc` states. -/
def ModCSrc.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrc) (p : Program) (P : Lin.Prog),
    m.imports = [] → m.cImports ≠ [] → m.root = some p → p.Coh m.own → p.Safe →
    cDeclared m.cImports = true → ModCView o m P → CFnsOf p.cExts P (cFns p.cExts P) → RootCSrc p P (cFns p.cExts P)

/-- A successful build of a module that declares C functions ran the front, which gave the unit
`s`, and `Mod.compileC` on `s`, whose facts `ModRunC` on the target `Mod.x64TgtC` hold of some
passes `ps`, and recorded the module's declarations in the output. -/
theorem build_okC {o : Compile.Options} {m : ModSrc} {sigs : String → Option Mod.Sig} {out : Mod.Out}
    (hc : m.cImports ≠ []) (h : Mod.build o m sigs = .ok out) :
    ∃ s out₀ ps, Mod.front o m = .ok s ∧
      Mod.ModRunC (Mod.x64TgtC o) o (Mod.cCallsOkFns m.cImports) s out₀ ps ∧
      out = out₀.recordDecls m.decls := by
  obtain ⟨s, out₀, hf, hr, ho⟩ := Mod.build_run h
  have he : m.cImports.isEmpty = false := by cases h' : m.cImports <;> simp_all
  simp only [he, Bool.false_eq_true, ite_false] at hr
  obtain ⟨ps, M⟩ := Mod.ModRunC.of_compileCalls hr
  exact ⟨s, out₀, ps, hf, M, ho⟩

section Ren
variable {A : Asm.Prog Millipede.X64.arch} {symRen : String → String}

/-- An address lies in the code of a function of the selection `A` renamed by `symRen` and placed
by `symTab` exactly when it lies in the code of a function of `A` placed by `symTab` after
`symRen`, because renaming keeps the size of each function's code. -/
theorem codeAt_ren (symTab : String → Option UInt64) :
    CodeAt (Mod.renP Millipede.X64.SI.ren symRen A) symTab = CodeAt A fun s => symTab (symRen s) := by
  funext y
  simp only [CodeAt, Mod.renP, List.mem_map]
  apply propext
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, b, hb, hy⟩
    exact ⟨g, hg, b, hb, by rwa [Mod.x64_renFn_size] at hy⟩
  · rintro ⟨g, hg, b, hb, hy⟩
    exact ⟨_, ⟨g, hg, rfl⟩, b, hb, by rwa [Mod.x64_renFn_size]⟩

/-- The C-ABI conformance of the C functions `fns` for the renamed selection is that for `A` under
the placement composed with the renaming, when the renaming keeps each C function's symbol. -/
theorem cAbi_ren {symTab : String → Option UInt64} {Ctx : Memory → Prop} {fns : List CFn}
    (hc : ∀ x ∈ fns, symRen x.sym = x.sym)
    (h : CAbi symTab Ctx (CodeAt (Mod.renP Millipede.X64.SI.ren symRen A) symTab) fns) :
    CAbi (fun s => symTab (symRen s)) Ctx (CodeAt A fun s => symTab (symRen s)) fns := by
  rw [codeAt_ren] at h
  exact ⟨fun x hx => by rw [hc x hx]; exact h.placed x hx,
    fun x hx ag hag => h.abi x hx ag (by rwa [hc x hx] at hag),
    fun x hx ag hag => h.outside x hx ag (by rwa [hc x hx] at hag)⟩

/-- The loader's start of the renamed selection, entered at the renamed name of `entry`, is a start
of `A` entered at `entry` under the placement composed with the renaming, when the renaming keeps
the names of `A`'s functions apart. -/
theorem start_ren {symTab : String → Option UInt64} {entry : String} {sz : Nat}
    {s₀ : MState Regs}
    (hinj : ∀ f ∈ A.funs, ∀ g ∈ A.funs, symRen f.name = symRen g.name → f.name = g.name)
    (hS : Start ⟨Mod.renP Millipede.X64.SI.ren symRen A, [], []⟩ symTab (symRen entry) sz s₀) :
    Start ⟨A, [], []⟩ (fun s => symTab (symRen s)) entry sz s₀ := by
  obtain ⟨hw, hr, ⟨lo, N, hR, hz, htop, hN, hb⟩, hbss, hdist⟩ := hS
  refine ⟨hw, hr, ⟨lo, N, hR, hz, htop, hN, fun b hb' D hD => hb _ (List.mem_map_of_mem hb') D hD⟩,
    Mod.bssAt_ren hbss, fun f hf g hg hne hfs hgs a b ha hb' => ?_⟩
  exact hdist _ (List.mem_map_of_mem hf) _ (List.mem_map_of_mem hg) (fun h => hne (hinj f hf g hg h))
    (by rwa [Mod.x64_renFn_size]) (by rwa [Mod.x64_renFn_size]) a b ha hb'

end Ren

section Root
variable {k c : Nat} {p : Program} {obj : Compile.SysObject} {P : Lin.Prog}
  {A : Asm.Prog Millipede.X64.arch} {symRen : String → String} {mb : Sel.Flags} {lf : RegAlloc.LiveFn} {Ct : Sel.Cert}
  {fns : List CFn}

/-- The facts `CArm` of the run of a root module's selection on `cPlatMod` with `main` at the
bottom, in a context of memories `Ctx` that the C functions `fns` keep, from an `Init` state whose
stack region ends at a multiple of 16. -/
theorem RootCSel.arm (H : RootCSel k c p obj P A symRen mb lf Ct fns) {symTab : String → Option UInt64}
    {Ctx : Memory → Prop} {lo N : Nat} {m₀ : MState Regs} (hst : Stable Ctx)
    (hI : Millipede.X64.Init k c P A symTab lo N m₀) (htop : (lo + 8 * N) % 16 = 0)
    (habi : CAbi symTab Ctx (CodeAt A symTab) fns) :
    CArm Mod.alignOkMod Mod.cPlatMod.alignErr k c mb P A symTab lo N lf Ctx x64Linux.costModel Ct .main fns where
  kc := H.kc
  sel := H.sel
  wf := H.wf
  budget := H.budget
  stable := hst
  room := by rw [Sel.Conv.need_main rfl]; exact hI.bound
  top := htop
  align hal := align_of_alignOkMod hal H.mainName H.noCallMain
  code := H.code
  size := H.size
  abi := habi

/-- At a reactor-step boundary the potential of a state related by `ORcMain` is `0`. A running
state there is at the reactor loop's test with no activation suspended, whose certified potential
the budget check sets to `0`; a halted state has potential `0`; and at the loader's start the
potential is the entry sequence's length plus that of Lin's start, which is `0` there, and the
entry's check bounds the sum by `0`. -/
theorem orcMain_boundary (H : RootCSel k c p obj P A symRen mb lf Ct fns) {symTab : String → Option UInt64}
    {Ctx : Memory → Prop} {lo N : Nat} {oracle : Oracle} {m₀ : MState Regs} {s : Lin.State}
    {t : MX.State} {q : Int}
    (hR : ORcMain Mod.alignOkMod Mod.cPlatMod.alignErr k c mb P A symTab lo N lf Ctx Ct oracle m₀ s t q)
    (hbd : AtBoundary P s) : q = 0 := by
  -- the certified potential of a running state at a boundary is `0`
  have hzero : ∀ u : Lin.State, u.world.halted = false → Sel.PotOk P Ct u → AtBoundary P u →
      Sel.pot P Ct u = 0 := fun u hh hp hb => by
    obtain ⟨hst, fn, l, hf, hi⟩ := hb hh
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp.1
    have hok := Sel.funsOk_local H.budget u.fn fn hf u.pc _ hi v hv
    have h1 : ((1 : UInt64) = 0) = False := by decide
    simp only [Sel.instrOk, h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [Sel.pot_eq hv]
    show v + Sel.stackPot P Ct u.fn u.stack = 0
    rw [hst, hok.2]; rfl
  rcases hR with ⟨⟨cl, hM, hp, rfl, -⟩ | ⟨-, -, rfl⟩, -⟩ | ⟨rfl, rfl, rfl⟩
  · exact hzero s (Sel.pkg_run _ _ _ _ hM.1).1 hp hbd
  · rfl
  · -- the loader's start: Lin's start is certified, so its potential is `0` and so is the entry's
    obtain ⟨v, hv, hev⟩ := H.entry
    have hp : Sel.PotOk P Ct (mainLinC Mod.alignOkMod Mod.cPlatMod.alignErr k c mb P A symTab lo N lf
        oracle m₀) := ⟨by simp [mainLinC, Lin.Prog.init, hv], trivial⟩
    have h0 := hzero _ rfl hp hbd
    have hpv : Sel.pot P Ct (mainLinC Mod.alignOkMod Mod.cPlatMod.alignErr k c mb P A symTab lo N lf
        oracle m₀) = v := by simp [Sel.pot, mainLinC, Lin.Prog.init, hv, Sel.stackPot]
    rw [h0]
    have : (0 : Int) ≤ (entryLen Mod.alignOkMod Mod.cPlatMod.alignErr k c mb P lf : Int) := by omega
    show (entryLen Mod.alignOkMod Mod.cPlatMod.alignErr k c mb P lf : Int) + 0 = 0
    have : (entryLen Mod.alignOkMod Mod.cPlatMod.alignErr k c mb P lf : Int) + v ≤ 0 := hev
    omega

/-- `ModuleC.Statement` follows from its compile side `ModCSel.Statement` and its source side
`ModCSrc.Statement`. The process runs the renamed selection, so the selection runs under the
linker's placement composed with the renaming, where the loader's start is an `Init` state of it
(`start_ren`, `init16_of_start`), from which the machine follows a run of `CStep` from Lin's start (`cDriveMain`, with the laws of
`RootCSrc.reach`), and that run collapses onto the root program's events (`RootCSrc.collapse`). The
marks of a reactor step are the machine times of the Lin positions at its boundaries, where the
potential is `0` (`orcMain_boundary`), and the stack stays within the view's bound, which is within
the root program's. -/
theorem moduleC_of (hS : ModCSel.Statement) (hR : ModCSrc.Statement) : ModuleC.Statement := by
  intro o m out p obj him hci hroot hcoh hsafe hdecl hb hobj
  obtain ⟨P, A, symRen, objs, objs', mb, lf, Ct, hO, hA, hW, H, hV⟩ :=
    hS o m out p obj him hci hroot hcoh hsafe hdecl hb hobj
  have Src := hR o m p P him hci hroot hcoh hsafe hdecl hV H.cfns
  refine ⟨P, _, objs, objs', hO, hA, hW, fun symTab₀ Ctx s₀ L habi₀ oracle => ?_⟩
  -- `A` runs under the linker's placement composed with the renaming
  obtain ⟨symTab, hsym⟩ : ∃ t : String → Option UInt64, t = fun s => symTab₀ (symRen s) := ⟨_, rfl⟩
  have hld : A.Loaded symTab s₀.mem ∧ s₀.mem.WxorX := by
    subst hsym; exact ⟨Mod.loaded_ren Mod.x64_renLaws (L.loaded _ L.init).1, (L.loaded _ L.init).2⟩
  have habi : CAbi symTab Ctx (CodeAt A symTab) (cFns p.cExts P) := by subst hsym; exact cAbi_ren H.cSyms habi₀
  -- the backend's start, from the loader's, and the facts of the module's run
  obtain ⟨f, hf, hfe⟩ := H.entrySym
  have hS0 : Start ⟨A, [], []⟩ symTab f.name obj.stack s₀ := by
    subst hsym; exact start_ren H.renInj (hfe ▸ L.start)
  obtain ⟨lo, N, hI, htop⟩ := init16_of_start hld ⟨f, hf, rfl⟩ H.stack H.names hS0
  have Arm := H.arm L.stable hI htop habi
  -- Lin's start: certified, with the root program's entry block and its blocks apart
  obtain ⟨v, hv, -⟩ := H.entry
  have hp : Sel.PotOk P Ct (mainLinC Mod.alignOkMod Mod.cPlatMod.alignErr (Compile.x64K o)
      (Compile.x64C o) mb P A symTab lo N lf oracle s₀) := ⟨by simp [mainLinC, Lin.Prog.init, hv], trivial⟩
  have hroot' : ((cConv Mod.alignOkMod Mod.cPlatMod.alignErr (Compile.x64K o) (Compile.x64C o) mb .main
      lf).start P lo (Sel.ownRun Millipede.X64.linux (cConv Mod.alignOkMod Mod.cPlatMod.alignErr
        (Compile.x64K o) (Compile.x64C o) mb .main lf) P A symTab oracle s₀).oracle s₀.mem.bytes
      (Millipede.X64.rootWord (Compile.x64K o) (Compile.x64C o) P N)).root.size = p.mainData :=
    H.mainData
  have hsep : (mainLinC Mod.alignOkMod Mod.cPlatMod.alignErr (Compile.x64K o) (Compile.x64C o) mb P A
      symTab lo N lf oracle s₀).blocks.Sep := by
    obtain ⟨_, -, -, ⟨-, u, hRu, -, fn, f, a, j, hM⟩, -⟩ := main_beginC Arm.sel (Arm.code _)
      (oracle := oracle) hI
    have hbl : u.blocks = (mainLinC Mod.alignOkMod Mod.cPlatMod.alignErr (Compile.x64K o) (Compile.x64C o)
        mb P A symTab lo N lf oracle s₀).blocks := (RegAlloc.Live.flex P lf).blocks hRu
    rw [← hbl]
    exact NestedList.sep hM.nested.2 (by have := hM.nested.1; omega) (by rw [hbl]; rfl)
  obtain ⟨Inv, I, hI₀, hInvSep⟩ := Src.reach oracle _ hroot' hsep
  -- the machine follows a run of `CStep` from Lin's start
  obtain ⟨run, τ, Q, h0, hstep, hinvs, hQ0, hns, hsp', hτ0, hτm, hrel, htr, hpre, hacc⟩ :=
    cDriveMain Arm H.cfns hI L.init hp I hI₀
  -- the run collapses onto the root program's events
  obtain ⟨oracle', e1, e2, β, hβ0, hβ⟩ :=
    Src.collapse oracle _ run hroot' ⟨h0, hstep⟩ fun i => hInvSep _ (hinvs i)
  intro mach cSyms costModel
  refine ⟨oracle', hns, ⟨fun n => ?_, fun j => ?_⟩, fun n s hn => ?_, fun j => τ (β j),
    by simp [hβ0, hτ0], fun j => ?_⟩
  · obtain ⟨i, hi⟩ := hpre n
    obtain ⟨j, ss, hc, hp⟩ := e1 i
    exact ⟨j, _, ss, hi, hc, hp⟩
  · obtain ⟨i, ss, hp, hc⟩ := e2 j
    exact ⟨τ i, ss, hp, by rw [htr]; exact hc⟩
  · -- the stack condition bounds the stack by the view's bound, within the root program's
    have h : Sel.SpBound (cConv Mod.alignOkMod Mod.cPlatMod.alignErr (Compile.x64K o) (Compile.x64C o) mb
      .main lf) P lo N s := hsp' n s hn
    unfold Sel.SpBound at h
    rw [Sel.Conv.need_main rfl P] at h
    show (s₀.regs.gpr .rsp - s.regs.gpr .rsp).toNat ≤ _
    rw [hI.sp]
    exact Nat.le_trans h H.stackOwn
  · -- the step's instructions are paid by the clock's advance between boundaries of potential `0`
    obtain ⟨hle, hb1, hcol, hclk⟩ := hβ j
    have hQ : ∀ i, (i = 0 ∨ AtBoundary P (run i)) → Q i ≤ 0 := fun i hi => by
      rcases hi with rfl | hi
      · obtain ⟨-, -, hev⟩ := H.entry
        rw [hQ0]
        have hpv : Sel.pot P Ct (mainLinC Mod.alignOkMod Mod.cPlatMod.alignErr (Compile.x64K o)
            (Compile.x64C o) mb P A symTab lo N lf oracle s₀) = v := by
          simp [Sel.pot, mainLinC, Lin.Prog.init, hv, Sel.stackPot]
        rw [hpv]
        obtain ⟨v', hv', hev'⟩ := H.entry
        rw [hv] at hv'; cases hv'
        exact hev'
      · obtain ⟨t, -, ht⟩ := hrel i; exact Int.le_of_eq (orcMain_boundary H ht hi)
    have hb0 : β j = 0 ∨ AtBoundary P (run (β j)) := by
      cases j with
      | zero => exact .inl hβ0
      | succ j => exact .inr (hβ j).2.1
    have hQi := hQ _ hb0
    have hQj : Q (β (j + 1)) = 0 := by
      obtain ⟨t, -, ht⟩ := hrel (β (j + 1)); exact orcMain_boundary H ht hb1
    have hacc' := hacc _ _ hle
    refine ⟨hτm _ _ hle, by rw [htr]; exact hcol, ?_⟩
    dsimp only [mach, costModel] at hclk hacc' ⊢
    omega

end Root

end Millipede.Comp.X64
