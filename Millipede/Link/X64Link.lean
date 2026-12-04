module

public import Millipede.Link.OpenLin
public import Millipede.Object.ModuleSplit
public import Millipede.Object.ModuleLink
public import Millipede.Object.PruneSel
public import Millipede.Top.Sound
public import Millipede.Target.X64.AbiFoot

@[expose] public section

/-!
# Linking modules that meet the x64 contract

A module is a selected assembly program together with the functions it imports and the functions
it exports, each named and given a signature and a meaning. `ModuleSound M` says that wherever
the module's code is loaded and whatever else memory holds, its exports meet their contracts as
soon as its imports meet theirs. The symbol assignment is arbitrary, so the statement covers every
placement that the linker's relocations describe.

Modules are linked in an order in which every import is exported by a module before it.
`link_specs` shows by induction over that order that every export of every module then meets its
contract at every address the image gives its symbol, in an image that holds the code of every
function whose symbol it defines. The entry module also meets `EntrySound`,
which says that from the loader's start, with its imports meeting their contracts, the machine
runs as the source reactor does. `link_sound` concludes the statement of `compile_sound` for the
image that the linker and the ELF writer make from the modules' objects.

`entrySound_whole` shows that a program compiled as a whole is the case of one module: its
selected code, with no imports, meets `EntrySound`.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-- A memory property survives narrowing write permission to any set of addresses. The context
of a linked image, which asks that the code be loaded and that no page be both writable and
executable, has this property, because narrowing keeps every byte and every read and execute
permission and only takes write permission away. -/
def Restricts (Ctx : Memory → Prop) : Prop := ∀ m W, Ctx m → Ctx (m.restrict W)

/-- The context of a linked image survives narrowing write permission. -/
theorem restricts_loaded (P : Asm.Prog Millipede.X64.arch) (symTab : String → Option UInt64) :
    Restricts fun m => P.Loaded symTab m ∧ m.WxorX := by
  intro m W ⟨hL, hwx⟩
  have hn := Memory.restrict_narrow m W
  refine ⟨⟨fun f hf => ?_, fun d hd => ?_⟩, Memory.restrict_wx hwx W⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := hL.1 f hf a ha
    exact ⟨bs, h2, hn.codeAt a bs h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hL.2 d hd
    refine ⟨a, h1, by rw [hn.read]; exact h2, fun i hi => ?_⟩
    simp only [Memory.restrict_writable, h3 i hi, Bool.false_and]

/-- A function a module imports or exports: its symbol, signature and meaning, and the part of its
bound that a caller's budget pays instead of the caller's clock. -/
structure Export where
  name : String
  sig : Sig
  mean : Meaning
  /-- the instructions of the bound beyond the callee's own clock: a compiled function's entry
  sequence, its save stores, the potential its entry certifies and the moves of its returned
  words, which the potential that the callee's signature records pays in its caller's budget -/
  over : Nat := 0

/-- A module: its selected code, its imports and its exports. -/
structure Module where
  asm : Asm.Prog Millipede.X64.arch
  imps : List Export
  exps : List Export

/-- Function `e` meets its contract in memories that satisfy `Ctx` at the address that `symTab`
gives its symbol, when it gives one. A link that leaves a function out gives its symbol no
address, so the function holds there vacuously and no code calls it. -/
def Holds (symTab : String → Option UInt64) (Ctx : Memory → Prop) (e : Export) : Prop :=
  ∀ a, symTab e.name = some a → Spec Ctx e.sig a e.mean

/-- Module `M` meets its contract: under every symbol assignment, in every context that some
memory satisfies, that keeps its code loaded through stores and that survives narrowing write
permission, if each import meets its contract then each export does. The last condition lets the
proof of a module run its code in a memory writable only where the code may store, which shows
that the code leaves every other byte as it was. -/
def ModuleSound (M : Module) : Prop :=
  ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx → Restricts Ctx → (∃ m, Ctx m) →
    (∀ m, Ctx m → M.asm.Loaded symTab m ∧ m.WxorX) →
    (∀ e ∈ M.imps, Holds symTab Ctx e) → ∀ e ∈ M.exps, Holds symTab Ctx e

/-- The modules are in link order after the functions `avail`: every import of a module is among
`avail` or exported by a module before it. -/
def Ordered : List Export → List Module → Prop
  | _, [] => True
  | avail, M :: ms => (∀ e ∈ M.imps, e ∈ avail) ∧ Ordered (avail ++ M.exps) ms

/-- In link order, every import of a module is among `avail` or exported by a module of the
list. -/
theorem Ordered.imp : ∀ {avail : List Export} {ms : List Module}, Ordered avail ms →
    ∀ M ∈ ms, ∀ e ∈ M.imps, e ∈ avail ∨ ∃ N ∈ ms, e ∈ N.exps
  | _, [], _, _, h, _, _ => by cases h
  | avail, M :: ms, ⟨hi, ho⟩, N, hN, e, he => by
    rcases List.mem_cons.1 hN with rfl | hN
    · exact .inl (hi e he)
    · rcases Ordered.imp ho N hN e he with h | ⟨N', hN', h⟩
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr ⟨M, List.mem_cons_self, h⟩
      · exact .inr ⟨N', List.mem_cons_of_mem _ hN', h⟩

/-- Linked in order after functions that meet their contracts, modules that each meet theirs
make every export meet its contract, in any context that keeps their code loaded at the symbols it assigns. -/
theorem link_specs {symTab : String → Option UInt64} {Ctx : Memory → Prop} (hst : Stable Ctx)
    (hre : Restricts Ctx) (hne : ∃ m, Ctx m) :
    ∀ (ms : List Module) (avail : List Export),
      (∀ m, Ctx m → ∀ M ∈ ms, M.asm.Loaded symTab m ∧ m.WxorX) → (∀ M ∈ ms, ModuleSound M) →
      Ordered avail ms → (∀ e ∈ avail, Holds symTab Ctx e) → ∀ M ∈ ms, ∀ e ∈ M.exps, Holds symTab Ctx e
  | [], _, _, _, _, _ => by simp
  | M :: ms, avail, hl, hs, ⟨hi, ho⟩, ha => by
    have hM : ∀ e ∈ M.exps, Holds symTab Ctx e :=
      hs M List.mem_cons_self symTab Ctx hst hre hne (fun m h => hl m h M List.mem_cons_self)
        fun e he => ha e (hi e he)
    have ih := link_specs hst hre hne ms (avail ++ M.exps)
      (fun m h N hN => hl m h N (List.mem_cons_of_mem _ hN))
      (fun N hN => hs N (List.mem_cons_of_mem _ hN)) ho
      fun e he => (List.mem_append.1 he).elim (ha e) (hM e)
    intro N hN
    rcases List.mem_cons.1 hN with rfl | hN
    · exact hM
    · exact ih N hN

/-- A program is loaded wherever `P` is when each of its functions whose symbol `symTab` assigns is
a function of `P` and its data are among those of `P`. A function whose symbol has no address
needs no code. -/
theorem loaded_sub {A : Asm.Arch} {P Q : Asm.Prog A} {symTab : String → Option UInt64} {m : Memory}
    (h : P.Loaded symTab m) (hf : ∀ f ∈ Q.funs, ∀ a, symTab f.name = some a → f ∈ P.funs)
    (hd : ∀ d ∈ Q.data, d ∈ P.data) : Q.Loaded symTab m :=
  ⟨fun f hq a ha => h.1 f (hf f hq a ha) a ha, fun d hq => h.2 d (hd d hq)⟩

/-- The loader's start for the entry module `E` with entry symbol `entry` and a stack of `stack`
bytes: the world is empty, the registers are Linux's at entry, the stack region of words below
the stack top is mapped and zero, and `E`'s zero-initialised regions are in place below it. -/
structure Start (E : Module) (symTab : String → Option UInt64) (entry : String) (stack : Nat)
    (s₀ : MState Regs) : Prop where
  world : s₀.world = World.init
  regs : ∃ a, symTab entry = some a ∧
    s₀.regs = Millipede.X64.linux.entryRegs a Millipede.X64.linux.stackTop
  region : ∃ lo N, Sel.Region s₀.mem lo N ∧ (∀ k, k < N → Sel.word s₀.mem lo k = 0) ∧
    Sel.wa lo N = Millipede.X64.linux.stackTop ∧ stack ≤ 8 * N ∧
    ∀ b ∈ E.asm.bss, ∀ D, symTab b.1 = some D → D.toNat + b.2 ≤ lo
  bss : E.asm.BssAt symTab s₀.mem
  /-- two functions of `E` with different names and code of positive size lie at different
  addresses -/
  distinct : ∀ f ∈ E.asm.funs, ∀ g ∈ E.asm.funs, f.name ≠ g.name →
    0 < Asm.seqSize Millipede.X64.arch f.code → 0 < Asm.seqSize Millipede.X64.arch g.code →
    ∀ a b, symTab f.name = some a → symTab g.name = some b → a ≠ b

/-- The entry module `E` runs program `p`: under every symbol assignment and every context that keeps
its code loaded, if its imports meet their contracts, then from every start the machine never gets
stuck, produces the source's events, keeps its stack within the source's bound and runs each reactor
step within the source's bound. -/
def EntrySound (p : Program) (E : Module) (entry : String) (stack : Nat) : Prop :=
  ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx →
    (∀ m, Ctx m → E.asm.Loaded symTab m ∧ m.WxorX) → (∀ e ∈ E.imps, Holds symTab Ctx e) →
    ∀ s₀ : MState Regs, Ctx s₀.mem → Start E symTab entry stack s₀ → ∀ oracle : Oracle,
      let m := Machine.run x64Linux s₀ oracle
      m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (p.stackOwn x64Linux.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle x64Linux.costModel)

/-- The symbol assignment of the link of `objs` with entry `entry` and stack `sz`. -/
abbrev linkSyms (objs : List Obj) (entry : String) (sz : Nat) : String → Option UInt64 :=
  Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs

/-- The link theorem on x64 Linux from the imports of the entry module. An entry module `E` that
runs `p`, whose functions that the link defines and whose data are those of program `P`, assembled
with the other modules into the objects of `P` and linked into an ELF file, gives a file with the
conclusion of `compile_sound` for `p`, when each import of `E` meets its contract at the link's
symbols in the memories that hold `P` loaded. The link places `E`'s functions at distinct
addresses, and its start state is a `Start` of `E`. -/
theorem link_sound_of_imps {p : Program} {E : Module} {P : Asm.Prog Millipede.X64.arch}
    {objs : List Obj} {entry : String} {sz : Nat} {img : Image} {bs : List UInt8}
    (hfuns : ∀ f ∈ E.asm.funs, ∀ a, linkSyms objs entry sz f.name = some a → f ∈ P.funs)
    (hdata : ∀ d ∈ E.asm.data, d ∈ P.data) (hbss : ∀ b ∈ E.asm.bss, b ∈ P.bss)
    (hmain : ∃ f ∈ P.funs, f.name = entry)
    (hA : Asm.ObjectsOf Millipede.X64.asm P objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs) (hent : EntrySound p E entry sz)
    (himps : ∀ e ∈ E.imps, Holds (linkSyms objs entry sz)
      (fun m => P.Loaded (linkSyms objs entry sz) m ∧ m.WxorX) e) :
    SoundFor x64Linux p bs := by
  have st := Sel.link_start Millipede.X64.asmLaws hA hk Millipede.X64.linux rfl rfl
    (by show 3 ≤ 12; decide) (by show (0x7ffffffff000 : UInt64).toNat ≤ 2 ^ 47; decide)
  let symTab := linkSyms objs entry sz
  let Ctx : Memory → Prop := fun m => P.Loaded symTab m ∧ m.WxorX
  obtain ⟨f, hf, hfn⟩ := hmain
  refine ⟨_, (Elf.x64Linux_laws Millipede.X64.linux).load_write img _ hw, fun oracle => ?_⟩
  refine hent symTab Ctx (stable_loaded P symTab)
    (fun m h => ⟨loaded_sub h.1 hfuns hdata, h.2⟩) himps _ ⟨st.loaded, st.wx⟩
    ⟨st.world, ⟨img.entry, ?_, rfl⟩,
      ⟨_, _, st.region, st.zero, st.top, st.size, fun b hb => st.below b (hbss b hb)⟩,
      fun b hb => st.bss b (hbss b hb),
      fun f hf g hg hne hfs hgs a b ha hb => Asm.link_fn_addr_ne Millipede.X64.asmLaws hA hk
        (hfuns f hf a ha) (hfuns g hg b hb) hne hfs hgs ha hb⟩ oracle
  rw [← hfn]; exact st.entry f hf hfn

/-- The link theorem on x64 Linux. Modules in link order that each meet their contract, with an
entry module that runs `p`, assembled into objects of one program `P` and linked into an ELF file, give a file with the
conclusion of `compile_sound` for `p`. `P` holds the entry function, every function of a module
whose symbol the link defines and all the modules' data, so the link may leave out the functions
that no code calls. The modules' contracts give each import of the entry module its contract
(`link_specs`), and `link_sound_of_imps` gives the rest. -/
theorem link_sound {p : Program} {ms : List Module} {E : Module} {P : Asm.Prog Millipede.X64.arch}
    {objs : List Obj} {entry : String} {sz : Nat} {img : Image} {bs : List UInt8}
    (hE : E ∈ ms)
    (hfuns : ∀ M ∈ ms, ∀ f ∈ M.asm.funs, ∀ a, linkSyms objs entry sz f.name = some a → f ∈ P.funs)
    (hdata : ∀ M ∈ ms, ∀ d ∈ M.asm.data, d ∈ P.data) (hbss : ∀ b ∈ E.asm.bss, b ∈ P.bss)
    (hmain : ∃ f ∈ P.funs, f.name = entry)
    (hA : Asm.ObjectsOf Millipede.X64.asm P objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs)
    (ho : Ordered [] ms) (hs : ∀ M ∈ ms, ModuleSound M) (hent : EntrySound p E entry sz) :
    SoundFor x64Linux p bs := by
  have st := Sel.link_start Millipede.X64.asmLaws hA hk Millipede.X64.linux rfl rfl
    (by show 3 ≤ 12; decide) (by show (0x7ffffffff000 : UInt64).toNat ≤ 2 ^ 47; decide)
  let symTab := linkSyms objs entry sz
  let Ctx : Memory → Prop := fun m => P.Loaded symTab m ∧ m.WxorX
  have hl : ∀ m, Ctx m → ∀ M ∈ ms, M.asm.Loaded symTab m ∧ m.WxorX :=
    fun m h M hM => ⟨loaded_sub h.1 (hfuns M hM) (hdata M hM), h.2⟩
  have hall := link_specs (stable_loaded P symTab) (restricts_loaded P symTab) ⟨_, st.loaded, st.wx⟩
    ms [] hl hs ho (by simp)
  refine link_sound_of_imps (hfuns E hE) (hdata E hE) hbss hmain hA hk hw hent fun e he => ?_
  rcases ho.imp E hE e he with h | ⟨N, hN, h⟩
  · cases h
  · exact hall N hN e h

/-- The loader's start of a module whose code is the selected program `A` of `P'` is an `Init` state
of the backend, when the entry symbol names `A`'s function of `P'`'s entry, the stack holds
`P'`'s bound and `P'`'s own functions have distinct names in `A`. -/
theorem init_of_start {k c : Nat} {P' : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {imps exps : List Export} {symTab : String → Option UInt64} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (hld : A.Loaded symTab s₀.mem ∧ s₀.mem.WxorX)
    (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz)
    (hnd : ((A.funs.take P'.funs.length).map (·.name)).Nodup)
    (hS : Start ⟨A, imps, exps⟩ symTab entry sz s₀) :
    ∃ lo N, Millipede.X64.Init k c P' A symTab lo N s₀ := by
  obtain ⟨hw, ⟨a, ha, hr⟩, ⟨lo, N, hR, hz, htop, hN, -⟩, -, hdist⟩ := hS
  -- two own functions at different indices have different names, by `hnd`
  have hname : ∀ i j (f g : Asm.Fn Millipede.X64.arch), i < P'.funs.length → j < P'.funs.length →
      i ≠ j → A.funs[i]? = some f → A.funs[j]? = some g → f.name ≠ g.name := by
    intro i j f g hi hj hij hf hg he
    have h1 : ((A.funs.take P'.funs.length).map (·.name))[i]? = some f.name := by
      simp [hi, hf]
    have h2 : ((A.funs.take P'.funs.length).map (·.name))[j]? = some g.name := by
      simp [hj, hg]
    rw [he, ← h2] at h1
    exact hij (by grind)
  exact ⟨lo, N,
    { world := hw, wx := hld.2, loaded := hld.1, region := hR
      entry := by
        obtain ⟨f, hf, hfn⟩ := hen
        exact ⟨f, hf, by rw [hfn, ha, hr]; rfl⟩
      sp := by rw [hr, ← htop]; rfl
      zero := fun fn hfn x hx hxa => by
        -- the frame of `main` holds its slot words and fits in the stack region
        rcases Millipede.X64.abiW_cases k c fn with ⟨h0, -⟩ | ⟨hlo, hhi⟩
        · omega
        have h1 := Lin.frameBytes_le (Millipede.X64.frameModel.words k c) P' P'.main
        rw [Millipede.X64.frameBytes_eq hfn] at h1
        have h2 : P'.stackBytes (Millipede.X64.frameModel.words k c) =
            (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD P'.main 0 := rfl
        have hroom : Millipede.X64.abiW k c fn ≤ N := by omega
        rw [Millipede.X64.load_wa hR (by omega), hz _ (by omega)]
      bound := Nat.le_trans hsz hN
      regs0 := fun r hr' => by rw [hr]; simp [Millipede.X64.linux, hr']
      distinct := fun i j f g a b hi hj hij hf hg hfs hgs hfa hgb =>
        hdist f (List.mem_of_getElem? hf) g (List.mem_of_getElem? hg) (hname i j f g hi hj hij hf hg)
          hfs hgs a b hfa hgb }⟩

/-- A program compiled as a whole is the link of one module. Its selected code, as a module with
no imports, runs the program from every start whose stack holds the selected program's bound. The
hypotheses are those the whole-program compile establishes. -/
theorem entrySound_whole {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog Millipede.X64.arch} {C : Sel.Cert} {entry : String} {sz : Nat}
    (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : Millipede.X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c)
    (hA : Millipede.X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.costModel P' C = true)
    (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz) :
    EntrySound p ⟨A, [], []⟩ entry sz := by
  intro symTab Ctx _ hld _ s₀ hc hS oracle
  obtain ⟨lo, N, hI⟩ := init_of_start (k := k) (c := c) (hld _ hc) hen hsz
    (by simpa using Mod.ownNames_nodup hA) hS
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hm; exact hm.2) (checks_lawful hm) hs
  have hst := Lin.lower_linearize_stackOwn x64Linux.frameModel hl
  obtain ⟨h1, h2, h3, h4⟩ := Millipede.X64.run_of_init hk hl hH L hA hb hI oracle
  exact ⟨h1, h2, h3.mono (Nat.le_trans (L.stackBytes _) hst),
    h4.mono fun k => p.stepSteps_le_stepCost oracle _ k⟩

/-- The link theorem in the case of one module: the whole program's selected code, linked alone
into an ELF file, gives a file with the conclusion of `compile_sound`. -/
theorem link_sound_one {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog Millipede.X64.arch} {C : Sel.Cert} {objs : List Obj}
    {entry : String} {sz : Nat} {img : Image} {bs : List UInt8}
    (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : Millipede.X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c)
    (hA : Millipede.X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.costModel P' C = true)
    (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz)
    (hO : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hlk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs) : SoundFor x64Linux p bs := by
  obtain ⟨f, hf, hfn⟩ := hen
  exact link_sound (ms := [⟨A, [], []⟩]) List.mem_cons_self (by simp only [List.mem_singleton]; rintro _ rfl f hf _ _; exact hf) (by simp) (by simp)
    ⟨f, List.mem_of_getElem? hf, hfn⟩ hO hlk hw ⟨by simp, trivial⟩
    (by simp [ModuleSound]) (entrySound_whole hm hl hs hk L hA hb ⟨f, hf, hfn⟩ hsz)

/-! ## The contract of each function of a selected program -/

/-- Frame `f` holds argument word `j` of `vs` in location `k + L[j]`, where `L` lists the
caller-saved locations of the argument registers, as the allocator pins parameters under the
standard convention. -/
def ArgsAt (k : Nat) (vs : List UInt64) (f : Flat.Frame) : Prop :=
  ∀ j (h : j < vs.length), f (k + Compile.x64Args.getD j 0) = vs[j]

/-- The start of a run from heap `h` whose stack oracle is `so` and whose root block is `root`. -/
def rootStart (h : Flat.Heap) (so : StackOracle) (root : Millipede.Block) : Millipede.Start := ⟨so, h, root⟩

/-- Every state of the Lin run of `P` from `s₀` keeps its blocks apart. A start whose run does so
is a placement of the blocks that a caller's stack can give, and the lowering promises nothing of
any other. -/
def LinApart (costModel : CostModel) (P : Lin.Prog) (oracle : Oracle) (s₀ : Lin.State) : Prop :=
  ∀ n s, (Lin.sem costModel P).run oracle s₀ n = some s → s.blocks.Sep

/-- What the Lin call of function `g` of `P'` answers: from a frame with the argument words in
their pinned locations, the outcome and the clock with which it returns from every placement of
its blocks. A placement is a stack oracle and a root block of `g`'s own data size from which the
run keeps its blocks apart, and the machine's own placement is one of them. The outcome's bytes
are those at entry, because the function writes only its stack. -/
def linAnswers (k : Nat) (P' : Lin.Prog) (g : Nat) : Answers :=
  fun oracle vs h w o clk => ∃ f, ArgsAt k vs f ∧
    ∀ (so : StackOracle) (root : Millipede.Block), root.size = (Sel.calleeFn P' g).data →
      LinApart Millipede.X64.costModel P' oracle (linEntry g f h w (Blocks.start (rootStart h so root))) →
      ∃ o', LinReturns Millipede.X64.costModel P' oracle g f h w (Blocks.start (rootStart h so root)) o' clk ∧
        o = o'.keep [] h

/-- The signature under which function `g` of the selected program `P'` is called with `q`
argument words, writes no memory outside its stack and executes within `cost`. -/
def linSig (k c : Nat) (P' : Lin.Prog) (fn : Lin.Fn) (g q : Nat) (cost : Cost) : Sig :=
  { args := q, rets := fn.ret.length,
    stack := (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD g 0,
    data := fun _ => [], cost }

/-- Every location that function `g` of `P'` reads at its entry is the pinned location of one of
the first `q` argument words. -/
def EntryArgs (k : Nat) (P' : Lin.Prog) (g q : Nat) : Prop :=
  ∀ x, RegAlloc.Live.liveIn (RegAlloc.Live.of P') g 0 x = true →
    ∃ j, j < q ∧ x = k + Compile.x64Args.getD j 0

/-- Each function of a program compiled as a whole meets the contract with the meaning of its Lin
code: called from outside the program by the System V call, with its argument words in the
argument locations the allocator pinned, it returns the words and world of its Lin call from every
placement of its blocks, within the Lin call's ticks plus a constant of the function, and leaves
every byte outside its stack as it was. The function is called with `q` argument words, and every
location it reads at its entry holds one of them, so the words fix the Lin call's result. The
budget certificate gives the function's entry a potential, and the constant of the bound is that
potential plus the length of the function's entry sequence. The symbol assignment puts the
program's own functions with code at distinct addresses, as a link does. -/
def SelectAbi.Statement : Prop :=
  ∀ (p : Program) (fp : Flat.Prog) (k c : Nat) (P' : Lin.Prog) (mb : Sel.Flags)
    (A : Asm.Prog Millipede.X64.arch) (C : Sel.Cert),
    Compile.checks p = true → Flat.lower p = .ok fp → p.Safe →
    Millipede.X64.KC k c → Nonempty (RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c) →
    Millipede.X64.select k c P' mb = .ok A →
    Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.costModel P' C = true →
    ∀ g fn, P'.funs[g]? = some fn → g ≠ P'.main → fn.ret.length ≤ 2 → (C g 0).isSome = true →
    ∃ cg : Nat,
    ∀ (symTab : String → Option UInt64) (a : UInt64) (q : Nat), Sel.OwnDistinct P' A symTab →
      symTab (Sel.fnSym g) = some a → 0 < q →
      q ≤ 6 → EntryArgs k P' g q →
      Meets (fun m => A.Loaded symTab m ∧ m.WxorX)
        (linSig k c P' fn g q ((linAnswers k P' g).cost cg)) a (linAnswers k P' g) cg

end Millipede.Comp.X64
