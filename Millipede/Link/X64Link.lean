module

public import Millipede.Link.OpenLin
public import Millipede.Object.ModuleSound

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
contract in an image that holds all of their code. The entry module also meets `EntrySound`,
which says that from the loader's start, with its imports meeting their contracts, the machine
runs as the source reactor does. `link_sound` concludes the statement of `compile_sound` for the
image that the linker and the ELF writer make from the modules' objects.

`entrySound_whole` shows that a program compiled as a whole is the case of one module: its
selected code, with no imports, meets `EntrySound`.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-- A function a module imports or exports: its symbol, signature and meaning. -/
structure Export where
  name : String
  sig : Sig
  mean : Meaning

/-- A module: its selected code, its imports and its exports. -/
structure Module where
  asm : Asm.Prog Millipede.X64.arch
  imps : List Export
  exps : List Export

/-- Function `e` sits at its symbol under `σ` and meets its contract in memories that satisfy
`Ctx`. -/
def Holds (σ : String → Option UInt64) (Ctx : Memory → Prop) (e : Export) : Prop :=
  ∃ a, σ e.name = some a ∧ Spec Ctx e.sig a e.mean

/-- Module `M` meets its contract: under every symbol assignment, in every context that some
memory satisfies and that keeps its code loaded through stores, if each import meets its contract
then each export does. -/
def ModuleSound (M : Module) : Prop :=
  ∀ (σ : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx → (∃ m, Ctx m) →
    (∀ m, Ctx m → M.asm.Loaded σ m ∧ m.WxorX) →
    (∀ e ∈ M.imps, Holds σ Ctx e) → ∀ e ∈ M.exps, Holds σ Ctx e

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
make every export meet its contract, in any context that keeps all their code loaded. -/
theorem link_specs {σ : String → Option UInt64} {Ctx : Memory → Prop} (hst : Stable Ctx)
    (hne : ∃ m, Ctx m) :
    ∀ (ms : List Module) (avail : List Export),
      (∀ m, Ctx m → ∀ M ∈ ms, M.asm.Loaded σ m ∧ m.WxorX) → (∀ M ∈ ms, ModuleSound M) →
      Ordered avail ms → (∀ e ∈ avail, Holds σ Ctx e) → ∀ M ∈ ms, ∀ e ∈ M.exps, Holds σ Ctx e
  | [], _, _, _, _, _ => by simp
  | M :: ms, avail, hl, hs, ⟨hi, ho⟩, ha => by
    have hM : ∀ e ∈ M.exps, Holds σ Ctx e :=
      hs M List.mem_cons_self σ Ctx hst hne (fun m h => hl m h M List.mem_cons_self)
        fun e he => ha e (hi e he)
    have ih := link_specs hst hne ms (avail ++ M.exps)
      (fun m h N hN => hl m h N (List.mem_cons_of_mem _ hN))
      (fun N hN => hs N (List.mem_cons_of_mem _ hN)) ho
      fun e he => (List.mem_append.1 he).elim (ha e) (hM e)
    intro N hN
    rcases List.mem_cons.1 hN with rfl | hN
    · exact hM
    · exact ih N hN

/-- A program whose functions and data are among those of `P` is loaded wherever `P` is. -/
theorem loaded_sub {A : Asm.Arch} {P Q : Asm.Prog A} {σ : String → Option UInt64} {m : Memory}
    (h : P.Loaded σ m) (hf : ∀ f ∈ Q.funs, f ∈ P.funs) (hd : ∀ d ∈ Q.data, d ∈ P.data) :
    Q.Loaded σ m :=
  ⟨fun f hq => h.1 f (hf f hq), fun d hq => h.2 d (hd d hq)⟩

/-- The loader's start for the entry module `E` with entry symbol `entry` and a stack of `stack`
bytes: the world is empty, the registers are Linux's at entry, the stack region of words below
the stack top is mapped and zero, and `E`'s zero-initialised regions are in place below it. -/
structure Start (E : Module) (σ : String → Option UInt64) (entry : String) (stack : Nat)
    (s₀ : MState Regs) : Prop where
  world : s₀.world = World.init
  regs : ∃ a, σ entry = some a ∧
    s₀.regs = Millipede.X64.linux.entryRegs a Millipede.X64.linux.stackTop
  region : ∃ lo N, Sel.Region s₀.mem lo N ∧ (∀ k, k < N → Sel.word s₀.mem lo k = 0) ∧
    Sel.wa lo N = Millipede.X64.linux.stackTop ∧ stack ≤ 8 * N ∧
    ∀ b ∈ E.asm.bss, ∀ D, σ b.1 = some D → D.toNat + b.2 ≤ lo
  bss : E.asm.BssAt σ s₀.mem

/-- The entry module `E` runs program `p`: under every symbol assignment and every context that
keeps its code loaded, if its imports meet their contracts, then from every start the machine
never gets stuck, produces the source's events, keeps its stack within the source's bound and
runs each reactor step within the source's bound. -/
def EntrySound (p : Program) (E : Module) (entry : String) (stack : Nat) : Prop :=
  ∀ (σ : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx →
    (∀ m, Ctx m → E.asm.Loaded σ m ∧ m.WxorX) → (∀ e ∈ E.imps, Holds σ Ctx e) →
    ∀ s₀ : MState Regs, Ctx s₀.mem → Start E σ entry stack s₀ → ∀ ω : Oracle,
      let m := Machine.run x64Linux s₀ ω
      m.NeverStuck ∧ TraceEq m.trace (p.events ω) ∧ m.StackWithin (p.stackBytes x64Linux.φ) ∧
        m.StepsWithin (p.events ω) (fun k => p.stepCost k ω x64Linux.κ)

/-- The link theorem on x64 Linux. Modules in link order that each meet their contract, with an
entry module that runs `p`, assembled into objects of one program `P` that holds all their code
and linked into an ELF file, give a file with the conclusion of `compile_sound` for `p`. -/
theorem link_sound {p : Program} {ms : List Module} {E : Module} {P : Asm.Prog Millipede.X64.arch}
    {objs : List Obj} {entry : String} {sz : Nat} {img : Image} {bs : List UInt8}
    (hE : E ∈ ms) (hfuns : ∀ M ∈ ms, ∀ f ∈ M.asm.funs, f ∈ P.funs)
    (hdata : ∀ M ∈ ms, ∀ d ∈ M.asm.data, d ∈ P.data) (hbss : ∀ b ∈ E.asm.bss, b ∈ P.bss)
    (hmain : ∃ f ∈ E.asm.funs, f.name = entry)
    (hA : Asm.ObjectsOf Millipede.X64.asm P objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs)
    (ho : Ordered [] ms) (hs : ∀ M ∈ ms, ModuleSound M) (hent : EntrySound p E entry sz) :
    SoundFor x64Linux p bs := by
  have st := Sel.link_start Millipede.X64.asmLaws hA hk Millipede.X64.linux rfl rfl
    (by show 3 ≤ 12; decide) (by show (0x7ffffffff000 : UInt64).toNat ≤ 2 ^ 47; decide)
  let σ := Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs
  let Ctx : Memory → Prop := fun m => P.Loaded σ m ∧ m.WxorX
  have hst : Stable Ctx := stable_loaded P σ
  have hl : ∀ m, Ctx m → ∀ M ∈ ms, M.asm.Loaded σ m ∧ m.WxorX :=
    fun m h M hM => ⟨loaded_sub h.1 (hfuns M hM) (hdata M hM), h.2⟩
  have hall := link_specs hst ⟨_, st.loaded, st.wx⟩ ms [] hl hs ho (by simp)
  obtain ⟨f, hf, hfn⟩ := hmain
  refine ⟨_, (Elf.x64Linux_laws Millipede.X64.linux).load_write img _ hw, fun ω => ?_⟩
  refine hent σ Ctx hst (hl · · E hE) (fun e he => ?_) _ ⟨st.loaded, st.wx⟩
    ⟨st.world, ⟨img.entry, ?_, rfl⟩,
      ⟨_, _, st.region, st.zero, st.top, st.size, fun b hb => st.below b (hbss b hb)⟩,
      fun b hb => st.bss b (hbss b hb)⟩ ω
  · rcases ho.imp E hE e he with h | ⟨N, hN, h⟩
    · cases h
    · exact hall N hN e h
  · rw [← hfn]; exact st.entry f (hfuns E hE f hf) hfn

/-- A program compiled as a whole is the link of one module. Its selected code, as a module with
no imports, runs the program from every start whose stack holds the selected program's bound. The
hypotheses are those the whole-program compile establishes. -/
theorem entrySound_whole {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog Millipede.X64.arch} {C : Sel.Cert} {entry : String} {sz : Nat}
    (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : Millipede.X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : Millipede.X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.κ P' C = true)
    (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.φ.words k c) ≤ sz) :
    EntrySound p ⟨A, [], []⟩ entry sz := by
  intro σ Ctx _ hld _ s₀ hc ⟨hw, ⟨a, ha, hr⟩, ⟨lo, N, hR, hz, htop, hN, hbelow⟩, hbss⟩ ω
  have hI : Millipede.X64.Init k c P' A σ lo N s₀ :=
    { world := hw, wx := (hld _ hc).2, loaded := (hld _ hc).1, region := hR
      entry := by
        obtain ⟨f, hf, hfn⟩ := hen
        exact ⟨f, hf, by rw [hfn, ha, hr]; rfl⟩
      sp := by rw [hr, ← htop]; rfl
      zero := fun fn hfn x hx => by
        have h1 := Lin.frameBytes_le (Millipede.X64.φ.words k c) P' P'.main
        rw [Millipede.X64.frameBytes_eq hfn] at h1
        have h2 : P'.stackBytes (Millipede.X64.φ.words k c) =
            (Lin.needs (Millipede.X64.φ.words k c) P'.funs).getD P'.main 0 := rfl
        rw [Millipede.X64.load_wa hR (by omega), hz _ (by omega)]
      bound := Nat.le_trans hsz hN
      bss := hbss
      below := hbelow
      regs0 := fun r hr' => by rw [hr]; simp [Millipede.X64.linux, hr'] }
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hm; exact hm.2) (checks_lawful hm) hs
  have hst := Lin.lower_linearize_stackBytes_le x64Linux.φ hl p.memBytes
  obtain ⟨h1, h2, h3, h4⟩ := Millipede.X64.run_of_init hk hl hH L hA hb hI ω
  exact ⟨h1, h2, h3.mono (Nat.le_trans (L.stackBytes _) hst),
    h4.mono fun k => p.stepSteps_le_stepCost ω _ k⟩

/-- The link theorem in the case of one module: the whole program's selected code, linked alone
into an ELF file, gives a file with the conclusion of `compile_sound`. -/
theorem link_sound_one {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog Millipede.X64.arch} {C : Sel.Cert} {objs : List Obj}
    {entry : String} {sz : Nat} {img : Image} {bs : List UInt8}
    (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : Millipede.X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : Millipede.X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.κ P' C = true)
    (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.φ.words k c) ≤ sz)
    (hO : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hlk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs) : SoundFor x64Linux p bs := by
  obtain ⟨f, hf, hfn⟩ := hen
  exact link_sound (ms := [⟨A, [], []⟩]) List.mem_cons_self (by simp) (by simp) (by simp)
    ⟨f, List.mem_of_getElem? hf, hfn⟩ hO hlk hw ⟨by simp, trivial⟩ (by simp [ModuleSound])
    (entrySound_whole hm hl hs hk L hA hb ⟨f, hf, hfn⟩ hsz)

/-! ## The contract of each function of a selected program -/

/-- Frame `f` holds argument word `j` of `vs` in location `k + L[j]`, where `L` lists the
caller-saved locations of the argument registers, as the allocator pins parameters under the
standard convention. -/
def ArgsAt (k : Nat) (vs : List UInt64) (f : Flat.Frame) : Prop :=
  ∀ j (h : j < vs.length), f (k + Compile.x64Args.getD j 0) = vs[j]

/-- What the Lin call of function `g` of `P'` answers: from a frame with the argument words in
their pinned locations, the outcome and the clock with which it returns, with the data region at
`D`. -/
def linAnswers (k : Nat) (D : UInt64) (P' : Lin.Prog) (g : Nat) : Answers :=
  fun ω _ vs h w o clk => ∃ f, ArgsAt k vs f ∧ LinReturns Millipede.X64.κ D P' ω g f h w o clk

/-- The signature under which function `g` of the selected program `P'` is called with `q`
argument words, the last of them the region base, may write the whole data region at `D`, and
executes within `cost`. The data region is a static of the image, so it lies below the stack. -/
def linSig (k c : Nat) (P' : Lin.Prog) (fn : Lin.Fn) (g q : Nat) (D : UInt64) (cost : Cost) : Sig :=
  { args := q, rets := fn.ret.length,
    stack := (Lin.needs (Millipede.X64.φ.words k c) P'.funs).getD g 0, memNeed := 0,
    data := fun _ => [(D, P'.mem)], cost, base := .arg (q - 1), low := [(D, P'.mem)] }

/-- Every location that function `g` of `P'` reads at its entry is the pinned location of one of
the first `q` argument words. -/
def EntryArgs (k : Nat) (P' : Lin.Prog) (g q : Nat) : Prop :=
  ∀ x, RegAlloc.Live.liveIn (RegAlloc.Live.of P') g 0 x = true →
    ∃ j, j < q ∧ x = k + Compile.x64Args.getD j 0

/-- Each function of a program compiled as a whole under the standard convention meets the
contract with the meaning of its Lin code: called from outside the program by the System V call,
with its argument words in the argument locations the allocator pinned, it returns the words, heap
and world of its Lin call, within the Lin call's ticks plus a constant of the function. The
region base is the last argument word, as the compiler passes it today. The signature's bound is
the Lin call's clock plus that constant. The function is called with `q` argument words, and every
location it reads at its entry holds one of them, so the words fix the Lin call's result. The
budget certificate gives the function's entry a potential, and the constant of the bound is that
potential plus the length of the function's entry sequence. -/
def SelectAbi.Statement : Prop :=
  ∀ (p : Program) (fp : Flat.Prog) (k c : Nat) (P' : Lin.Prog) (mb : Sel.Flags)
    (A : Asm.Prog Millipede.X64.arch) (C : Sel.Cert),
    mb.abi = true → Compile.checks p = true → Flat.lower p = .ok fp → p.Safe →
    Millipede.X64.KC k c → Nonempty (RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c) →
    Millipede.X64.select k c P' mb = .ok A →
    Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.κ P' C = true →
    ∀ g fn, P'.funs[g]? = some fn → g ≠ P'.main → fn.ret.length ≤ 2 → (C g 0).isSome = true →
    ∃ cg : Nat,
    ∀ (σ : String → Option UInt64) (D a : UInt64) (q : Nat), σ Sel.memSym = some D →
    σ (Sel.fnSym g) = some a → 0 < q → q ≤ 6 → EntryArgs k P' g q →
      Meets (fun m => A.Loaded σ m ∧ m.WxorX)
        (linSig k c P' fn g q D ((linAnswers k D P' g).cost cg)) a (linAnswers k D P' g) cg

/-- Under `SelectAbi.Statement`, each function of a program compiled as a whole meets the contract
with the meaning of its Lin call wherever that call returns from every entry. -/
theorem SelectAbi.spec (H : SelectAbi.Statement) {p : Program} {fp : Flat.Prog} {k c : Nat}
    {P' : Lin.Prog} {mb : Sel.Flags} {A : Asm.Prog Millipede.X64.arch} {C : Sel.Cert}
    (ha : mb.abi = true) (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : Millipede.X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : Millipede.X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.κ P' C = true)
    {g : Nat} {fn : Lin.Fn} (hg : P'.funs[g]? = some fn) (hmain : g ≠ P'.main)
    (hr : fn.ret.length ≤ 2) (hC : (C g 0).isSome = true) : ∃ cg : Nat,
    ∀ (σ : String → Option UInt64) (D a : UInt64) (q : Nat), σ Sel.memSym = some D →
    σ (Sel.fnSym g) = some a → 0 < q → q ≤ 6 → EntryArgs k P' g q →
    (linAnswers k D P' g).Total (fun m => A.Loaded σ m ∧ m.WxorX)
      (linSig k c P' fn g q D ((linAnswers k D P' g).cost cg)) a →
    Spec (fun m => A.Loaded σ m ∧ m.WxorX) (linSig k c P' fn g q D ((linAnswers k D P' g).cost cg))
      a (linAnswers k D P' g).mean := by
  obtain ⟨cg, hcg⟩ := H p fp k c P' mb A C ha hm hl hs hk ⟨L⟩ hA hb g fn hg hmain hr hC
  exact ⟨cg, fun σ D a q hD ha' hq hq' he ht => (hcg σ D a q hD ha' hq hq' he).spec rfl ht⟩


end Millipede.Comp.X64
