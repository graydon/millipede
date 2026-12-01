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

/-- The entry module `E` runs program `p` with its data region at `D`: under every symbol assignment
that places the region's symbol at `D`, when it places it at all, and every context that keeps its
code loaded, if its imports meet their contracts, then from every start the machine never gets
stuck, produces the source's events, keeps its stack within the source's bound and runs each reactor
step within the source's bound. The imports' contracts may name the region, which is why `D` is
fixed. -/
def EntrySound (p : Program) (E : Module) (entry : String) (stack : Nat) (D : UInt64) : Prop :=
  ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop), (∀ a, symTab Sel.memSym = some a → a = D) →
    Stable Ctx →
    (∀ m, Ctx m → E.asm.Loaded symTab m ∧ m.WxorX) → (∀ e ∈ E.imps, Holds symTab Ctx e) →
    ∀ s₀ : MState Regs, Ctx s₀.mem → Start E symTab entry stack s₀ → ∀ oracle : Oracle,
      let m := Machine.run x64Linux s₀ oracle
      m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (p.stackBytes x64Linux.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle x64Linux.costModel)

/-- A zero-initialised region of a linked program, at the address the linker gives its symbol,
ends inside the address space, because the linker places it below the stack. -/
theorem link_bss_fits {P : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String}
    {sz : Nat} {img : Image} (hA : Asm.ObjectsOf Millipede.X64.asm P objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img) {b : String × Nat}
    (hb : b ∈ P.bss) {D : UInt64}
    (hD : Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs b.1 = some D) :
    D.toNat + b.2 < 2 ^ 64 := by
  have st := Sel.link_start Millipede.X64.asmLaws hA hk Millipede.X64.linux rfl rfl
    (by show 3 ≤ 12; decide) (by show (0x7ffffffff000 : UInt64).toNat ≤ 2 ^ 47; decide)
  have h1 := st.below b hb D hD
  have h2 := st.region.top
  omega

/-- The link theorem on x64 Linux. Modules in link order that each meet their contract, with an
entry module that runs `p` with its data region where the linker places the region's symbol,
assembled into objects of one program `P` and linked into an ELF file, give a file with the
conclusion of `compile_sound` for `p`. `P` holds the entry function, every function of a module
whose symbol the link defines and all the modules' data, so the link may leave out the functions
that no code calls. -/
theorem link_sound {p : Program} {ms : List Module} {E : Module} {P : Asm.Prog Millipede.X64.arch}
    {objs : List Obj} {entry : String} {sz : Nat} {img : Image} {bs : List UInt8} {D : UInt64}
    (hE : E ∈ ms)
    (hfuns : ∀ M ∈ ms, ∀ f ∈ M.asm.funs, ∀ a,
      Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs f.name = some a → f ∈ P.funs)
    (hdata : ∀ M ∈ ms, ∀ d ∈ M.asm.data, d ∈ P.data) (hbss : ∀ b ∈ E.asm.bss, b ∈ P.bss)
    (hmain : ∃ f ∈ P.funs, f.name = entry)
    (hA : Asm.ObjectsOf Millipede.X64.asm P objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs)
    (hD : ∀ a, Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs Sel.memSym = some a →
      a = D)
    (ho : Ordered [] ms) (hs : ∀ M ∈ ms, ModuleSound M) (hent : EntrySound p E entry sz D) :
    SoundFor x64Linux p bs := by
  have st := Sel.link_start Millipede.X64.asmLaws hA hk Millipede.X64.linux rfl rfl
    (by show 3 ≤ 12; decide) (by show (0x7ffffffff000 : UInt64).toNat ≤ 2 ^ 47; decide)
  let symTab := Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs
  let Ctx : Memory → Prop := fun m => P.Loaded symTab m ∧ m.WxorX
  have hst : Stable Ctx := stable_loaded P symTab
  have hl : ∀ m, Ctx m → ∀ M ∈ ms, M.asm.Loaded symTab m ∧ m.WxorX :=
    fun m h M hM => ⟨loaded_sub h.1 (hfuns M hM) (hdata M hM), h.2⟩
  have hall := link_specs hst (restricts_loaded P symTab) ⟨_, st.loaded, st.wx⟩ ms [] hl hs ho (by simp)
  obtain ⟨f, hf, hfn⟩ := hmain
  refine ⟨_, (Elf.x64Linux_laws Millipede.X64.linux).load_write img _ hw, fun oracle => ?_⟩
  refine hent symTab Ctx hD hst (hl · · E hE) (fun e he => ?_) _ ⟨st.loaded, st.wx⟩
    ⟨st.world, ⟨img.entry, ?_, rfl⟩,
      ⟨_, _, st.region, st.zero, st.top, st.size, fun b hb => st.below b (hbss b hb)⟩,
      fun b hb => st.bss b (hbss b hb)⟩ oracle
  · rcases ho.imp E hE e he with h | ⟨N, hN, h⟩
    · cases h
    · exact hall N hN e h
  · rw [← hfn]; exact st.entry f hf hfn

/-- The loader's start of a module whose code is the selected program `A` of `P'` is an `Init` state
of the backend, when the entry symbol names `A`'s function of `P'`'s entry and the stack holds
`P'`'s bound. -/
theorem init_of_start {k c : Nat} {P' : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {imps exps : List Export} {symTab : String → Option UInt64} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (hld : A.Loaded symTab s₀.mem ∧ s₀.mem.WxorX)
    (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz)
    (hS : Start ⟨A, imps, exps⟩ symTab entry sz s₀) :
    ∃ lo N, Millipede.X64.Init k c P' A symTab lo N s₀ := by
  obtain ⟨hw, ⟨a, ha, hr⟩, ⟨lo, N, hR, hz, htop, hN, hbelow⟩, hbss⟩ := hS
  exact ⟨lo, N,
    { world := hw, wx := hld.2, loaded := hld.1, region := hR
      entry := by
        obtain ⟨f, hf, hfn⟩ := hen
        exact ⟨f, hf, by rw [hfn, ha, hr]; rfl⟩
      sp := by rw [hr, ← htop]; rfl
      zero := fun fn hfn x hx => by
        have h1 := Lin.frameBytes_le (Millipede.X64.frameModel.words k c) P' P'.main
        rw [Millipede.X64.frameBytes_eq hfn] at h1
        have h2 : P'.stackBytes (Millipede.X64.frameModel.words k c) =
            (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD P'.main 0 := rfl
        rw [Millipede.X64.load_wa hR (by omega), hz _ (by omega)]
      bound := Nat.le_trans hsz hN
      bss := hbss
      below := hbelow
      regs0 := fun r hr' => by rw [hr]; simp [Millipede.X64.linux, hr'] }⟩

/-- A program compiled as a whole is the link of one module. Its selected code, as a module with
no imports, runs the program from every start whose stack holds the selected program's bound. The
hypotheses are those the whole-program compile establishes. -/
theorem entrySound_whole {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog Millipede.X64.arch} {C : Sel.Cert} {entry : String} {sz : Nat}
    (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : Millipede.X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : Millipede.X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.costModel P' C = true)
    (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz) (D : UInt64) :
    EntrySound p ⟨A, [], []⟩ entry sz D := by
  intro symTab Ctx _ _ hld _ s₀ hc hS oracle
  obtain ⟨lo, N, hI⟩ := init_of_start (k := k) (c := c) (hld _ hc) hen hsz hS
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hm; exact hm.2) (checks_lawful hm) hs
  have hst := Lin.lower_linearize_stackBytes_le x64Linux.frameModel hl p.memBytes
  obtain ⟨h1, h2, h3, h4⟩ := Millipede.X64.run_of_init hk hl hH L hA hb hI oracle
  exact ⟨h1, h2, h3.mono (Nat.le_trans (L.stackBytes _) hst),
    h4.mono fun k => p.stepSteps_le_stepCost oracle _ k⟩

/-- The link theorem in the case of one module: the whole program's selected code, linked alone
into an ELF file, gives a file with the conclusion of `compile_sound`. -/
theorem link_sound_one {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    {mb : Sel.Flags} {A : Asm.Prog Millipede.X64.arch} {C : Sel.Cert} {objs : List Obj}
    {entry : String} {sz : Nat} {img : Image} {bs : List UInt8}
    (hm : Compile.checks p = true) (hl : Flat.lower p = .ok fp) (hs : p.Safe)
    (hk : Millipede.X64.KC k c) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) P' k c)
    (hA : Millipede.X64.select k c P' mb = .ok A)
    (hb : Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.costModel P' C = true)
    (hen : ∃ f, A.funs[P'.main]? = some f ∧ f.name = entry)
    (hsz : P'.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz)
    (hO : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hlk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs) : SoundFor x64Linux p bs := by
  obtain ⟨f, hf, hfn⟩ := hen
  exact link_sound (ms := [⟨A, [], []⟩]) List.mem_cons_self (by simp only [List.mem_singleton]; rintro _ rfl f hf _ _; exact hf) (by simp) (by simp)
    ⟨f, List.mem_of_getElem? hf, hfn⟩ hO hlk hw (D := (Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs Sel.memSym).getD 0)
    (fun a h => by rw [h]; rfl) ⟨by simp, trivial⟩
    (by simp [ModuleSound]) (entrySound_whole hm hl hs hk L hA hb ⟨f, hf, hfn⟩ hsz _)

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
  fun oracle _ vs h w o clk => ∃ f, ArgsAt k vs f ∧ LinReturns Millipede.X64.costModel D P' oracle g f h w o clk

/-- The signature under which function `g` of the selected program `P'` is called with `q`
argument words, the last of them the region base, may write the whole data region at `D`, and
executes within `cost`. The data region is a static of the image, so it lies below the stack. -/
def linSig (k c : Nat) (P' : Lin.Prog) (fn : Lin.Fn) (g q : Nat) (D : UInt64) (cost : Cost) : Sig :=
  { args := q, rets := fn.ret.length,
    stack := (Lin.needs (Millipede.X64.frameModel.words k c) P'.funs).getD g 0, memNeed := 0,
    data := fun _ => [(D, P'.mem)], cost, base := .arg (q - 1), low := fun _ => [(D, P'.mem)] }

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
    Sel.budgetOk (Millipede.X64.counts k c mb (RegAlloc.Live.of P')) Millipede.X64.costModel P' C = true →
    ∀ g fn, P'.funs[g]? = some fn → g ≠ P'.main → fn.ret.length ≤ 2 → (C g 0).isSome = true →
    ∃ cg : Nat,
    ∀ (symTab : String → Option UInt64) (D a : UInt64) (q : Nat), symTab Sel.memSym = some D →
    symTab (Sel.fnSym g) = some a → 0 < q → q ≤ 6 → EntryArgs k P' g q →
      Meets (fun m => A.Loaded symTab m ∧ m.WxorX)
        (linSig k c P' fn g q D ((linAnswers k D P' g).cost cg)) a (linAnswers k D P' g) cg

end Millipede.Comp.X64
