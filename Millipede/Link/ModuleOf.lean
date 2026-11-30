module

public import Millipede.Link.CallSym
public import Millipede.Object.ModuleLink

@[expose] public section

/-!
# The contract module of a compiled module

A module compiled on its own for x64 under the standard convention is a `Module` of the link
theorem. `moduleOf` builds it from what the module's compile ran: the selected program, renamed
into the names of the module's objects, is its code; the contracts of the functions it calls in
other modules are its imports; and each of its own functions that returns at most two words and
is not the entry function is an export. An export sits at the symbol of the module's object for
that function. The contracts are a family over the link's data region, the `M` bytes at `D` that
the linker reserves for the whole program. An export's signature owns that region and allows the
stack that the module's open semantics computes for it from the imports' declared stacks. Its
meaning and its bound are what its open Lin call returns, with the data region of the program and
each call of an import answered by the import's contract.

The facts proved here need no contract of the compiled code: every export has a function of the
module's code at its symbol, so its address is fixed wherever the code is loaded; each object of a
function is the assembly of that function of the module's code; an export's stack is its frame
plus the largest stack of its callees, with an import's stack its declared stack and return
address; and modules built in link order, each importing the exports of the modules before it,
are `Ordered`. `OpenAbi.Statement` states what the backend must prove of each function, and
`moduleSound_of_meets` derives `ModuleSound (moduleOf …)` from it. An export's precondition is its
domain `Part.Dom`, the entries from which its open call ends with every call of an import meeting
that import's precondition, so the contract promises nothing of an entry from which the call does
not end.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- A selected function with its constant buffers. -/
abbrev SelFn := Asm.Fn Millipede.X64.arch × List (String × List UInt8)

/-- What a module's x64 compile ran, with what the contract adds: the options, the module's source,
output and passes, its selected functions, the argument words under the contract of each of its
functions, the region base last, and a constant per function that bounds the instructions its
code runs beyond its open Lin call's clock. This is data, which the link proofs read. -/
structure Part where
  /-- the options of the compile -/
  o : Compile.Options
  /-- the module's source -/
  s : Mod.Src
  /-- the module's compiled output -/
  out : Mod.Out
  /-- the passes the module's functions went through -/
  passes : Mod.Passes
  /-- the module's selected functions -/
  sel : List SelFn
  /-- the argument words of each function under the contract, by function number -/
  ar : Nat → Nat
  /-- the instructions each function's code runs beyond its open Lin call's clock, at most -/
  cg : Nat → Nat

namespace Part

variable (P : Part)

/-- The number of imports, which is the number of the module's first own function. -/
abbrev base : Nat := P.out.imports.length

/-- The preserved register locations of the x64 backend under the part's options. -/
abbrev k : Nat := Compile.x64K P.o

/-- The frame model of the x64 backend under the part's options. -/
abbrev frameModel : FrameModel := Millipede.X64.frameModel.words (Compile.x64K P.o) (Compile.x64C P.o)

/-- The module's code: its selected functions and buffers, renamed into the names of its objects. -/
def asm : Asm.Prog Millipede.X64.arch :=
  renP Millipede.X64.SI.ren (fwdOf P.s P.out)
    { funs := P.sel.map (·.1), data := P.sel.flatMap (·.2), main := 0, bss := [] }

/-- The symbol of the module's own function `j`. -/
def name (j : Nat) : String := fwdOf P.s P.out (Sel.fnSym (P.base + j))

/-- The module's allocated view, with a data region of `m` bytes. -/
abbrev viewM (m : Nat) : Lin.Prog := { viewP P.out P.passes with mem := m }

/-- Whether the module's own function `j` with code `fn` is exported: it returns at most two
words, it is not the entry function, which comes last in the module that holds it, and the
module's potentials certify its entry. A function without a certified entry has no bound on the
instructions it runs, and the budget check of a caller in another module refuses a certified call
of it, because its signature records no potential. -/
def exported (j : Nat) (fn : Lin.Fn) : Bool :=
  decide (fn.ret.length ≤ 2) && !(P.s.top.isSome && j + 1 == P.passes.p.length) &&
    (P.passes.pot.get (P.base + j) 0).isSome

/-- What the open Lin call of the module's own function `j` answers, with the imports `I` and the
program's data region of `M` bytes at `D`: from a frame with the argument words in their pinned
locations, the outcome and the clock with which it returns, when every call of an import that it
makes meets the import's precondition. The outcome's bytes are the open call's
within the region and those at entry everywhere else, which is all that the contract lets a caller
observe. A call that halts returns zero words of the function's number, because the contract reads
none from it and the outcome is then unique. The region base that the contract passes is not read:
the function finds its memory from its argument words, and the region is the program's. -/
def answers (D : UInt64) (M : Nat) (I : List Imp) (j : Nat) : Answers :=
  fun oracle _ vs h w o clk => ∃ f o', ArgsAt P.k vs f ∧
    OReturns Millipede.X64.costModel D (P.viewM M) I oracle (P.base + j) f h w o' clk ∧
    CallsMeet Millipede.X64.costModel D (P.viewM M) I oracle (linEntry (P.base + j) f h w) ∧
    (o'.world.halted = true →
      o'.rets = List.replicate ((P.passes.p[j]?.map (·.ret.length)).getD 0) 0) ∧
    o = o'.keep D M h

/-- The domain of the module's own function `j` with the imports `I`, in a program whose data
region is the `M` bytes at `D`: the entries from which its open Lin call answers, which are those
from which the call ends and every call of an import that it makes meets the import's
precondition. -/
def Dom (D : UInt64) (M : Nat) (I : List Imp) (j : Nat) : EntryCond :=
  fun oracle b vs h w => ∃ o clk, P.answers D M I j oracle b vs h w o clk

/-- The signature of the module's own function `j` with code `fn` and imports `I`, in a program
whose data region is the `M` bytes at `D`. The function may write the whole region, which lies below
its stack, because the region is a static of the image and Linux maps an executable's statics below
the stack of every thread. It reads the argument words whose pinned locations are live at the
function's entry, and its precondition is its domain. -/
noncomputable def sig (D : UInt64) (M : Nat) (I : List Imp) (j : Nat) (fn : Lin.Fn) : Sig :=
  { args := P.ar j, rets := fn.ret.length,
    stack := (needsOpen P.frameModel I (viewP P.out P.passes)).getD (P.base + j) 0, memNeed := 0,
    data := fun _ => [(D, M)], cost := (P.answers D M I j).cost (P.cg j), base := .arg (P.ar j - 1),
    low := fun _ => [(D, M)],
    reads := fun i => decide (P.k + Compile.x64Args.getD i 0 ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0),
    pre := P.Dom D M I j }

/-- The export of the module's own function `j` with code `fn`, with the imports `imps`, in a
program whose data region is the `M` bytes at `D`. The part of its bound that a caller's budget
pays is the constant `P.cg j`, so the export's cost in a caller's open semantics is the clock of
its own open call. -/
noncomputable def exp (D : UInt64) (M : Nat) (imps : List Export) (j : Nat) (fn : Lin.Fn) : Export :=
  ⟨P.name j, P.sig D M (imps.map (Export.imp P.k)) j fn,
    (P.answers D M (imps.map (Export.imp P.k)) j).mean, P.cg j⟩

/-- The exports of the module, with the imports `imps`, in a program whose data region is the `M`
bytes at `D`. -/
noncomputable def exps (D : UInt64) (M : Nat) (imps : List Export) : List Export :=
  (P.passes.p.zipIdx.filter fun x => P.exported x.2 x.1).map fun x => P.exp D M imps x.2 x.1

/-- The selection of the module's functions in its view gave `sel`. -/
def Selected : Prop :=
  (P.passes.p.zipIdx P.base).mapM (fun x => Sel.selFn (selOf (x64Tgt P.o) P.out P.passes) (viewP P.out P.passes)
    x.2 x.1) = .ok P.sel

end Part

/-- The module that a compiled module is, with the imports `imps`, in a program whose data region
is the `M` bytes at `D`. -/
noncomputable def moduleOf (P : Part) (D : UInt64) (M : Nat) (imps : List Export) : Module :=
  { asm := P.asm, imps, exps := P.exps D M imps }

/-! ## Symbols and objects -/

theorem selFn_name {A : Asm.Arch} {D : Sel.Selector A} {V : Lin.Prog} {i : Nat} {fn : Lin.Fn}
    {r : Asm.Fn A × List (String × List UInt8)} (h : Sel.selFn D V i fn = .ok r) :
    r.1.name = Sel.fnSym i := by
  unfold Sel.selFn at h
  split at h
  · obtain ⟨x, -, h⟩ := Link.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  · cases h

/-- The selected function `j` of a module is named by its number in the view. -/
theorem Part.sel_name {P : Part} (hs : P.Selected) {j : Nat} {r : SelFn} (hr : P.sel[j]? = some r) :
    r.1.name = Sel.fnSym (P.base + j) := by
  obtain ⟨x, hx, hf⟩ := mapM_ok_get hs j r hr
  simp only [List.getElem?_zipIdx, Option.map_eq_some_iff] at hx
  obtain ⟨fn, -, rfl⟩ := hx
  rw [selFn_name hf, Nat.add_comm]

/-- Every export of a compiled module has a function of the module's code at its symbol. -/
theorem moduleOf_sym {P : Part} (hs : P.Selected) (D : UInt64) (M : Nat) (imps : List Export) :
    ∀ e ∈ (moduleOf P D M imps).exps, ∃ f ∈ (moduleOf P D M imps).asm.funs, f.name = e.name := by
  intro e he
  simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
  obtain ⟨⟨fn, j⟩, ⟨hx, -⟩, rfl⟩ := he
  have hj : P.passes.p[j]? = some fn := by
    simpa using List.mem_zipIdx_iff_getElem?.1 hx
  have hl : P.sel.length = P.passes.p.length := (length_mapM_ok hs).trans List.length_zipIdx
  have hjl : j < P.sel.length := by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega
  refine ⟨renFn Millipede.X64.SI.ren (fwdOf P.s P.out) P.sel[j].1, ?_, ?_⟩
  · simp only [moduleOf, Part.asm, renP, List.mem_map]
    exact ⟨_, ⟨_, List.getElem_mem hjl, rfl⟩, rfl⟩
  · simp only [renFn, Part.exp, Part.name]
    rw [Part.sel_name hs (List.getElem?_eq_getElem hjl)]

/-- Wherever a compiled module's code is loaded, each of its exports has an address. -/
theorem moduleOf_addr {P : Part} (hs : P.Selected) (D : UInt64) (M : Nat) (imps : List Export)
    {symTab : String → Option UInt64} {m : Memory} (hl : (moduleOf P D M imps).asm.Loaded symTab m) :
    ∀ e ∈ (moduleOf P D M imps).exps, ∃ a, symTab e.name = some a := by
  intro e he
  obtain ⟨f, hf, hn⟩ := moduleOf_sym hs D M imps e he
  obtain ⟨a, -, ha, -⟩ := hl.1 f hf
  exact ⟨a, hn ▸ ha⟩

/-- Each object of a compiled module's functions is the assembly of that function of the module's
code alone, and its object of buffers is the assembly of the code's buffers. -/
theorem Part.objects {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hs : P.Selected) :
    (∀ (j : Nat) (f : Asm.Fn Millipede.X64.arch), P.asm.funs[j]? = some f → ∃ ob ex, P.out.fobjs[j]? = some ob ∧
      Asm.assembleObj Millipede.X64.asm ex { funs := [f], data := [], main := 0, bss := [] } = .ok ob) ∧
    ∃ ex, Asm.assembleObj Millipede.X64.asm ex
      { funs := [], data := P.asm.data, main := 0, bss := [] } = .ok P.out.dobj := by
  obtain ⟨sel, hsel, hfo, hdo, -, -⟩ := M.emit_inv
  have hsel' : sel = P.sel := by
    have := hsel.symm.trans hs; cases this; rfl
  subst hsel'
  refine ⟨fun j f hf => ?_, ?_⟩
  · simp only [Part.asm, renP, List.map_map, List.getElem?_map, Option.map_eq_some_iff] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    have hl : P.out.fobjs.length = P.sel.length := length_mapM_ok hfo
    obtain ⟨ob, hob⟩ : ∃ ob, P.out.fobjs[j]? = some ob :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hr).1; omega)⟩
    obtain ⟨r', hr', hro⟩ := mapM_ok_get hfo j ob hob
    cases hr.symm.trans hr'
    obtain ⟨⟨ex, hasm⟩, -⟩ := asmPart_ren x64_renLaws hro
    exact ⟨ob, ex, hob, hasm⟩
  · obtain ⟨⟨ex, hasm⟩, -⟩ := asmPart_ren x64_renLaws hdo
    exact ⟨ex, hasm⟩

/-! ## Stacks -/

/-- The view's function `base + j` is the module's own function `j`. -/
theorem viewP_own (out : Mod.Out) (ps : Mod.Passes) (j : Nat) :
    (viewP out ps).funs[out.imports.length + j]? = ps.p[j]? := by
  simp [viewP, view, List.getElem?_append_right]

/-- An export's stack is its frame plus the largest stack of its callees, where the stack of a
function of the module is the one computed before it and the stack of an import is the stack
its contract declares, rounded up to whole words and one word at least. -/
theorem Part.sig_stack (P : Part) {D : UInt64} {M : Nat} {imps : List Export} (hI : imps.length = P.base) {j : Nat}
    {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) :
    (P.sig D M (imps.map (Export.imp P.k)) j fn).stack =
      Lin.fnNeed P.frameModel ((needsOpen P.frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).take (P.base + j)) fn ∧
    ∀ g e, imps[g]? = some e →
      (needsOpen P.frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).getD g 0 =
        8 * ((e.sig.stack - 1) / 8 + 1) := by
  refine ⟨?_, fun g e he => ?_⟩
  · have h := needsOpen_get P.frameModel (I := imps.map (Export.imp P.k)) (P := viewP P.out P.passes)
      (g := P.base + j) (by simp [hI]) (by rw [viewP_own]; exact hj)
    simp only [Part.sig, List.getD_eq_getElem?_getD, h, Option.getD_some]
  · rw [needsOpen_imp P.frameModel _ (by simp [he] : (imps.map (Export.imp P.k))[g]? = some (e.imp P.k))]
    rfl

/-! ## Link order -/

/-- The signature of no arguments, results, stack, memory or instructions. -/
def Sig.zero : Sig :=
  { args := 0, rets := 0, stack := 0, memNeed := 0, data := fun _ => [], cost := fun _ _ _ _ _ => 0 }

instance : Inhabited Export :=
  ⟨{ name := "", sig := Sig.zero, mean := fun _ _ _ h w => { rets := [], bytes := h, world := w } }⟩

/-- The contract of the function named by signature `sg` among `avail`. -/
def resolve (avail : List Export) (sg : Mod.Sig) : Export :=
  (avail.find? fun e => e.name == sg.name).getD default

theorem resolve_mem {avail : List Export} {sg : Mod.Sig} (h : ∃ e ∈ avail, e.name = sg.name) :
    resolve avail sg ∈ avail ∧ (resolve avail sg).name = sg.name := by
  obtain ⟨e, he, hn⟩ := h
  cases hf : avail.find? (fun e => e.name == sg.name) with
  | none =>
    have := List.find?_eq_none.1 hf e he
    simp [hn] at this
  | some e' =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [resolve, hf, Option.getD_some]
    exact ⟨h1, by simpa using h2⟩

/-- The modules of the compiled modules `ps`, in order after the contracts `avail`, in a program
whose data region is the `M` bytes at `D`: each imports the contracts among `avail` and the exports
of the modules before it that carry the names of the signatures it was compiled against. -/
noncomputable def modulesOf (D : UInt64) (M : Nat) : List Export → List Part → List Module
  | _, [] => []
  | avail, P :: ps =>
    moduleOf P D M (P.out.imports.map (resolve avail)) ::
      modulesOf D M (avail ++ (moduleOf P D M (P.out.imports.map (resolve avail))).exps) ps

/-- Every signature that a module of `ps` was compiled against names a contract among `avail` or
an export of a module before it. -/
def Resolves (D : UInt64) (M : Nat) : List Export → List Part → Prop
  | _, [] => True
  | avail, P :: ps => (∀ sg ∈ P.out.imports, ∃ e ∈ avail, e.name = sg.name) ∧
      Resolves D M (avail ++ (moduleOf P D M (P.out.imports.map (resolve avail))).exps) ps

/-- Compiled modules whose imports resolve are in link order. -/
theorem ordered_modulesOf (D : UInt64) (M : Nat) : ∀ (avail : List Export) (ps : List Part),
    Resolves D M avail ps → Ordered avail (modulesOf D M avail ps)
  | _, [], _ => trivial
  | avail, P :: ps, ⟨hi, hr⟩ => by
    refine ⟨fun e he => ?_, ordered_modulesOf D M _ ps hr⟩
    simp only [moduleOf, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (hi sg hsg)).1

/-- Each import of a module of resolving compiled modules carries the name of the signature its
module was compiled against. -/
theorem resolve_names {avail : List Export} {P : Part}
    (hi : ∀ sg ∈ P.out.imports, ∃ e ∈ avail, e.name = sg.name) :
    ∀ (g : Nat) (sg : Mod.Sig), P.out.imports[g]? = some sg → ((P.out.imports.map (resolve avail))[g]?).map (·.name) =
      some sg.name := by
  intro g sg hg
  simp [hg, (resolve_mem (hi sg (List.mem_of_getElem? hg))).2]

/-! ## The contract of each function -/

/-- The meaning of export `e`, entered with its number of argument words in a running world from
an entry that meets its precondition, returns as many words as its signature says. -/
def Export.RetsLen (e : Export) : Prop :=
  ∀ oracle b (vs : List UInt64) (h : Flat.Heap) w, vs.length = e.sig.args → w.halted = false →
    e.sig.pre oracle b vs h w → (e.mean oracle b vs h w).rets.length = e.sig.rets

/-- Export `e` can stand for import `g` of the compiled module `out`, with `k` preserved and `c`
caller-saved register locations, in a program whose data region is the `M` bytes at `D` (a
proof-only predicate). The export carries the name of the signature the module was compiled against
and returns its number of words. It fits the registers and takes the region base as its last
argument word. The bytes it owns lie in the data region and its low ranges end there. Its meaning,
bound and precondition read only the bytes it owns, its meaning leaves every other byte as it was,
and from an entry that meets its precondition it returns the signature's number of words. The
location of each argument word the export reads is live at its entry in that signature, and its
stack with its return address covers the frame of that signature. The part of its bound that a
caller's budget pays is within the bound. Last come three facts of the signature: its frame and
returned words fit x64's limits, its entry live set lies in the caller-saved locations, and its
recorded entry potential pays for the moves of its returned words and for the part of the export's
bound beyond the entry sequence and save stores that a caller's count of the call includes.

When the module was compiled against the export's own signature under the same options, a
module's export has every property but `onOwned` and `preOnOwned` from what its own module computed
and checked (`Part.impShape_exp`). -/
structure ImpShape (D : UInt64) (M : Nat) (k c : Nat) (out : Mod.Out) (g : Nat) (e : Export) :
    Prop where
  sig : ∃ sg, out.imports[g]? = some sg ∧ e.name = sg.name ∧ e.sig.rets = sg.rets
  fits : e.sig.Fits
  pos : 0 < e.sig.args
  base : e.sig.base = .arg (e.sig.args - 1)
  region : ∀ B, e.InRegion D M B
  onOwned : e.OnOwned
  preOnOwned : e.PreOnOwned
  keeps : e.Keeps
  retsLen : e.RetsLen
  reads : ∀ sg, out.imports[g]? = some sg → ∀ j, j < e.sig.args → e.sig.reads j = true →
    k + Compile.x64Args.getD j 0 ∈ sg.live
  stack : ∀ sg, out.imports[g]? = some sg → (Millipede.X64.frameModel.words k c).frame sg.frame ≤ e.sig.stack
  fit : ∀ sg, out.imports[g]? = some sg → sg.frame < 2 ^ 24 ∧ sg.rets ≤ 2
  entryLive : ∀ sg, out.imports[g]? = some sg → ∀ x ∈ sg.live, k ≤ x ∧ x < k + c
  overLe : ∀ oracle b vs h w, e.over ≤ e.sig.cost oracle b vs h w
  pot : ∀ sg, out.imports[g]? = some sg → ∀ v, sg.pot = some v →
    (Sel.CallOps.resFuel sg.rets : Int) + e.over ≤ 1 + min k sg.frame + v + sg.rets

/-- The stack that the open semantics counts for an import that can stand for a signature covers
the frame of the signature's stub. -/
theorem ImpShape.stack_imp {D : UInt64} {M : Nat} {k c : Nat} {out : Mod.Out} {g : Nat} {e : Export}
    (h : ImpShape D M k c out g e) {sg : Mod.Sig} (hsg : out.imports[g]? = some sg) :
    (Millipede.X64.frameModel.words k c).frame sg.frame ≤ (e.imp k).stack :=
  Nat.le_trans (h.stack sg hsg) (by simp only [Export.imp]; omega)

/-- The functions of compiled module `P` meet the contract with their open Lin meanings under the
imports `imps`, in a program whose data region is the `M` bytes at `D`: each exported function,
called by the System V call at its symbol in a context that keeps the module's code loaded and in
which the imports meet their contracts, returns what its open Lin call answers, within that call's
clock plus `P.cg j` instructions and within its signature's stack. -/
def Part.AbiFor (P : Part) (D : UInt64) (M : Nat) (imps : List Export) : Prop :=
  ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → 0 < P.ar j → P.ar j ≤ 6 →
  ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx → Restricts Ctx →
    (∀ m, Ctx m → P.asm.Loaded symTab m ∧ m.WxorX) → (∀ e ∈ imps, Holds symTab Ctx e) →
    ∀ a, symTab (P.name j) = some a →
      Meets Ctx (P.sig D M (imps.map (Export.imp P.k)) j fn) a
        (P.answers D M (imps.map (Export.imp P.k)) j) (P.cg j)

/-- The functions of compiled module `P` meet the contract with their open Lin meanings in every
program whose data region fits the address space, for every choice of imports that can stand for
the signatures the module was compiled against. -/
def Part.Abi (P : Part) : Prop :=
  ∀ (D : UInt64) (M : Nat), D.toNat + M < 2 ^ 64 → ∀ imps : List Export, imps.length = P.base →
    (∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) → P.AbiFor D M imps

/-- Each module compiled for x64 under the standard convention that does not hold the program's
entry function meets the contract with the open Lin meanings of its functions, when the contract
gives each function as many argument words as cover the locations it reads at its entry: there are
constants, one for each function, for which `Part.Abi` holds. The module that holds the entry is
the top module of the link, whose contract is `EntrySound`; it reads the data region's address
with `base`, which no other function does. Without the condition on the argument words, a location
read at entry that no argument word fills leaves the open call's outcome unconstrained, and no
deterministic machine computes every such outcome. -/
def OpenAbi.Statement : Prop :=
  ∀ P : Part, P.o.abi = true → ModRun (x64Tgt P.o) P.o P.s P.out P.passes → P.Selected →
    P.s.top = none →
    (∀ j x, x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
      ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0) →
    ∃ cg : Nat → Nat, Part.Abi { P with cg }

/-- The open call of an export of `P` answers on every entry of the export's domain, which is what
the domain is. -/
theorem Part.answers_of_dom {P : Part} {D : UInt64} {M : Nat} {I : List Imp} {j : Nat} {fn : Lin.Fn}
    {oracle : Oracle} {b : UInt64} {vs : List UInt64} {h : Flat.Heap} {w : World}
    (hd : (P.sig D M I j fn).pre oracle b vs h w) : ∃ o clk, P.answers D M I j oracle b vs h w o clk := hd

/-- A compiled module whose functions meet the contract with their open Lin meanings under the
imports `imps` meets its contract as a module with those imports, when its exports' arguments fit
the registers. Each export's precondition is its domain, on which its open call answers. -/
theorem moduleSound_of_meets {P : Part} {D : UInt64} {M : Nat} {imps : List Export}
    (H : P.AbiFor D M imps) (hs : P.Selected)
    (har : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → 0 < P.ar j ∧ P.ar j ≤ 6) :
    ModuleSound (moduleOf P D M imps) := by
  intro symTab Ctx hst hre ⟨m, hm⟩ hl himps e he
  obtain ⟨a, ha⟩ := moduleOf_addr hs D M imps (hl m hm).1 e he
  refine ⟨a, ha, ?_⟩
  simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
  obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
  have hj : P.passes.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
  obtain ⟨h0, h6⟩ := har j fn hj hex
  exact (H j fn hj hex h0 h6 symTab Ctx hst hre hl himps a ha).spec rfl
    fun _ _ _ _ _ hd => Part.answers_of_dom hd

end Millipede.Comp.X64
