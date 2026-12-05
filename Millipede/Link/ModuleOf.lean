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
that function. An export's signature allows the stack that the module's open semantics computes for
it from the imports' declared stacks, and its meaning and its bound are what its open Lin call
returns, with each call of an import answered by the import's contract.

The facts proved here need no contract of the compiled code: every export has a function of the
module's code at its symbol, so its address is fixed wherever the code is loaded; each object of a
function is the assembly of that function of the module's code; an export's stack is its frame
plus the largest stack of its callees, with an import's stack its declared stack and return
address; and modules built in link order, each importing the exports of the modules before it,
are `Ordered`. An export's precondition is its domain `Part.Dom`, the entries from which its open call ends with every call of an import meeting
that import's precondition, so the contract promises nothing of an entry from which the call does
not end.

A call may lend an export memory: the referent of a `&mut` parameter and the result's bytes at the
hidden result pointer, which the export may write and which are its signature's `data`, and the
referent of a `&` parameter, which it may only read and which are its signature's `shared` ranges.
The open run of an answer writes no shared byte (`SharedApart`), and the outcome it answers is
`endOf` the run's end, which fixes every byte of a halted call, so that every placement of the
export's blocks gives the same outcome.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- A selected function with its constant buffers. -/
abbrev SelFn := Asm.Fn Millipede.X64.arch × List (String × List UInt8)

/-- What a module's x64 compile ran, with what the contract adds: the options, the module's source,
output and passes, its selected functions, the argument words under the contract of each of its
functions, the calling convention of each and a constant per function that bounds the instructions its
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
  /-- the calling convention of each function, by function number, from which the ranges of its
  caller's memory that a call lends it are read off the argument words -/
  conv : Nat → SigConv

/-- The guard of the open run of `P` with the imports `I` at state `s`: the live blocks are apart,
and at a call of an import in a running world they stay apart after the push of any block no larger
than the import's stack. The open lowering passes a call of an import only where the push of the
callee's own block keeps the blocks apart, as Flat's guard `SepAt` asks of a hooked call, and the
callee's block lies within its stack. -/
def OSepAt (P : Lin.Prog) (I : ImpMap) (s : Lin.State) : Prop :=
  s.blocks.Sep ∧ (s.world.halted = false → ∀ im args d, impAt P I s = some (im, args, d) →
    ∀ data, data ≤ im.stack → (s.blocks.push data).Sep)

/-- Every state of the open run of `P` with the imports `I` from `s₀` satisfies the guard `OSepAt`
while every earlier call of an import in a running world meets the import's precondition. A machine
places the blocks apart only while the imports it calls behave as their contracts say, so this is
what a machine's placement of the blocks gives. -/
def OApartWhile (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle)
    (s₀ : Lin.State) : Prop :=
  ∀ n s, (osem costModel P I).run oracle s₀ n = some s →
    (∀ m x im args d, m < n → (osem costModel P I).run oracle s₀ m = some x →
      x.world.halted = false → impAt P I x = some (im, args, d) →
      im.pre oracle (args.map (Flat.Operand.eval x.frame)) x.mem x.world) →
    OSepAt P I s

/-- The ranges that instruction `i` writes in frame `fr`: a store's bytes and the output buffers of
an extern call. -/
def writesOf (fr : Flat.Frame) : Lin.Instr → List (UInt64 × Nat)
  | .store w a off _ => [(a.eval fr + off, w.bytes)]
  | .ext _ _ _ args _ => args.filterMap fun
      | .outMem a cap => some (a.eval fr, (cap.eval fr).toNat)
      | .wordOut a => some (a.eval fr, 8)
      | _ => none
  | _ => []

/-- Two ranges of addresses share no byte. -/
def RangesApart (x y : UInt64 × Nat) : Prop :=
  ∀ a, Memory.InRange x.1 x.2 a → ¬ Memory.InRange y.1 y.2 a

/-- The open run of `P` with the imports `I` from `s₀` writes no byte of the ranges `shared`: in
every running state, the ranges the instruction writes and, at a call of an import, the ranges the
import may write are apart from each of them. A machine that runs the code needs this, because a
caller may lend those ranges in read-only memory, where a store faults. -/
def SharedApart (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₀ : Lin.State)
    (shared : List (UInt64 × Nat)) : Prop :=
  ∀ n s, (osem Millipede.X64.costModel P I).run oracle s₀ n = some s → s.world.halted = false →
    (∀ fn i, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some i →
      ∀ x ∈ writesOf s.frame i, ∀ y ∈ shared, RangesApart x y) ∧
    (∀ im args d, impAt P I s = some (im, args, d) →
      ∀ x ∈ im.data (args.map (Flat.Operand.eval s.frame)), ∀ y ∈ shared, RangesApart x y)

/-- Every running state of the open run of `P` with the imports `I` from `s₀` before step `d`
writes no byte of the ranges `sh`: its store's bytes, its extern call's output buffers and, at a
call of an import, the ranges the import may write are apart from each of them. -/
def WritesApartWhile (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle)
    (s₀ : Lin.State) (sh : List (UInt64 × Nat)) (d : Nat) : Prop :=
  ∀ n x, n < d → (osem costModel P I).run oracle s₀ n = some x → x.world.halted = false →
    (∀ fn i, P.funs[x.fn]? = some fn → fn.code[x.pc]? = some i →
      ∀ w ∈ writesOf x.frame i, ∀ y ∈ sh, RangesApart w y) ∧
    (∀ im args d, impAt P I x = some (im, args, d) →
      ∀ w ∈ im.data (args.map (Flat.Operand.eval x.frame)), ∀ y ∈ sh, RangesApart w y)

/-- Every state of the open run of `P` with the imports `I` from `s₀` satisfies the guard `OSepAt`
while every earlier call of an import in a running world meets the import's precondition and lends
bytes that lie in the state's blocks, and every earlier running state writes no byte of the ranges
`sh`. A machine keeps its placement of the blocks apart only while the run writes no byte of a range
lent read-only, because a store to read-only memory stops it, and only while each call of an import
lends bytes of blocks it placed or was lent, so this is what a machine's placement gives when `sh`
are the shared ranges. -/
def OApartSafeWhile (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle)
    (s₀ : Lin.State) (sh : List (UInt64 × Nat)) : Prop :=
  ∀ n s, (osem costModel P I).run oracle s₀ n = some s →
    (∀ m x im args d, m < n → (osem costModel P I).run oracle s₀ m = some x →
      x.world.halted = false → impAt P I x = some (im, args, d) →
      im.pre oracle (args.map (Flat.Operand.eval x.frame)) x.mem x.world) →
    (∀ m x, m < n → (osem costModel P I).run oracle s₀ m = some x → x.world.halted = false →
      LendsAt P I x) →
    WritesApartWhile costModel P I oracle s₀ sh n →
    OSepAt P I s

/-- The guard `OApartWhile` gives `OApartSafeWhile` for any ranges, whose clauses on lent bytes and
writes it does not need. -/
theorem OApartWhile.safe {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₀ : Lin.State} (sh : List (UInt64 × Nat)) (h : OApartWhile costModel P I oracle s₀) :
    OApartSafeWhile costModel P I oracle s₀ sh :=
  fun n s hr hpre _ _ => h n s hr hpre

/-- With no ranges and imports that are lent no byte, `OApartSafeWhile` is `OApartWhile`, because
a run writes no byte of no range and every call lends bytes in any blocks. -/
theorem oApartSafeWhile_nil {costModel : CostModel} {P : Lin.Prog} {I : ImpMap}
    {oracle : Oracle} {s₀ : Lin.State} (hI : ∀ g im, I g = some im → im.LendsNone) :
    OApartSafeWhile costModel P I oracle s₀ [] = OApartWhile costModel P I oracle s₀ :=
  propext ⟨fun h n s hr hpre => h n s hr hpre (fun _ x _ _ _ => lendsAt_none hI x)
    (fun _ _ _ _ _ => ⟨fun _ _ _ _ _ _ _ hy => by simp at hy, fun _ _ _ _ _ _ _ hy => by simp at hy⟩),
    OApartWhile.safe []⟩

/-- A run writes no byte of no range. -/
theorem SharedApart.nil {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s₀ : Lin.State} :
    SharedApart P I oracle s₀ [] := fun _ _ _ _ => ⟨by simp, by simp⟩

/-- The outcome that a caller observes of an open run that ends with `o'`, from entry bytes `h`,
with the writable lent ranges `lent` and `n` result words. When the run returns, it is the run's
outcome with every byte outside `lent` as at entry. When the run halts, it is the halted world
with `n` zero words and the entry's bytes, because the contract reads only the world of a halted
call and Core fixes none of its bytes, so every placement's halted run gives the same outcome. -/
def endOf (lent : List (UInt64 × Nat)) (h : UInt64 → UInt8) (n : Nat) (o' : Outcome) : Outcome :=
  if o'.world.halted then ⟨List.replicate n 0, h, o'.world⟩ else o'.keep lent h

/-- The outcome a caller observes has the run's world. -/
@[simp] theorem endOf_world (lent : List (UInt64 × Nat)) (h : UInt64 → UInt8) (n : Nat) (o' : Outcome) :
    (endOf lent h n o').world = o'.world := by
  unfold endOf; split <;> rfl

/-- A halted run gives zero words. -/
theorem endOf_rets_halted {lent : List (UInt64 × Nat)} {h : UInt64 → UInt8} {n : Nat} {o' : Outcome}
    (hh : o'.world.halted = true) : (endOf lent h n o').rets = List.replicate n 0 := by
  simp [endOf, hh]

/-- A returning run gives its own words. -/
theorem endOf_rets_running {lent : List (UInt64 × Nat)} {h : UInt64 → UInt8} {n : Nat} {o' : Outcome}
    (hh : o'.world.halted = false) : (endOf lent h n o').rets = o'.rets := by
  simp [endOf, hh, Outcome.keep]

/-- With no writable lent range, every end keeps the entry's bytes. -/
theorem endOf_bytes_nil (h : UInt64 → UInt8) (n : Nat) (o' : Outcome) : (endOf [] h n o').bytes = h := by
  unfold endOf; split <;> simp [Outcome.keep]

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

/-- Whether the module's own function `j` with code `fn` is exported: it returns at most two
words, it is not the entry function, which comes last in the module that holds it, and the
module's potentials certify its entry. A function without a certified entry has no bound on the
instructions it runs, and the budget check of a caller in another module refuses a certified call
of it, because its signature records no potential. -/
def exported (j : Nat) (fn : Lin.Fn) : Bool :=
  decide (fn.ret.length ≤ 2) && !(P.s.top.isSome && j + 1 == P.passes.p.length) &&
    (P.passes.pot.get (P.base + j) 0).isSome

/-- The ranges of its caller's memory that a call of the module's own function `j` with argument
words `vs` lends it and that it may write, its lent ranges. -/
def lent (j : Nat) (vs : List UInt64) : List (UInt64 × Nat) := (P.conv j).lent vs

/-- The ranges of its caller's memory that a call of the module's own function `j` with argument
words `vs` lends it only to read, its shared ranges. -/
def shared (j : Nat) (vs : List UInt64) : List (UInt64 × Nat) := (P.conv j).shared vs

/-- The blocks that a call of the module's own function `j` with argument words `vs` lends it, one
per nonempty range that its convention reads off the words, read-only ones included. An empty range
has no byte to access, so it lends no block, and an empty slice may then lie anywhere, inside
another lent range included, without its block overlapping another. -/
def lentBlocks (j : Nat) (vs : List UInt64) : List Millipede.Block :=
  ((P.conv j).ranges vs).filterMap fun r => if r.2.1 = 0 then none else some ⟨r.1, r.2.1, r.1⟩

/-- The block state at the entry of the module's own function `j` with argument words `vs`, placed
by the stack oracle `so` and the root block `root` over the heap `h`: the root block runs, and the
blocks the caller lends are reachable. -/
def blocksAt (j : Nat) (vs : List UInt64) (h : Flat.Heap) (so : StackOracle) (root : Millipede.Block) :
    Blocks :=
  { Blocks.start (rootStart h so root) with lent := P.lentBlocks j vs }

/-- Every function of the module takes only words and returns no result through memory, so no call
lends it a range of its caller's memory. The link theorems cover such modules today. -/
def Words : Prop := ∀ j, (P.conv j).Words

/-- A function that takes only words is lent no range. -/
theorem lent_words {j : Nat} (hw : (P.conv j).Words) (vs : List UInt64) : P.lent j vs = [] :=
  SigConv.lent_words hw vs

/-- A function that takes only words is lent no shared range. -/
theorem shared_words {j : Nat} (hw : (P.conv j).Words) (vs : List UInt64) : P.shared j vs = [] := by
  simp [shared, SigConv.shared, SigConv.ranges_words hw]

/-- A function that takes only words starts from the root block alone. -/
theorem blocksAt_words {j : Nat} (hw : (P.conv j).Words) (vs : List UInt64) (h : Flat.Heap)
    (so : StackOracle) (root : Millipede.Block) :
    P.blocksAt j vs h so root = Blocks.start (rootStart h so root) := by
  simp [blocksAt, lentBlocks, SigConv.ranges_words hw, Blocks.start]

/-- What the open Lin call of the module's own function `j` answers, with the imports `I`: from a
frame with the argument words in their pinned locations, the outcome with which it returns from
every placement of its blocks, when every call of an import that it makes meets the import's
precondition, and the largest clock among those returns. A placement is a stack oracle, a root
block of the function's own data size and the root block's initial bytes, which replace the entry's
bytes there as the stack oracle's bytes fill a callee's block, from which the open run satisfies the
guard `OSepAt` while its calls of imports meet their preconditions and it writes no byte of its
shared ranges (`OApartSafeWhile`). The clock is reached from one
placement and bounds the clock from every other, so it is unique, and the machine's own placement,
which is one of them, returns within it. An entry from which no placement exists answers nothing.
The open run starts with the blocks the caller lends the function as its lent blocks, each call of
an import that it makes lends bytes that lie in its blocks (`CallsLend`), and it writes no byte of
its shared ranges (`SharedApart`). The outcome is `endOf` the run's: its bytes are those
at entry outside the writable lent ranges, which is all that the contract lets a caller observe,
because the function writes only its stack and those ranges, and a call that halts gives the
halted world with zero words and the entry's bytes, so the outcome is unique. -/
def answers (I : List Imp) (j : Nat) : Answers :=
  fun oracle vs h w o clk => ∃ f, ArgsAt P.k vs f ∧
    (∃ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
      OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
        (linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j vs h so root)) (P.shared j vs) ∧
      ∃ o', OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f
        (rootFill h root bytes) w (P.blocksAt j vs h so root) o' clk) ∧
    ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
      let b := P.blocksAt j vs h so root
      let h₀ := rootFill h root bytes
      OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h₀ w b)
        (P.shared j vs) →
      ∃ o' clk', clk' ≤ clk ∧
        OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f h₀ w b o' clk' ∧
        CallsMeet Millipede.X64.costModel (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h₀ w b) ∧
        CallsLend Millipede.X64.costModel (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h₀ w b) ∧
        SharedApart (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h₀ w b) (P.shared j vs) ∧
        o = endOf (P.lent j vs) h ((P.passes.p[j]?.map (·.ret.length)).getD 0) o'

/-- An answer of the module's own function `j` has a placement that meets its guard, and holds of
every placement whose root block keeps the bytes it has at entry, from a frame with the argument words, within the answer's clock, and that
placement starts the open run from the entry's own heap. The machine's run is such a placement, because the root block lies in
the machine's memory. -/
theorem answers_own {I : List Imp} {j : Nat} {oracle : Oracle} {vs : List UInt64} {h : Flat.Heap}
    {w : World} {o : Outcome} {clk : Nat} (ha : P.answers I j oracle vs h w o clk) :
    ∃ f, ArgsAt P.k vs f ∧
      (∃ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
        OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
          (linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j vs h so root)) (P.shared j vs)) ∧
      ∀ (so : StackOracle) (root : Millipede.Block),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
      let b := P.blocksAt j vs h so root
      OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h w b)
        (P.shared j vs) →
      ∃ o' clk', clk' ≤ clk ∧
        OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f h w b o' clk' ∧
        CallsMeet Millipede.X64.costModel (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h w b) ∧
        CallsLend Millipede.X64.costModel (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h w b) ∧
        SharedApart (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h w b) (P.shared j vs) ∧
        o = endOf (P.lent j vs) h ((P.passes.p[j]?.map (·.ret.length)).getD 0) o' := by
  obtain ⟨f, hf, ⟨so, root, bytes, -, hsep, -⟩, H⟩ := ha
  refine ⟨f, hf, ⟨so, root, bytes, hsep⟩, fun so root hsz => ?_⟩
  have := H so root (rootBytes h root) hsz
  simp only [rootFill_rootBytes] at this
  exact this

/-- The domain of the module's own function `j` with the imports `I`: the entries from which its open Lin call answers, which are those
from which the call ends and every call of an import that it makes meets the import's
precondition. -/
def Dom (I : List Imp) (j : Nat) : EntryCond :=
  fun oracle vs h w => ∃ o clk, P.answers I j oracle vs h w o clk

/-- The signature of the module's own function `j` with code `fn` and imports `I`. The function
writes no memory outside its stack and its writable lent ranges, and reads its shared ones. It
reads the argument words whose pinned locations are live at the function's entry and every word
that a lent range depends on, so a reference parameter that the body never reads still lends its
range at the address the caller passes. Its precondition is its domain. -/
noncomputable def sig (I : List Imp) (j : Nat) (fn : Lin.Fn) : Sig :=
  { args := P.ar j, rets := fn.ret.length,
    stack := (needsOpen P.frameModel I (viewP P.out P.passes)).getD (P.base + j) 0,
    data := P.lent j, shared := P.shared j, cost := (P.answers I j).cost (P.cg j),
    reads := fun i => decide (P.k + Compile.x64Args.getD i 0 ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0)
      || (P.conv j).lendsAt i,
    pre := P.Dom I j }

/-- The export of the module's own function `j` with code `fn`, with the imports `imps`. The part of its bound that a caller's budget
pays is the constant `P.cg j`, so the export's cost in a caller's open semantics is the clock of
its own open call. -/
noncomputable def exp (imps : List Export) (j : Nat) (fn : Lin.Fn) : Export :=
  ⟨P.name j, P.sig (imps.map (Export.imp P.k)) j fn,
    (P.answers (imps.map (Export.imp P.k)) j).mean, P.cg j⟩

/-- The exports of the module, with the imports `imps`. -/
noncomputable def exps (imps : List Export) : List Export :=
  (P.passes.p.zipIdx.filter fun x => P.exported x.2 x.1).map fun x => P.exp imps x.2 x.1

/-- The selection of the module's functions in its view gave `sel`. -/
def Selected : Prop :=
  (P.passes.p.zipIdx P.base).mapM (fun x => Sel.selFn (selOf (x64Tgt P.o) P.out P.passes) (viewP P.out P.passes)
    x.2 x.1) = .ok P.sel

end Part

/-- The module that a compiled module is, with the imports `imps`. -/
noncomputable def moduleOf (P : Part) (imps : List Export) : Module :=
  { asm := P.asm, imps, exps := P.exps imps }

/-! ## Symbols and objects -/

theorem selFn_name {A : Asm.Arch} {D : Sel.Selector A} {V : Lin.Prog} {i : Nat} {fn : Lin.Fn}
    {r : Asm.Fn A × List (String × List UInt8)} (h : Sel.selFn D V i fn = .ok r) :
    r.1.name = Sel.fnSym i := by
  unfold Sel.selFn at h
  split at h
  · obtain ⟨x, -, h⟩ := Link.bind_ok h
    split at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; rfl
    · cases h
  · cases h

/-- The selected function `j` of a module is named by its number in the view. -/
theorem Part.sel_name {P : Part} (hs : P.Selected) {j : Nat} {r : SelFn} (hr : P.sel[j]? = some r) :
    r.1.name = Sel.fnSym (P.base + j) := by
  obtain ⟨x, hx, hf⟩ := mapM_ok_get hs j r hr
  simp only [List.getElem?_zipIdx, Option.map_eq_some_iff] at hx
  obtain ⟨fn, -, rfl⟩ := hx
  rw [selFn_name hf, Nat.add_comm]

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
theorem Part.sig_stack (P : Part) {imps : List Export} (hI : imps.length = P.base) {j : Nat}
    {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) :
    (P.sig (imps.map (Export.imp P.k)) j fn).stack =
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
  { args := 0, rets := 0, stack := 0, data := fun _ => [], cost := fun _ _ _ _ => 0 }

instance : Inhabited Export :=
  ⟨{ name := "", sig := Sig.zero, mean := fun _ _ h w => { rets := [], bytes := h, world := w } }⟩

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

/-- An export of a function that takes only words owns no bytes. -/
theorem Part.exp_ownsNone (P : Part) (imps : List Export) {j : Nat} (hw : (P.conv j).Words)
    (fn : Lin.Fn) (args : List UInt64) (a : UInt64) : ¬ (P.exp imps j fn).sig.Owned args a := by
  simp [Part.exp, Part.sig, Sig.Owned, P.lent_words hw]

/-- An export of a function that takes only words is lent no read-only range. -/
theorem Part.exp_sharesNone (P : Part) (imps : List Export) {j : Nat} (hw : (P.conv j).Words)
    (fn : Lin.Fn) (args : List UInt64) : (P.exp imps j fn).sig.shared args = [] := by
  simp [Part.exp, Part.sig, Part.shared, SigConv.shared, SigConv.ranges_words hw]

/-- The modules of the compiled modules `ps`, in order after the contracts `avail`: each imports the contracts among `avail` and the exports
of the modules before it that carry the names of the signatures it was compiled against. -/
noncomputable def modulesOf : List Export → List Part → List Module
  | _, [] => []
  | avail, P :: ps =>
    moduleOf P (P.out.imports.map (resolve avail)) ::
      modulesOf (avail ++ (moduleOf P (P.out.imports.map (resolve avail))).exps) ps

/-- Every signature that a module of `ps` was compiled against names a contract among `avail` or
an export of a module before it. -/
def Resolves : List Export → List Part → Prop
  | _, [] => True
  | avail, P :: ps => (∀ sg ∈ P.out.imports, ∃ e ∈ avail, e.name = sg.name) ∧
      Resolves (avail ++ (moduleOf P (P.out.imports.map (resolve avail))).exps) ps

/-- The meaning of export `e`, entered with its number of argument words in a running world from
an entry that meets its precondition, returns as many words as its signature says. -/
def Export.RetsLen (e : Export) : Prop :=
  ∀ oracle (vs : List UInt64) (h : Flat.Heap) w, vs.length = e.sig.args → w.halted = false →
    e.sig.pre oracle vs h w → (e.mean oracle vs h w).rets.length = e.sig.rets

/-- Export `e` can stand for import `g` of the compiled module `out`, with `k` preserved and `c`
caller-saved register locations (a proof-only predicate). The export carries the name of the
signature the module was compiled against and returns its number of words, and it fits the
registers. Its meaning, bound and precondition read only the bytes lent to it, its meaning leaves
every byte it does not own as it was, and from an entry that meets its precondition it returns the
signature's number of words. The location of each argument word the export reads is live at its
entry in that signature, and its stack with its return address covers the frame of that signature.
The part of its bound that a caller's budget pays is within the bound. Last come three facts of the
signature: its frame and returned words fit x64's limits, its entry live set lies in the
caller-saved locations, and its recorded entry potential pays for the moves of its returned words
and for the part of the export's bound beyond the entry sequence and save stores that a caller's
count of the call includes. -/
structure ImpShape (k c : Nat) (out : Mod.Out) (g : Nat) (e : Export) : Prop where
  sig : ∃ sg, out.imports[g]? = some sg ∧ e.name = sg.name ∧ e.sig.rets = sg.rets
  fits : e.sig.Fits
  /-- the meaning and the bound read only the bytes lent to the export -/
  onLent : e.OnLent
  /-- the precondition reads only the bytes lent to the export -/
  preOnLent : e.PreOnLent
  keeps : e.Keeps
  retsLen : e.RetsLen
  reads : ∀ sg, out.imports[g]? = some sg → ∀ j, j < e.sig.args → e.sig.reads j = true →
    k + Compile.x64Args.getD j 0 ∈ sg.live
  stack : ∀ sg, out.imports[g]? = some sg → (Millipede.X64.frameModel.words k c).frame sg.frame ≤ e.sig.stack
  /-- the import's stack is within the stack its signature records, which the importing module's
  compile counted for it -/
  stackLe : ∀ sg, out.imports[g]? = some sg → e.sig.stack ≤ sg.stack
  fit : ∀ sg, out.imports[g]? = some sg → sg.frame < 2 ^ 24 ∧ sg.rets ≤ 2
  entryLive : ∀ sg, out.imports[g]? = some sg → ∀ x ∈ sg.live, k ≤ x ∧ x < k + c
  /-- each location live at the import's entry is the location of a pair of its entry map -/
  liveMapped : ∀ sg, out.imports[g]? = some sg → ∀ x ∈ sg.live, ∃ p ∈ sg.entry, p.2 = x
  overLe : ∀ oracle vs h w, e.over ≤ e.sig.cost oracle vs h w
  pot : ∀ sg, out.imports[g]? = some sg → ∀ v, sg.pot = some v →
    (Sel.CallOps.resFuel sg.rets : Int) + e.over ≤ Millipede.X64.fpEntry.length + 1 + min k sg.frame + v + sg.rets

/-- An import that can stand for a signature and is lent no byte (proof-only): it owns no byte and
shares no range, as an export of a module whose functions take only words. -/
structure ImpShapeW (k c : Nat) (out : Mod.Out) (g : Nat) (e : Export) : Prop
    extends ImpShape k c out g e where
  /-- the import owns no byte -/
  ownsNone : ∀ args a, ¬ e.sig.Owned args a
  /-- the import is lent no read-only range -/
  sharesNone : ∀ args, e.sig.shared args = []

/-- An import lent no byte reads no byte with its meaning and bound. -/
theorem ImpShapeW.onOwned {k c : Nat} {out : Mod.Out} {g : Nat} {e : Export} (h : ImpShapeW k c out g e) :
    e.OnOwned := h.onLent.onOwned h.sharesNone

/-- An import lent no byte reads no byte with its precondition. -/
theorem ImpShapeW.preOnOwned {k c : Nat} {out : Mod.Out} {g : Nat} {e : Export} (h : ImpShapeW k c out g e) :
    e.PreOnOwned := h.preOnLent.preOnOwned h.sharesNone

/-- The open semantics' import of an import lent no byte is lent no byte. -/
theorem ImpShapeW.lendsNone {k c : Nat} {out : Mod.Out} {g : Nat} {e : Export} (h : ImpShapeW k c out g e) :
    (e.imp k).LendsNone := by
  rintro vs y (⟨r, hr, hin⟩ | ⟨r, hr, -⟩)
  · exact h.ownsNone _ y ⟨r, hr, hin⟩
  · simp [Export.imp, h.sharesNone] at hr

/-- An import lent no byte lends bytes that lie in any blocks. -/
theorem ImpShapeW.lentNone {k c : Nat} {out : Mod.Out} {g : Nat} {e : Export} (h : ImpShapeW k c out g e)
    {vs : List UInt64} {live lent : List Block} : LentIn e vs live lent :=
  LentIn.ofNone (h.ownsNone vs) (h.sharesNone vs)

/-- Each import of a list that can stand for its signature and is lent no byte can stand for it. -/
theorem ImpShapeW.toAll {k c : Nat} {out : Mod.Out} {imps : List Export}
    (h : ∀ g e, imps[g]? = some e → ImpShapeW k c out g e) :
    ∀ g e, imps[g]? = some e → ImpShape k c out g e :=
  fun g e he => (h g e he).toImpShape

/-- The imports of a list whose members are lent no byte are lent no byte. -/
theorem ImpShapeW.lendsNoneAll {k c : Nat} {out : Mod.Out} {imps : List Export}
    (h : ∀ g e, imps[g]? = some e → ImpShapeW k c out g e) :
    ∀ g im, Imp.ofList (imps.map (Export.imp k)) g = some im → im.LendsNone := by
  intro g im him
  obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp k = im := by
    simpa [List.getElem?_map] using him
  exact (h g e he).lendsNone

/-- The stack that the open semantics counts for an import that can stand for a signature covers
the frame of the signature's stub. -/
theorem ImpShape.stack_imp {k c : Nat} {out : Mod.Out} {g : Nat} {e : Export}
    (h : ImpShape k c out g e) {sg : Mod.Sig} (hsg : out.imports[g]? = some sg) :
    (Millipede.X64.frameModel.words k c).frame sg.frame ≤ (e.imp k).stack :=
  Nat.le_trans (h.stack sg hsg) (by simp only [Export.imp]; omega)

/-- The open call of an export of `P` answers on every entry of the export's domain, which is what
the domain is. -/
theorem Part.answers_of_dom {P : Part} {I : List Imp} {j : Nat} {fn : Lin.Fn}
    {oracle : Oracle} {vs : List UInt64} {h : Flat.Heap} {w : World}
    (hd : (P.sig I j fn).pre oracle vs h w) : ∃ o clk, P.answers I j oracle vs h w o clk := hd

end Millipede.Comp.X64
