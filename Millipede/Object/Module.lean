module

public import Millipede.Top.Compile
public import Std.Data.HashMap
public import Millipede.Object.Renumber
public import Millipede.Compile.SigConv
public import Millipede.Core.Iface
public import Millipede.Object.Slack

@[expose] public section

/-!
# Modules compiled one at a time

A program's functions can be grouped into modules, each compiled to its own object from its own
functions and from the signatures of the functions it calls in other modules. The objects are then
linked, so a module whose functions and imported signatures are unchanged is relinked and not
compiled again.

A module numbers its functions by itself. The functions it imports come first, in the order of
their names, and its own functions follow in an order fixed by its own code, in which every
function comes after the functions it calls. A call into another module therefore names the
callee's position among the imports, and the object refers to the callee by the callee's table
name, which is its symbol. A function's numbers in other modules do not enter a module's compile.

The backend reads of a callee only what its signature `Sig` records, and a signature is a function
of the callee's name, its convention `SigConv` and its stack bound alone (`Tgt.sigOf`), as in C. A
caller places argument word `j` in the standard convention's argument register `j`, treats every
argument register as read by the callee, and adds a fixed allowance `entryAllow` for the
instructions that run from the callee's entry before its own ticks pay for them. The module that
defines a function checks that its compiled code fits this signature (`fitsSig`): its entry map
places each argument where the convention does, its result has the convention's number of words and
its entry needs at most the allowance. A change of a function's body therefore never changes how it
is called; it can only make its own module refuse it. The module's compile also needs the options
of the backend.

C calls a function of a module by the function's own code, because every Millipede function
follows the x64 standard convention. A function that is not the entry function and returns at most
two words also gets the global symbol `mpc_` and its name at the same
address, so C names it by an identifier and a C prototype of it is the function's source signature.
A function with more result words is called only from Millipede code.

`compile` runs the backend on one module. Each pass that the whole-program backend runs on every
function, it runs on the module's functions. A pass that looks at a callee looks it up in a view,
which is a Lin program whose first functions are stubs with the frame and returned words of the
imports' signatures. The checks of the whole-program backend are conjunctions of a check of each
function, so the module runs the check of each of its own functions, with the callee's facts taken
from its signature, and refuses when one fails. The module records the signatures of its own
functions as its exports.

`link` takes the modules' objects in any order. It refuses two modules that export one name, an
import that no module exports, a signature a module was compiled against that differs from the one
its module exports, modules that import from one another in a cycle, a number of entry functions
other than one, and modules compiled for another target or with other options. It orders the
modules so that each comes after those it imports from, computes the stack bound from the frame,
the data block and the calls of every function, which each module records beside its exports, and marks the
functions that the entry reaches through calls. It links the object of each marked function and
each module's object of buffers with Millipede's linker, so a function that nothing calls takes no
space in the executable, and writes the executable.
-/

namespace Millipede.Mod

open Lin (Instr)
open RegAlloc (LocMap LiveSets)

/-- The backend signature of a function, which is what a caller in another module reads of it.
Every field but `stack` is a function of `name` and the convention (`Tgt.sigOf`). `rets` is the
number of words it returns, `frame0` its argument area before register allocation and `frame` the
register locations after it, `entry` the locations of its argument words at its entry, `live` the
locations a caller passes, `zeros` the fixed slots, in which every caller passes zero, `pot` the
fixed bound `entryAllow` on the instructions that run from its entry before its ticks pay for them,
rounded up by `sigPot`, `source` the name of the source function it compiles, whose `requires` is
the precondition a caller establishes, and `stack` the bytes of stack that a call of it uses at
most, its return address included: the declared ceiling in an importer's signature and the compiled
bound in the exporter's, which the link checks is at most the importer's. `kinds`, `sizes`, `ret`
and `resSize` are its convention (`SigConv`). This is data. -/
structure Sig where
  name : String
  rets : Nat
  frame0 : Nat
  frame : Nat
  entry : List (Nat × Nat)
  live : List Nat
  zeros : List Nat
  pot : Option Int
  source : String
  stack : Nat
  kinds : List ParamKind := []
  sizes : List Nat := []
  ret : RetWay := .words
  resSize : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- The convention signature `sg` records. -/
def Sig.conv (sg : Sig) : SigConv := ⟨sg.kinds, sg.sizes, sg.ret, sg.resSize⟩

/-- The signature `exp` that a module exports agrees with the signature `imp` that an importer
compiled against: they are equal but for the stack, and the exporter's stack is within the
importer's, which is the stack ceiling the importer's interface declares. This is proof-only. -/
def Sig.Agree (exp imp : Sig) : Prop := { exp with stack := imp.stack } = imp ∧ exp.stack ≤ imp.stack

/-- Agreeing signatures carry one name. -/
theorem Sig.Agree.name {exp imp : Sig} (h : exp.Agree imp) : exp.name = imp.name := by
  rw [← h.1]

/-- The key under which a compiled module records the target and the options of its compile, and
which the link compares with its own, so that every linked module was compiled for the link's
target under exactly the link's options. This is data. -/
structure OptKey where
  /-- the target's name -/
  target : String
  /-- the options of the compile -/
  options : Compile.Options
deriving Repr, DecidableEq, Inhabited

/-- The potential that a signature records for a function that returns `n` words and whose entry
has potential `v`. A caller in another module pays it at the call, and it pays for what the
function's code runs beyond its ticks and beyond the entry sequence and save stores that the
caller's count of the call includes: the entry's potential, at least 0, eight instructions for the
moves of the returned words in the function's return, which the run of an outside caller's call
bounds by the most words a function returns, and the moves of the returned words after the call
beyond one move per word. The sum is rounded up by `slack`. -/
def sigPot (n : Nat) (v : Int) : Int :=
  slack (max v 0 + 8 + ((Sel.CallOps.resFuel n : Int) - n))

/-- The recorded potential pays for the entry's potential, the moves of the returned words in the
return and the moves after the call. -/
theorem over_le_sigPot (n : Nat) (v : Int) :
    (v.toNat : Int) + 8 + Sel.CallOps.resFuel n ≤ sigPot n v + n := by
  have := le_slack (max v 0 + 8 + ((Sel.CallOps.resFuel n : Int) - n))
  unfold sigPot; omega

/-- The argument words of a function of convention `c`: the hidden result address when its result
comes back through memory, then one word per parameter. -/
def _root_.Millipede.SigConv.argWords (c : SigConv) : Nat :=
  (if c.retPtr then 1 else 0) + c.kinds.length

/-- The words a function of convention `c` returns: the result's address when the result comes back
through memory, and otherwise one word per eight bytes of the result. -/
def _root_.Millipede.SigConv.retWords (c : SigConv) : Nat :=
  if c.retPtr then 1 else (c.resSize + 7) / 8

/-- The instructions that a function may run from its entry before its own ticks pay for them,
beyond those a caller's count of the call includes. Every caller adds this fixed allowance at a call,
whatever the callee's body, and the module that defines a function refuses it when its entry needs
more. It is 0, so a function whose ticks pay for its entry before they run costs a caller no more
than the moves of its returned words. -/
def entryAllow : Int := 0

/-- What the assumption ledger of a linked program prints: the program's description, its safety
theorem, its externs, and for each target the source's stack bound and the bounds on the
instructions of reactor step 0 and of every later step. -/
structure Info where
  desc : String
  safeThm : String
  externs : List String
  facts : List (String × Nat × Nat × Nat)
deriving Repr, Inhabited, DecidableEq

/-- The entry function of the module that holds it, data the compiler computes with. -/
structure Top where
  /-- the main statement, with calls numbered as in the module -/
  main : Flat.Tab.Stmt
  /-- the words of the entry function's frame -/
  frame : Nat
  /-- the bytes of the entry function's data block, the program's `mainData` -/
  data : Nat
deriving Repr, Inhabited, DecidableEq

/-- A module of a program as the frontend writes it: the program's and the module's names, its
functions in table form, the table names of the functions outside the module that they call, in
the order of their names, and the modules the imports belong to. A call names import `g` by `g`
and the module's own function `j` by the number of imports plus `j`. The module that holds the
entry function has `top` and `info`, and the entry function then comes after the module's other
functions. -/
structure Src where
  prog : String
  name : String
  fns : List Flat.Tab.Fn
  imports : List String
  deps : List String
  top : Option Top
  info : Option Info
  /-- the declaration that each own function and each import was built from, by table name, for
  the functions the frontend records one of -/
  decls : List (String × Decl) := []
  /-- the convention of each own function, by table name, for the functions the frontend records
  one of -/
  convs : List (String × SigConv) := []
deriving Repr, Inhabited, DecidableEq

/-- The convention that module `s` records for its function named `n`, and the empty one, with
no parameter kinds and the result in words, for a function it records none of. -/
def Src.convOf (s : Src) (n : String) : SigConv := ((s.convs.find? (·.1 == n)).map (·.2)).getD {}

/-- The declaration that module `s` records for its function or import named `n`. -/
def Src.declOf (s : Src) (n : String) : Option Decl := (s.decls.find? (·.1 == n)).map (·.2)

/-- The symbol of the entry function. -/
def entrySym : String := "mp_main"

/-- The Lin functions of the module, in order: each function of the table linearized, and the
entry function last in the module that holds it, as `Lin.linearizeTab` makes them. -/
def Src.lin (s : Src) : List Lin.Fn :=
  s.fns.map Lin.linFn ++
    match s.top with
    | some t => [⟨entrySym, t.frame, Lin.linT t.main 0 ++ [.jmp t.main.len], [], t.data⟩]
    | none => []

/-- The argument words of the module's table functions, in order. -/
def Src.words (s : Src) : Array Nat := (s.fns.map (·.words)).toArray

/-- The number of argument words of function `g` of a view with `base` imports, where `ws` are
the module's `Src.words`: those of the module's function `g - base`, and 0 for an import and for
the entry function, which no function calls. -/
def argWordsAt (ws : Array Nat) (base g : Nat) : Nat :=
  if g < base then 0 else ws.getD (g - base) 0

/-- A compiled module: its objects and what the linker and the compiles of other modules read.
`fobjs` holds one object for each of the module's functions, in order, and `dobj` the module's
constant buffers, so the linker can leave out the object of a function that nothing calls.
`hasMain` says whether the module holds the entry function, `imports` the signatures it was
compiled against, `exports` those of its own functions, in order, and `calls` the table names of the
callees of each of its functions. `opts` names the target and the options of the compile, which
the link compares field by field. -/
structure Out where
  prog : String
  name : String
  opts : OptKey
  hasMain : Bool
  imports : List Sig
  exports : List Sig
  calls : List (List String)
  fobjs : List Obj
  dobj : Obj
  /-- the exports that C may call, each of which gets the C name `cName` of its name -/
  cNames : List String
  info : Option Info
  /-- the declaration that each export was built from, in the order of `exports` -/
  expDecls : List (Option Decl) := []
  /-- the declaration that the module took each import to be, in the order of `imports` -/
  impDecls : List (Option Decl) := []
  /-- the frame after allocation of each export, in the order of `exports`, which only the link reads
  to bound the program's stack -/
  frames : List Nat := []
  /-- the bytes of the data block of each export, in the order of `exports`, which only the link
  reads -/
  datas : List Nat := []
deriving Repr, Inhabited

/-! ## Views -/

/-- The stub of signature `s` in a view: a function without code with the frame `fr` and `s.rets`
returned words. Only the frame and the number of returned words of a callee are read through a
view. -/
def stubOf (fr : Nat) (s : Sig) : Lin.Fn := ⟨s.name, fr, [], List.replicate s.rets (.imm 0), 0⟩

/-- A view of the program for a module with `base` imports: function `g < base` is the stub
`stub g`, and the module's functions `own` follow. Its entry is its last function, which is
the program's entry when the module holds it. -/
def view (base : Nat) (stub : Nat → Lin.Fn) (own : List Lin.Fn) : Lin.Prog :=
  { funs := (List.range base).map stub ++ own, main := base + own.length - 1 }

/-- The stub of function `g` of a view, from the signatures `sigs`, with the frame `fr`. -/
def stubAt (sigs : Nat → Option Sig) (fr : Sig → Nat) (g : Nat) : Lin.Fn :=
  match sigs g with
  | some s => stubOf (fr s) s
  | none => ⟨"", 0, [], [], 0⟩

/-! ## The target -/

/-- What a module's compile needs of a target's backend at its register locations: the
selector and the instruction counts, each from the live sets, with versions that read arrays
built once for a view, the register classes, the cost model, and the linker settings. -/
structure Tgt where
  target : Target
  arch : Asm.Arch
  asm : Asm.Assembler arch
  /-- the preserved and caller-saved register locations -/
  k : Nat
  c : Nat
  cls : RegAlloc.Alloc.Classes
  cls0 : RegAlloc.Alloc.Classes
  /-- whether the backend selects at `(k, c)` at all -/
  guard : Bool
  /-- the largest frame the module's compile accepts -/
  maxFrame : Nat
  /-- the selector of a view, reading the view from the arrays of its tick prefixes, functions,
  frames and returned words, which the caller builds once -/
  selFast : Option LiveSets → Lin.Prog → Array (Array Nat) → Array Lin.Fn → Array Nat → Array Nat →
    Sel.Selector arch
  counts : Option LiveSets → Sel.Counts
  /-- `counts.ins`, reading view `V` from the arrays of its tick prefixes, frames and returned
  words -/
  insFast : Option LiveSets → Array (Array Nat) → Array Nat → Array Nat → Lin.Prog → Sel.InsCount
  /-- the check of the calling convention's arguments on the module's functions from a number,
  with the live sets of its view -/
  argsOk : LiveSets → Nat → List Lin.Fn → Bool
  costModel : CostModel
  linkCfg : String → Nat → Link.Config
  /-- the target and options, which `link` compares -/
  opts : OptKey
  /-- whether C may call an exported function with the signature given -/
  cEntry : Sig → Bool
  /-- the standard convention's entry map of a function with the given number of argument words:
  each pair maps slot `Flat.FR + j` to the location of argument register `j` -/
  abiEntry : Nat → List (Nat × Nat)

/-- The name of the source function that the table function `name` compiles: `name` without the
suffix `#…` that marks an instance of a generic function, and empty for the entry function, which
has no `requires`. -/
def sourceOf (name : String) : String :=
  if name == entrySym then "" else (name.splitOn "#").headD name

/-- The signature of a function named `name` with convention `conv` that uses at most `stack` bytes
of stack, which is all a caller reads of it: the convention's argument area before allocation and the
register locations after it as frames, its argument words in the target's argument registers and all
of them passed, zeros in the fixed slots, the fixed entry allowance and the convention's result
words. -/
def Tgt.sigOf (T : Tgt) (name : String) (conv : SigConv) (stack : Nat) : Sig :=
  let entry := T.abiEntry conv.argWords
  { name, rets := conv.retWords, frame0 := Flat.FR + conv.argWords, frame := T.k + T.c, entry,
    live := entry.map (·.2), zeros := List.range Flat.FR, pot := some (sigPot conv.retWords entryAllow),
    source := sourceOf name, stack, kinds := conv.kinds, sizes := conv.sizes, ret := conv.ret,
    resSize := conv.resSize }

/-- The signatures of the imports `imports`, each with its name, convention and stack ceiling, by
name. -/
def Tgt.importSigs (T : Tgt) (imports : List (String × SigConv × Nat)) : String → Option Sig :=
  fun n => (imports.find? (·.1 == n)).map fun x => T.sigOf x.1 x.2.1 x.2.2

/-- The check of the standard convention's arguments on function `i` of a view with live sets
`lv`, whose code is `fn`: the locations live at its entry lie in the argument locations
`[k, k + c)`, and each of its calls passes every location live at the callee's entry. -/
def argsFn (k c : Nat) (lv : LiveSets) (i : Nat) (fn : Lin.Fn) : Bool :=
  (RegAlloc.liveAt lv i 0).all (fun x => decide (k ≤ x) && decide (x < k + c)) &&
    fn.code.all fun
      | .call g args _ => (RegAlloc.liveAt lv g 0).all fun x => decide (x < args.length)
      | _ => true

/-- The C name of the function named `n`: `mpc_` followed by `n` with each character that is
neither a letter nor a digit replaced by `_`. -/
def cName (n : String) : String := "mpc_" ++ n.map fun ch => if ch.isAlphanum then ch else '_'

/-- Whether C may call a function with signature `s`: it is not the entry function and returns at
most two words, so in `rax rdx`. Its signature places its argument words in C's argument registers,
so a C call enters it as a Millipede call does. -/
def cCallable (s : Sig) : Bool :=
  s.name != entrySym && decide (s.rets ≤ 2)

/-- The x64 entry map of a function with `q` argument words under `k` preserved register locations:
argument word `j` in slot `Flat.FR + j` at the location of C's argument register `j`, for the words
that have one. -/
def x64Entry (k q : Nat) : List (Nat × Nat) :=
  (Compile.abiPins Compile.x64Args Compile.x64Args.length (Flat.FR + q)).map fun (y, x) => (y, k + x)

/-- The exports of `exps` that C may call by their C names under `cEntry`, leaving out every
function whose C name another such function shares. -/
def cNamesOf (cEntry : Sig → Bool) (exps : List Sig) : List String :=
  let own := (exps.filter cEntry).map (·.name)
  own.filter fun n => (own.map cName).count (cName n) == 1

/-- The number of times each string occurs in `l`, added to the counts `m`. -/
def countsOf (m : Std.HashMap String Nat) (l : List String) : Std.HashMap String Nat :=
  l.foldl (fun m x => m.insert x (m.getD x 0 + 1)) m

theorem countsOf_getD (k : String) :
    ∀ (l : List String) (m : Std.HashMap String Nat), (countsOf m l).getD k 0 = m.getD k 0 + l.count k
  | [], _ => by simp [countsOf]
  | x :: xs, m => by
    have ih := countsOf_getD k xs (m.insert x (m.getD x 0 + 1))
    simp only [countsOf, List.foldl_cons] at ih ⊢
    rw [ih, Std.HashMap.getD_insert, List.count_cons]
    by_cases h : x = k <;> simp [h] <;> omega

/-- `cNamesOf` with the C names counted once in a table, which is what the compiled code runs. -/
def cNamesOfFast (cEntry : Sig → Bool) (exps : List Sig) : List String :=
  let own := (exps.filter cEntry).map (·.name)
  let counts := countsOf {} (own.map cName)
  own.filter fun n => counts.getD (cName n) 0 == 1

@[csimp] theorem cNamesOf_eq_fast : @cNamesOf = @cNamesOfFast := by
  funext cEntry exps
  simp only [cNamesOf, cNamesOfFast, countsOf_getD, Std.HashMap.getD_empty, Nat.zero_add]

/-- The objects of the module's functions as C links them: each function's object, in which every
function of `cNames` also has the global symbol of its C name at the same address. -/
def Out.cObjs (m : Out) : List Obj :=
  m.fobjs.map fun ob =>
    let aliases := (ob.symbols.filter fun sy => sy.global && m.cNames.contains sy.name).map
      fun sy => { sy with name := cName sy.name }
    { ob with symbols := ob.symbols ++ aliases }

/-- The x64 backend's part of a module compile under options `o`. It allocates parameters to their argument locations, as the whole-program backend does, and
checks the arguments of each function. -/
def x64Tgt (o : Compile.Options) : Tgt :=
  let k := Compile.x64K o
  let c := Compile.x64C o
  { target := x64Linux, arch := X64.arch, asm := X64.asm, k, c,
    cls := X64.cls k c (Compile.x64Pins o), cls0 := X64.cls k 0,
    guard := !decide (X64.maxK < k),
    maxFrame := 2 ^ 24,
    selFast := fun lvo V T fs _ _ =>
      { X64.selector k c o.sel lvo (P := V) with
        instr := fun P => X64.selInstrArr k c o.sel lvo T fs P }
    counts := fun lvo => X64.counts k c o.sel lvo
    insFast := fun lvo T _ _ V => X64.instrsArr k c o.sel lvo T V
    argsOk := fun lv base p => (p.zipIdx base).all fun x => argsFn k c lv x.2 x.1
    costModel := X64.costModel
    linkCfg := Link.Config.x64Linux
    opts := ⟨"x64-linux", o⟩
    cEntry := cCallable
    abiEntry := x64Entry k }

/-- The module backend of target `t` under options `o`. -/
def Tgt.of? (t : Target) (o : Compile.Options) : Option Tgt :=
  if t.name == x64Linux.name then some (x64Tgt o)
  else none

/-! ## The checks of one function

Each check of the whole-program backend is a conjunction over the functions of a check of one
function. These are those checks, for function `i` of a view. -/

/-- `RegAlloc.wfCheck`'s check of function `i`, whose callees are looked up by `fa`. -/
def wfFn (fa : Nat → Option Lin.Fn) (i : Nat) (fn : Lin.Fn) : Bool :=
  RegAlloc.opsBelow fn.ret fn.frame && fn.code.all (RegAlloc.instrWf fa i fn.frame fn.code.length)

/-- `Live.clobOk`'s check of function `i`. -/
def clobFn (kill : Instr → Nat → Bool) (lv : LiveSets) (rl : Nat → Nat) (P : Lin.Prog) (i : Nat)
    (fn : Lin.Fn) : Bool :=
  RegAlloc.all2 (fun pc ins _ =>
    (RegAlloc.liveAt lv i (pc + 1)).all fun x => !kill ins x || RegAlloc.Live.defsBy rl P ins x)
    0 fn.code fn.code

/-- The live sets of one function at every position, as `Live.compute` computes them, where
`entry g` is the live set at the entry of function `g` and `rl g` its number of returned words. -/
def liveRow (rl : Nat → Nat) (entry : Nat → List Nat) (fn : Lin.Fn) : Array (List Nat) :=
  let code := fn.code.toArray
  RegAlloc.Alloc.liveness ((Array.range code.size).map fun pc =>
    RegAlloc.Alloc.info rl fn entry pc code[pc]!)

/-! ## The passes of one module -/

/-- Allocates the functions `own`, numbered from `base`, with the classes `cl`, as
`Alloc.allocate` does, where the callees below `base` have the entry maps `imp`. A function's
pins follow its argument words, which `cl.words` gives by the function's number in the view, so
an exported function that its module never calls still has its parameters pinned. -/
def allocOwn (rl : Nat → Nat) (cl : RegAlloc.Alloc.Classes) (base : Nat) (imp : Nat → LocMap)
    (own : List Lin.Fn) : Array RegAlloc.Alloc.FnRes := Id.run do
  let ws := cl.words.getD fun _ => 0
  let mut res : Array RegAlloc.Alloc.FnRes := #[]
  for fn in own do
    let entryMaps := fun g => if g < base then imp g else
      ((res[g - base]?).map fun r => r.maps.getD 0 []).getD []
    let entryLive := fun g => (entryMaps g).map (·.1)
    let w := ws (base + res.size)
    let rh := RegAlloc.Alloc.allocFn rl cl false fn entryLive entryMaps w
    let rn := RegAlloc.Alloc.allocFn rl { cl with resReg := fun _ => none, argReg := fun _ => none }
      false fn entryLive entryMaps w
    let r := if cl.c != 0 && Sel.frameW cl.k cl.c rn.fn.frame < Sel.frameW cl.k cl.c rh.fn.frame
      then rn else rh
    res := res.push (if r.fallback && cl.c != 0 then
      RegAlloc.Alloc.allocFn rl cl true fn entryLive entryMaps w else r)
  return res

/-- The live sets of the functions `own`, numbered from `base`, appended to `acc`, which holds
the live sets of every function below. -/
def liveOwn (rl : Nat → Nat) (acc : LiveSets) : List Lin.Fn → LiveSets
  | [] => acc
  | fn :: fs => liveOwn rl (acc.push (liveRow rl (fun g => (acc.getD g #[]).getD 0 []) fn)) fs

/-- One sweep of the potential over the module's functions from `base`, until nothing changes, at
most `fuel` times. -/
def potIter (ins : Sel.InsCount) (rl : Nat → Nat) (costModel : CostModel) (base : Nat) (own : List Lin.Fn) :
    Nat → Sel.Table → Sel.Table
  | 0, T => T
  | fuel + 1, T =>
    let T' := Sel.sweep ins rl costModel base own T
    if T' == T then T else potIter ins rl costModel base own fuel T'

/-- The result of the passes before assembly on one module: the functions after each pass, the
maps of the allocation, the facts of the branch pass, the slots copied at each function's entry,
the live sets and the potentials, all indexed by the function's number in the program. -/
structure Passes where
  /-- after the identity operations -/
  f1 : List Lin.Fn
  /-- after the branch pass -/
  qb : List Lin.Fn
  /-- after the entry copies, which allocation starts from -/
  q : List Lin.Fn
  /-- after allocation -/
  p : List Lin.Fn
  fs : Array (Array (List RegAlloc.Branch.Fact))
  cs : Array (List Nat)
  /-- the slots zeroed at the entry of each of the module's functions, by its number in the module:
  those it reads before writing that hold no argument word -/
  zs : List (List Nat)
  maps : Array (Array LocMap)
  lv : LiveSets
  pot : Sel.Table

/-- Whether option `o` runs the branch pass. -/
def branchesOn (o : Compile.Options) : Bool := o.branches

/-- The branch pass on the module's functions, all or none, with the facts of each function: the
rewritten functions when each passes the checker's check of one function, and otherwise the
functions unchanged with no facts. -/
def branchOwn (base : Nat) (own : List Lin.Fn) :
    List Lin.Fn × Array (Array (List RegAlloc.Branch.Fact)) :=
  let rs := own.map RegAlloc.Branch.rwFn
  let fsR := (Array.replicate base #[]) ++ (rs.map (·.2)).toArray
  let q := rs.map (·.1)
  if RegAlloc.all2 (fun j fn fn' => RegAlloc.Branch.fnOk fsR (base + j) fn fn') 0 own q then (q, fsR)
  else (own, Array.replicate (base + own.length) #[])

/-- The live sets of the view `V'` and its own functions `p`, from `base`: the imports' entries
from their signatures, and the module's computed. -/
def liveOf (sigs : Nat → Option Sig) (base : Nat) (rl : Nat → Nat) (p : List Lin.Fn) : LiveSets :=
  liveOwn rl ((Array.range base).map fun g => match sigs g with
    | some s => #[s.live]
    | none => #[]) p

/-- The maps of an allocation of the module's functions `rs`, from `base`, with the imports' entry
maps from their signatures. -/
def mapsOf (sigs : Nat → Option Sig) (base : Nat) (rs : Array RegAlloc.Alloc.FnRes) :
    Array (Array LocMap) :=
  ((Array.range base).map fun g => match sigs g with
    | some s => #[s.entry]
    | none => #[]) ++ rs.map (·.maps)

/-- The checks of the allocation of the module's functions from `q` to `p` with maps `maps`: that
each allocated function has code, the check of each function, the frame check, the live sets' check
against the module's own code, the well-formedness of the functions before and after allocation, the
clobber check and the frame limit. -/
def allocOk (T : Tgt) (sigs : Nat → Option Sig) (base : Nat) (q p : List Lin.Fn)
    (maps : Array (Array LocMap)) (lv : LiveSets) : Bool :=
  let V := view base (stubAt sigs (·.frame0)) q
  let V' := view base (stubAt sigs (·.frame)) p
  let rl := Lin.natAt V.retLens
  let rl' := Lin.natAt V'.retLens
  let arr := V'.funs.toArray
  let fa := fun g => arr[g]?
  let lmaps := RegAlloc.idMaps lv
  let arq := V.funs.toArray
  RegAlloc.all2 (fun j fn fn' => !fn'.code.isEmpty && wfFn (arq[·]?) (base + j) fn &&
      RegAlloc.fnOk rl maps (base + j) fn fn' &&
      decide (Sel.frameW T.k T.c fn'.frame ≤ fn.frame) &&
      RegAlloc.fnOk rl' lmaps (base + j) fn' fn' &&
      wfFn fa (base + j) fn' &&
      (T.c == 0 || clobFn T.cls.across lv rl' V' (base + j) fn') &&
      decide (fn'.frame ≤ T.maxFrame)) 0 q p

/-- The branch pass on the functions `f1` of a module when option `o` runs it, with the facts of
each function, and otherwise the functions unchanged with no facts. -/
def branchStep (o : Compile.Options) (base : Nat) (f1 : List Lin.Fn) :
    List Lin.Fn × Array (Array (List RegAlloc.Branch.Fact)) :=
  if branchesOn o then branchOwn base f1 else (f1, Array.replicate (base + f1.length) #[])

/-- The check of the branch pass from `f1` to `q` with facts `fs`, and the well-formedness of `q`
in its view. -/
def frontOk (o : Compile.Options) (sigs : Nat → Option Sig) (base : Nat) (f1 q : List Lin.Fn)
    (fs : Array (Array (List RegAlloc.Branch.Fact))) : Bool :=
  let arr := (view base (stubAt sigs (·.frame0)) q).funs.toArray
  RegAlloc.all2 (fun j fn fn' => (!branchesOn o || RegAlloc.Branch.fnOk fs (base + j) fn fn') &&
    wfFn (arr[·]?) (base + j) fn') 0 f1 q

/-- Whether every location live at the entry of each of the `n` functions numbered from `base` is
the location of a pair of the function's entry map, so a function reads at its entry only
locations to which its callers move their argument words. -/
def entryMapped (base n : Nat) (maps : Array (Array LocMap)) (lv : LiveSets) : Bool :=
  (List.range n).all fun j => (RegAlloc.liveAt lv (base + j) 0).all fun x =>
    (RegAlloc.mapOf maps (base + j) 0).any (·.2 == x)

/-- An allocation of the functions `q` of a module with the classes `cl`: the allocated functions,
the maps, the live sets of the allocated functions and whether the checks of `allocOk` and
`entryMapped` accept them. -/
def attempt (T : Tgt) (o : Compile.Options) (sigs : Nat → Option Sig) (base : Nat)
    (q : List Lin.Fn) (cl : RegAlloc.Alloc.Classes) :
    List Lin.Fn × Array (Array LocMap) × LiveSets × Bool :=
  let rl := Lin.natAt (view base (stubAt sigs (·.frame0)) q).retLens
  let imp := fun g => match sigs g with | some s => s.entry | none => []
  let rs := allocOwn rl { cl with copies := o.copies } base imp q
  let p := rs.toList.map (·.fn)
  let lv := liveOf sigs base (Lin.natAt (view base (stubAt sigs (·.frame)) p).retLens) p
  let maps := mapsOf sigs base rs
  (p, maps, lv, allocOk T sigs base q p maps lv && entryMapped base q.length maps lv)

/-- Whether function `fn` starts with a conditional jump, which may be the head of a reactor loop.
-/
def startsJz (fn : Lin.Fn) : Bool :=
  match fn.code[0]? with
  | some (Lin.Instr.jz _ _) => true
  | _ => false

/-- The slots copied at the entry of each function of a view whose own functions `qb`, numbered from
`base`, follow the imports of signatures `sigs`, where function `g` passes `ws g` argument words:
the copies that `Alloc.copiesFn` chooses under the classes `cl` from the live sets of `qb`. -/
def copiesOwn (cl : RegAlloc.Alloc.Classes) (ws : Nat → Nat) (sigs : Nat → Option Sig) (base : Nat)
    (qb : List Lin.Fn) : Array (List Nat) :=
  let lv := liveOf sigs base (Lin.natAt (view base (stubAt sigs (·.frame0)) qb).retLens) qb
  Array.replicate base [] ++
    ((qb.zipIdx base).map fun (fn, i) => RegAlloc.Alloc.copiesFn cl (ws i) (lv.getD i #[]) fn).toArray

/-- The slots that each of the functions `qb`, numbered from `base`, reads before writing them and
in which no caller passes an argument word, where function `g` passes `ws g` argument words: the
slots live at its entry, from the live sets of `qb`, that are fixed slots or lie past its argument
words. Every call passes zero in the fixed slots and in the slots past the callee's argument
words, and the program starts the entry function in a frame of zeros, so a zero written to these
slots at a function's entry changes nothing, and after the allocation only argument words are live
at its entry. -/
def zerosOwn (sigs : Nat → Option Sig) (base : Nat) (ws : Nat → Nat) (qb : List Lin.Fn) :
    List (List Nat) :=
  let lv := liveOf sigs base (Lin.natAt (view base (stubAt sigs (·.frame0)) qb).retLens) qb
  (List.range qb.length).map fun j =>
    (RegAlloc.liveAt lv (base + j) 0).filter fun y => decide (y < Flat.FR) || decide (ws (base + j) ≤ y)

/-- The instructions at the entry of function `j` of the functions `qb`, numbered from `base`, which
is `fn`: the zeros of the slots `zs[j]`, then the copies of the slots `cs`. A function that starts
with a conditional jump gets none. -/
def entryPre (base : Nat) (cs : Array (List Nat)) (zs : List (List Nat)) (j : Nat) (fn : Lin.Fn) :
    List Instr :=
  if startsJz fn then [] else
    RegAlloc.EntryCopy.zeroPre true zs j fn ++ RegAlloc.EntryCopy.copyPre (cs.getD (base + j) []) fn

/-- The functions `qb`, numbered from `base`, with the instructions of `entryPre` at their
entries. -/
def withCopies (base : Nat) (cs : Array (List Nat)) (zs : List (List Nat)) (qb : List Lin.Fn) :
    List Lin.Fn :=
  qb.mapIdx fun j fn => RegAlloc.EntryCopy.fnWith (entryPre base cs zs j fn) fn

/-- The slots in which function `g` of a view with `base` imports zeroes at its entry: those its
signature in `sigs` records for an import, and `zs[g - base]` for one of the module's own. -/
def zerosAtView (sigs : Nat → Option Sig) (base : Nat) (zs : List (List Nat)) (g : Nat) : List Nat :=
  if g < base then ((sigs g).map (·.zeros)).getD [] else zs.getD (g - base) []

/-- Every call of the functions `fns` passes zero in each slot that its callee zeroes at its entry,
by `zt`, as the immediate `0` or by passing fewer words. -/
def callsPassZeros (zt : Nat → List Nat) (fns : List Lin.Fn) : Bool :=
  fns.all fun fn => fn.code.all fun
    | .call g args _ => (zt g).all fun y => args.getD y (.imm 0) == .imm 0
    | _ => true

/-- The potentials of the allocated functions `p` of a module with live sets `lv`. -/
def potOf (T : Tgt) (sigs : Nat → Option Sig) (base : Nat) (p : List Lin.Fn) (lv : LiveSets) :
    Sel.Table :=
  let V' := view base (stubAt sigs (·.frame)) p
  let C := T.insFast (some lv) (Sel.ticksOf V') V'.frames V'.retLens V'
  let T0 : Sel.Table := ((Array.range base).map fun g => match sigs g with
      | some s => #[s.pot]
      | none => #[]) ++ (p.map fun fn => Array.replicate fn.code.length none).toArray
  potIter C (Lin.natAt V'.retLens) T.costModel base p (p.length + 64) T0

/-- The passes of the backend on one module, up to the budget's potentials, with the module's
functions `own` before any pass, where function `g` of the view passes `ws g` argument words.
After the branch pass each function copies at its entry the parameters that a call would destroy
in their argument locations and writes a zero to each slot it reads before writing that holds no
argument word, once every call of the module passes zero in those slots of its callee. Allocation is tried with the
classes `T.cls` and then `T.cls0`, and the module is refused when the checks fail for both. -/
def passes (T : Tgt) (o : Compile.Options) (sigs : Nat → Option Sig) (base : Nat)
    (ws : Nat → Nat) (own : List Lin.Fn) : Except String Passes := do
  let f1 := if o.idOps then own.map RegAlloc.idOpsFn else own
  let qf := branchStep o base f1
  unless frontOk o sigs base f1 qf.1 qf.2 do
    throw s!"module: the branch pass or the well-formedness check refuses a function"
  let cs := copiesOwn T.cls ws sigs base qf.1
  let zs := zerosOwn sigs base ws qf.1
  unless callsPassZeros (zerosAtView sigs base zs) qf.1 do
    throw s!"module: a call passes a word in a slot that its callee zeroes at its entry"
  let q := withCopies base cs zs qf.1
  let a := attempt T o sigs base q { T.cls with words := some ws }
  let a ← if a.2.2.2 then pure a else
    let a := attempt T o sigs base q T.cls0
    if a.2.2.2 then pure a
    else throw s!"module: the allocation of a function fails its check"
  pure { f1, qb := qf.1, q, p := a.1, fs := qf.2, cs, zs, maps := a.2.1, lv := a.2.2.1,
         pot := potOf T sigs base a.1 a.2.2.1 }

/-- The signatures that the module `s` imports, looked up by name in `sigs`, or the refusal
naming one that is missing. -/
def importSigs (s : Src) (sigs : String → Option Sig) : Except String (List Sig) :=
  s.imports.mapM fun n => if n == entrySym then throw s!"module {s.name}: imports the entry function" else
    match sigs n with
    | some sg => if sg.name == n then pure sg
      else throw s!"module {s.name}: the signature of {n} does not match"
    | none => throw s!"module {s.name}: no signature for {n}"

/-! ## Names in objects

Selection names function number `i` of a view by `Sel.fnSym i` and the constant buffer of the
extern call at position `pc` by `Sel.dataSym i pc`. A module's object names every function by its
table name instead and every buffer by the module's name with its function's own number, so the
names of an object depend only on the module. -/

/-- The object `o` with every symbol and every relocation's symbol renamed by `f`. -/
def _root_.Millipede.Obj.rename (f : String → String) (o : Obj) : Obj :=
  { o with symbols := o.symbols.map fun s => { s with name := f s.name },
           relocs := o.relocs.map fun r => { r with sym := f r.sym } }

/-- Renaming the names of `o` by `f` and then by `g` gives them back. -/
def renameOk (f g : String → String) (o : Obj) : Bool :=
  o.symbols.all (fun s => g (f s.name) == s.name) && o.relocs.all (fun r => g (f r.sym) == r.sym)

/-- The renaming by the map `m`, which keeps a name it does not map. -/
def byMap (m : Std.HashMap String String) (n : String) : String := m.getD n n

/-- The characters before the first `_` of a list and those after it. -/
def splitUS : List Char → List Char × List Char
  | [] => ([], [])
  | c :: r => if c = '_' then ([], r) else ((c :: (splitUS r).1), (splitUS r).2)

/-- The number `g` of a name `Sel.fnSym g`. -/
def fnNum? (s : String) : Option Nat :=
  match s.toList with
  | 'm' :: 'p' :: '_' :: 'f' :: r => (String.ofList r).toNat?.filter fun g => Sel.fnSym g == s
  | _ => none

/-- The numbers `i` and `pc` of a name `Sel.dataSym i pc`. -/
def dataNum? (s : String) : Option (Nat × Nat) :=
  match s.toList with
  | 'm' :: 'p' :: '_' :: 'd' :: r =>
    match (String.ofList (splitUS r).1).toNat?, (String.ofList (splitUS r).2).toNat? with
    | some i, some pc => if Sel.dataSym i pc == s then some (i, pc) else none
    | _, _ => none
  | _ => none

/-- The renaming from the names that selection gives to the names of the object of module `mod`
with `base` imports: function `g` of the view becomes `names[g]`, the buffer
`Sel.dataSym (base + j) pc` becomes `mod$d<j>_<pc>`, and every other name is kept. -/
def fwdName (mod : String) (base : Nat) (names : Array String) (s : String) : String :=
  match fnNum? s with
  | some g => names[g]?.getD s
  | none =>
    match dataNum? s with
    | some (i, pc) => s!"{mod}$d{i - base}_{pc}"
    | none => s

/-- The names of the symbols and relocations of `o`. -/
def _root_.Millipede.Obj.names (o : Obj) : List String :=
  o.symbols.map (·.name) ++ o.relocs.map (·.sym)

/-- No function of `fns` calls a C function. Millipede's linker resolves no C symbol and computes the
stack bound from frames and callees alone, so a module it links refuses every C call. -/
def noCCalls (fns : List Lin.Fn) : Bool := fns.all fun f => f.code.all (!·.isCCall)

/-- The callees of a function. -/
def callees (fn : Lin.Fn) : List Nat :=
  fn.code.filterMap fun | .call g _ _ => some g | _ => none

/-- The map of a list of pairs, in which a later pair wins. -/
def mapOfList {β : Type} (l : List (String × β)) : Std.HashMap String β :=
  l.foldl (fun m (k, v) => m.insert k v) {}

/-- The largest stack in bytes that a module's compile accepts for a function, so that the stack
of every exported function fits below the top of the address space with room to place it. -/
def maxStack : Nat := 2 ^ 47

/-- The stack each function of a module uses at most in bytes, by function number, under the frame
model `frameModel`: an import counts its signature's `stack` rounded up to whole words, and each of
the module's functions `p` counts its frame, its data block and its deepest callee. -/
def stacksOf (frameModel : FrameModel) (imps : List Sig) (p : List Lin.Fn) : List Nat :=
  Lin.needsFrom frameModel (imps.map fun sg => 8 * ((sg.stack - 1) / 8 + 1)) p

/-- The signatures a module exports, from its own functions `own`, with the stacks `stk` and the
conventions `conv` by name, numbered from `base`: each is `T.sigOf` of its name and convention with
its compiled stack. -/
def expsOf (T : Tgt) (base : Nat) (own : List Lin.Fn) (stk : List Nat) (conv : String → SigConv) :
    List Sig :=
  own.zipIdx base |>.map fun (fo, i) => T.sigOf fo.name (conv fo.name) (stk.getD i 0)

/-- Whether the compiled function `fp`, number `i` of the passes `ps` with the potentials `N`,
which takes `ws` words, fits its signature `sg` under `k` preserved and `c` argument register
locations. The entry function (`top`), which no function calls, has an empty entry map. Any other
function takes the fixed words and the convention's argument words, returns the convention's
number of words, has each pair of its entry map among the convention's, takes at least the frame
words of the signature, so its stack covers what a caller's view counts for it, and needs at most
the allowance `entryAllow` at its entry. -/
def fitsSig (k c : Nat) (top : Bool) (ps : Passes) (N : Sel.Cert) (i ws : Nat) (fp : Lin.Fn)
    (sg : Sig) : Bool :=
  if top then (RegAlloc.mapOf ps.maps i 0).isEmpty else
  ws == Flat.FR + sg.conv.argWords && fp.ret.length == sg.rets &&
    (RegAlloc.mapOf ps.maps i 0).all (sg.entry.contains ·) &&
    decide (Sel.frameW k c sg.frame ≤ Sel.frameW k c fp.frame) &&
    (match N i 0 with
      | some v => decide (v ≤ entryAllow)
      | none => false)

/-- The names that program `P` defines. -/
def _root_.Millipede.Asm.Prog.defNames {A : Asm.Arch} (P : Asm.Prog A) : List String :=
  P.funs.map (·.name) ++ P.data.map (·.1) ++ P.bss.map (·.1)

/-- Assembles the part `part` of module `mod` into an object that exports every name it defines,
and renames the object by `fwd` after checking that the renaming is one to one on its names. -/
def asmPart (T : Tgt) (mod : String) (fwd : String → String) (part : Asm.Prog T.arch) :
    Except String Obj := do
  let obj ← Asm.assembleObj T.asm part.defNames part
  let back := byMap (mapOfList (obj.names.map fun n => (fwd n, n)))
  unless renameOk fwd back obj do
    throw s!"module {mod}: two functions or buffers would get one name"
  pure (obj.rename fwd)

/-- The part of a module that holds its constant buffers `data`. -/
def dataPart {A : Asm.Arch} (data : List (String × List UInt8)) : Asm.Prog A :=
  { funs := [], data, main := 0, bss := [] }

/-- Selects, checks the budget of and assembles the functions of module `s` after its passes `ps`,
against the imported signatures `imps`, into one object for each function and one for the
module's buffers, each exporting every name it defines, and names the callees of
each function, where `exps` are the module's exports. -/
def emit (T : Tgt) (s : Src) (imps : List Sig) (ps : Passes) (exps : List Sig) :
    Except String ((List Obj × Obj) × List (List String)) := do
  let base := imps.length
  let impA := imps.toArray
  let sigs := fun g => impA[g]?
  let V' := view base (stubAt sigs (·.frame)) ps.p
  let lvo := some ps.lv
  let tk := Sel.ticksOf V'
  let fsA := V'.funs.toArray
  let frs := V'.frames
  let rls := V'.retLens
  let D := T.selFast lvo V' tk fsA frs rls
  -- selection
  let sel ← (ps.p.zipIdx base).mapM fun (fn, i) => Sel.selFn D V' i fn
  -- the budget
  let C := T.insFast lvo tk frs rls V'
  let rl' := Lin.natAt V'.retLens
  let N := ps.pot.get
  unless Sel.funsOk C rl' T.costModel N base ps.p do
    throw s!"module {s.name}: the selected code needs more instructions per reactor step than the cost model charges"
  if s.top.isSome then
    unless (match N V'.main 0 with
        | some v => decide (((T.counts lvo).entry V' : Int) + v ≤ 0)
        | none => false) do
      throw s!"module {s.name}: the entry's code exceeds the cost model"
  unless T.argsOk ps.lv base ps.p do
    throw s!"module {s.name}: under the calling convention a function reads a location at entry that is no argument location or that a call does not pass: {((ps.p.zipIdx base).filter fun x => !T.argsOk ps.lv x.2 [x.1]).map (·.1.name)}"
  let names := (imps.map (·.name) ++ exps.map (·.name)).toArray
  let fwd := fwdName s.name base names
  let fobjs ← sel.mapM fun r => asmPart T s.name fwd { funs := [r.1], data := [], main := 0, bss := [] }
  let dobj ← asmPart T s.name fwd (dataPart (sel.flatMap (·.2)))
  let nameAt := fun g => names[g]?.getD ""
  pure ((fobjs, dobj), ps.p.map fun fn => (callees fn).map nameAt)

/-- Compiles module `s` for the target `T` under options `o`, with the signatures `sigs` of the
functions it imports, accepting the calls of C functions that `cOk` accepts. It runs the backend's
passes on the module's functions, selects and assembles them into one object for each function and
one for the module's buffers, checks the budget of each function against the recorded bounds of its
callees, and records the exports and the names of those that C may call. -/
def compileCalls (T : Tgt) (o : Compile.Options) (cOk : List Lin.Fn → Bool) (s : Src)
    (sigs : String → Option Sig) : Except String Out := do
  unless T.guard do throw "module: the backend does not select at these register locations"
  let imps ← importSigs s sigs
  if s.lin.isEmpty then throw s!"module {s.name}: no functions"
  unless s.words.all (Flat.FR ≤ ·) do
    throw s!"module {s.name}: a function records fewer argument words than the fixed slots, so its zeros at entry would cover its arguments"
  -- only the signatures of the imports are read, by their number in the view
  let ws := s.words
  let ps ← passes T o (imps.toArray[·]?) imps.length (argWordsAt ws imps.length) s.lin
  unless cOk ps.p do
    throw s!"module {s.name}: a call of a C function that the module does not declare or that Millipede's linker would have to resolve"
  let exps := expsOf T imps.length s.lin
    (stacksOf (T.target.frameModel.words T.k T.c) imps ps.p) s.convOf
  unless exps.all (fun sg => decide (sg.stack ≤ maxStack)) do
    throw s!"module {s.name}: the stack of {(exps.filter (fun sg => decide (maxStack < sg.stack))).map (·.name)} exceeds 2^47 bytes"
  let unfit := ((exps.zip ps.p).zipIdx).filter fun ((sg, fp), j) =>
    !fitsSig T.k T.c (s.top.isSome && j + 1 == ps.p.length) ps ps.pot.get (imps.length + j) (ws.getD j 0) fp sg
  unless unfit.isEmpty do
    throw s!"module {s.name}: the compiled code of {unfit.map (·.1.1.name)} does not fit the signature its type gives: other argument or result words, an argument away from its C argument register at entry, or more instructions at entry than the allowance"
  let ((fobjs, dobj), calls) ← emit T s imps ps exps
  pure { prog := s.prog, name := s.name, opts := T.opts,
         hasMain := s.top.isSome,
         imports := imps, exports := exps, calls, fobjs, dobj, cNames := cNamesOf T.cEntry exps, info := s.info,
         expDecls := exps.map fun sg => s.declOf sg.name, impDecls := s.imports.map s.declOf,
         frames := ps.p.map (·.frame), datas := ps.p.map (·.data) }

/-- Compiles module `s` for Millipede's linker, which resolves no symbol outside the modules, so the
module calls no C function. -/
def compile (T : Tgt) (o : Compile.Options) (s : Src) (sigs : String → Option Sig) :
    Except String Out :=
  compileCalls T o noCCalls s sigs

/-! ## Linking -/

/-- The stack bound of the linked program in bytes under the frame model `frameModel`: the needs of
the functions whose frames and callees `fc` gives and whose data blocks `data` gives, at the entry
`main`. -/
def stackOf (frameModel : FrameModel) (fc : List (Nat × List Nat)) (data : List Nat) (main : Nat) :
    Nat :=
  (Lin.needs frameModel ((fc.zip data).map fun ((fr, cs), d) =>
    (⟨"", fr, cs.map (.call · [] 0), [], d⟩ : Lin.Fn))).getD main 0

/-- The modules of `ms` in an order in which each comes after the modules it imports from, where
`owner n` is the module that exports the name `n`, or `none` when they import from one another in
a cycle. -/
def orderMods (ms : Array Out) (owner : String → Option Nat) : Option (List Nat) :=
  let deps := ms.map fun m => (m.imports.filterMap fun s => owner s.name).eraseDups
  go ms.size (List.range ms.size) [] deps
where
  go : Nat → List Nat → List Nat → Array (List Nat) → Option (List Nat)
    | _, [], acc, _ => some acc.reverse
    | 0, _, _, _ => none
    | fuel + 1, rest, acc, deps =>
      match rest.find? fun i => (deps[i]?.getD []).all (acc.contains ·) with
      | some i => go fuel (rest.erase i) (i :: acc) deps
      | none => none

/-- The exported names of the modules `ms`, each with the number of its module and its
signature. -/
def expList (ms : List Out) : List (String × (Nat × Sig)) :=
  (ms.zipIdx).flatMap fun (m, i) => m.exports.map fun s => (s.name, (i, s))

/-- Whether each module of `ms` comes after the modules it imports from, where `owner n` is the
module that exports the name `n`. -/
def inOrder (ms : List Out) (owner : String → Option Nat) : Bool :=
  (ms.zipIdx).all fun (m, i) => m.imports.all fun s => (owner s.name).any (· < i)

/-- The functions of the modules `ms` in order, each with the names of its callees. -/
def fnsOf (ms : List Out) : List (Sig × List String) := ms.flatMap fun m => m.exports.zip m.calls

/-- The frame and the data block of each function of the modules `ms`, in the order of `fnsOf`. -/
def framesOf (ms : List Out) : List (Nat × Nat) := ms.flatMap fun m => m.frames.zip m.datas

/-- The numbers of the functions `fns` by name. -/
def idxOf (fns : List (Sig × List String)) : Std.HashMap String Nat :=
  mapOfList ((fns.map (·.1.name)).zipIdx)

/-- The frame of each of the functions `fns`, from `frames`, and its callees. -/
def fcOf (fns : List (Sig × List String)) (frames : List Nat) : List (Nat × List Nat) :=
  let idx := idxOf fns
  (fns.zip frames).map fun ((_, cs), fr) => (fr, cs.map fun n => idx.getD n 0)

/-- The functions that function `main` reaches through the callees `fc`, marked from the last
function down, which is exact when every callee comes before its caller. -/
def reachMarks (fc : List (Nat × List Nat)) (main : Nat) : Array Bool :=
  let fa := fc.toArray
  (List.range fa.size).reverse.foldl
    (fun k i => if k[i]?.getD false then
        ((fa[i]?.map (·.2)).getD []).foldl (fun k g => k.set! g true) k
      else k)
    ((Array.replicate fa.size false).set! main true)

/-- Whether function `i` is marked. It is a separate function so that the marks are computed once
when `reachFc` is applied, and not again at each call of the predicate. -/
@[noinline] def markedAt (marks : Array Bool) (i : Nat) : Bool := marks[i]?.getD false

/-- Whether each function is reached from `main`, as a predicate on function numbers. -/
def reachFc (fc : List (Nat × List Nat)) (main : Nat) : Nat → Bool :=
  markedAt (reachMarks fc main)

theorem markedAt_reachMarks (fc : List (Nat × List Nat)) (main : Nat) :
    markedAt (reachMarks fc main) = reachFc fc main := rfl

/-- `keep` keeps `main`, and every callee of a kept function comes before it and is kept. -/
def keepFcOk (fc : List (Nat × List Nat)) (keep : Nat → Bool) (main : Nat) : Bool :=
  keep main && decide (main < fc.length) &&
    fc.zipIdx.all fun x => !keep x.2 || x.1.2.all fun g => decide (g < x.2) && keep g

/-- Whether the function named `n` is kept, given the numbers `idx` of the functions by name. It
is a separate function so that `keptName` builds the table once. -/
@[noinline] def keptIn (idx : Std.HashMap String Nat) (keep : Nat → Bool) (n : String) : Bool :=
  match idx[n]? with
  | some G => keep G
  | none => false

/-- Whether the function named `n` among `fns` is kept. -/
def keptName (fns : List (Sig × List String)) (keep : Nat → Bool) : String → Bool :=
  keptIn (idxOf fns) keep

theorem keptIn_idxOf (fns : List (Sig × List String)) (keep : Nat → Bool) :
    keptIn (idxOf fns) keep = keptName fns keep := rfl

/-- The objects of the modules `ms` that the link keeps: the object of each kept function, and
each module's object of buffers. -/
def keptObjs (kept : String → Bool) (ms : List Out) : List Obj :=
  ms.flatMap fun m => m.fobjs.filter (fun o => o.symbols.any fun sy => kept sy.name) ++ [m.dobj]

/-- The objects of the functions of the modules `ms` that the link leaves out. -/
def droppedObjs (kept : String → Bool) (ms : List Out) : List Obj :=
  ms.flatMap fun m => m.fobjs.filter fun o => !(o.symbols.any fun sy => kept sy.name)

/-- The checks of the link of the compiled modules `ms` for target `T` that do not depend on the
modules' order. Every module was compiled for `T` under its options from one program and has a
list of callees, a frame and a data block for each function, exactly one module holds the entry
function, no two modules export one name, each import names an export of the same name and
convention whose compiled stack is at most the stack the import was taken to use, which returns at
most two words, and the declaration that each import was taken to be is the
one its export was built from. -/
def linkChecks (T : Tgt) (ms : List Out) : Except String Unit := do
  let some first := ms.head? | throw "link: no modules"
  unless (ms.all fun m => m.opts == T.opts && m.prog == first.prog && m.exports.length == m.calls.length &&
      m.frames.length == m.exports.length && m.datas.length == m.exports.length) do
    throw "link: modules of different programs, or compiled with other options"
  unless (ms.filter (·.hasMain)).length == 1 do
    throw "link: not exactly one module holds the entry function"
  unless Link.namesNodup ((expList ms).map (·.1)) do throw "link: two modules export one name"
  let exps := mapOfList (expList ms)
  for m in ms do
    for s in m.imports do
      match exps[s.name]? with
      | none => throw s!"link: no module exports {s.name}, which {m.name} imports"
      | some (_, s') =>
        unless { s' with stack := s.stack } == s && decide (s'.stack ≤ s.stack) do
          throw s!"link: {m.name} was compiled against a signature of {s.name} with another convention or less stack than its module exports"
        unless decide (s.rets ≤ 2) do
          throw s!"link: {m.name} imports {s.name}, which returns more than two words"
  let declOf := mapOfList (ms.flatMap fun m => (m.exports.zip m.expDecls).map fun (sg, d) => (sg.name, d))
  match (ms.flatMap fun m => ((m.imports.zip m.impDecls).filter fun (sg, d) =>
      (declOf[sg.name]?).getD none != d).map fun (sg, _) => (m.name, sg.name)).head? with
  | some (mn, n) =>
    throw s!"link: {mn} was built against a declaration of {n} other than the one its exporting module was built from"
  | none => pure ()

/-- The number of the module of `ms` that exports the name `n`. -/
def ownerIn (ms : List Out) (n : String) : Option Nat := ((mapOfList (expList ms))[n]?).map (·.1)

/-- Links the compiled modules `ms` for target `T` in the given order, as the module documentation
describes, and returns the image. It runs the checks of `linkChecks` and checks that each module
comes after the modules it imports from. -/
def linkInOrder (T : Tgt) (ms : List Out) : Except String Image := do
  linkChecks T ms
  unless inOrder ms (ownerIn ms) do
    throw "link: a module comes before a module it imports from"
  -- the functions in the order of the modules, and their numbers in the linked program
  let fns := fnsOf ms
  let idx := idxOf fns
  let some main := idx[entrySym]? | throw "link: no entry function"
  let fc := fcOf fns ((framesOf ms).map (·.1))
  let marks := reachMarks fc main
  let keep := markedAt marks
  unless keepFcOk fc keep main do throw "link: a function calls one that comes after it"
  let kept := keptIn idx keep
  let objs := keptObjs kept ms
  unless Link.namesNodup (objs.flatMap fun o => o.symbols.map (·.name)) do
    throw "link: two objects define one name"
  let names := objs.flatMap fun o => o.symbols.map (·.name)
  unless (droppedObjs kept ms).all (·.symbols.all fun sy => !names.contains sy.name) do
    throw "link: a function left out of the link has the name of a linked object"
  let stack := stackOf (T.target.frameModel.words T.k T.c) fc ((framesOf ms).map (·.2)) main
  Link.link (T.linkCfg entrySym stack) objs

/-- The modules of `ms` in the order that `orderMods` finds, in which each comes after the modules
it imports from. -/
def orderOuts (ms : List Out) : Except String (List Out) :=
  match orderMods ms.toArray (ownerIn ms) with
  | some ord => pure (ord.map fun i => ms.toArray[i]!)
  | none => throw "link: the modules import from one another in a cycle"

/-- Links the compiled modules `ms` for target `T`, taken in any order, and returns the image. When
each module comes after the modules it imports from, this is `linkInOrder` on `ms`; otherwise the
link runs the checks of `linkChecks` and links the modules in the order of `orderOuts`. -/
def linkImage (T : Tgt) (ms : List Out) : Except String Image :=
  if inOrder ms (ownerIn ms) then linkInOrder T ms else do
    linkChecks T ms
    linkInOrder T (← orderOuts ms)

/-- Links the compiled modules and writes the executable file. -/
def link (T : Tgt) (ms : List Out) : Except String (List UInt8) := do
  let img ← linkImage T ms
  T.target.fmt.write img

/-! ## The program the modules make together

The functions of the modules, one module after another and with each call renumbered into that
numbering, form one Lin program. The driver checks that it renumbers the linearized program, and
the proofs compare the modules' compiles with it. -/

/-- The renumbering of a module's own numbers into the numbers of the program the modules make
together, for a module whose imports `imps` are the functions `idx` names, whose first own
function is number `off` of that program. -/
def atOf (idx : Std.HashMap String Nat) (imps : List String) (off : Nat) : Nat → Nat :=
  let impA := (imps.map fun n => idx.getD n 0).toArray
  fun g => if g < imps.length then impA[g]?.getD 0 else off + (g - imps.length)

/-- The numbers of the functions in the program the modules `srcs` make together, with the first
function of `srcs` at `off` and the functions before it numbered by `idx`: for each module, the
number of its first function and its renumbering, and the numbers of the functions by name. -/
def layout : List Src → Nat → Std.HashMap String Nat → List (Nat × (Nat → Nat)) × Std.HashMap String Nat
  | [], _, idx => ([], idx)
  | s :: ss, off, idx =>
    let ns := s.lin.map (·.name)
    let r := layout ss (off + ns.length) ((ns.zipIdx off).foldl (fun m (n, i) => m.insert n i) idx)
    ((off, atOf idx s.imports off) :: r.1, r.2)

/-- The functions `fns` of the modules `srcs`, one list for each module in that module's numbering,
renumbered into the program the modules make together: each module's functions follow those of the
modules before it, and a call names its callee's number in this program. A function keeps the name
of the function of `Src.lin` at its position. With them come the numbers of the functions by
name. -/
def renumber (srcs : List Src) (fns : List (List Lin.Fn)) : List Lin.Fn × Std.HashMap String Nat :=
  let r := layout srcs 0 {}
  (((srcs.zip fns).zip r.1).flatMap fun ((s, own), (_, at_)) =>
    (own.zip (s.lin.map (·.name))).map fun (f, n) => f.renN at_ n, r.2)

end Millipede.Mod
