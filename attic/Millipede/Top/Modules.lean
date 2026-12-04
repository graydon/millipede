module

public import Millipede.Opt.SiteLe
public import Millipede.Object.ModuleFile
public import Millipede.Top.Driver
public import Millipede.Object.Renumber

@[expose] public section

/-!
# A program compiled module by module

`Mod.split` divides a lowered program into modules. It is given the module of each function of
the program's table, and the module of the program itself, which holds the entry function. It
orders the modules so that each comes after the modules whose functions it calls, and refuses a
program whose modules call one another in a cycle or whose own module's functions are called from
another module. Each module gets the table names of the functions it calls in other modules, in
the order of their names, and its own functions in an order that depends only on them: a function
comes after its callees, and otherwise the functions follow the order of their names. The calls
are renumbered to the module's own numbers, so a module's unit depends only on its own functions
and the names it imports.

`Mod.privatize` gives a module a private copy of each function of another module that it calls
and that the inliner may inline, which is a function declared `inline` that a call still names
after the Core passes. The module then calls its copy, so its object does not call the defining
module for that function. A copy is named `f%M` after the function `f` and the module `M`.

`compileModular o mod p t` runs the Core passes of `o` on `p` at the target's models, lowers it,
makes the private copies, splits it, compiles the modules in order, each against the signatures
that the modules before it export, and links them. Before it compiles, `Mod.foldCheck` checks
that the linearized program renumbers into the program the modules make together, read backwards
so that a copy is numbered as the function it copies. It is the pipeline that
`#mp_emit_modules`, `mpc --module` and `mpc --link` run through files, with the units of each
target made at that target's cost model (`Entry.optimized`).
-/

namespace Millipede

namespace Flat.Tab

/-- The callees of a statement, in order, with repetitions. -/
def Stmt.calls : Stmt → List Nat
  | .seq a b | .ite _ a b | .while a _ b => a.calls ++ b.calls
  | .call g _ _ => [g]
  | _ => []

end Flat.Tab

namespace Mod

/-- The modules in the order of compilation: each after the modules it calls into, given by
`deps`, taking among the modules ready at each point the first of `ms`. It refuses a cycle. -/
def order (ms : List String) (deps : String → List String) : Except String (List String) :=
  go ms.length ms []
where
  go : Nat → List String → List String → Except String (List String)
    | _, [], acc => .ok acc.reverse
    | 0, _, _ => .error "modules: the modules call one another in a cycle"
    | fuel + 1, rest, acc =>
      match rest.find? fun m => (deps m).all (acc.contains ·) with
      | some m => go fuel (rest.erase m) (m :: acc)
      | none => .error "modules: the modules call one another in a cycle"

/-- The functions `fs` of one module, given by their numbers, ordered so that each comes after
the functions of the module that it calls, and otherwise in the order of their names. `calls i`
are the callees of function `i` and `name i` its name. -/
def ownOrder (name : Nat → String) (calls : Nat → List Nat) (fs : List Nat) : List Nat := Id.run do
  let inMod : Std.HashMap Nat Unit := fs.foldl (fun m i => m.insert i ()) {}
  let byName := fun (l : List Nat) => (l.toArray.qsort fun a b => name a < name b).toList
  let mut done : Std.HashMap Nat Unit := {}
  let mut out : Array Nat := #[]
  -- a walk pops each function once and reads each call once, so this bounds its steps
  let fuel := fs.length + (fs.flatMap calls).length + 1
  for r in byName fs do
    -- a depth-first walk with an explicit stack of (function, callees still to visit)
    let mut stack : List (Nat × List Nat) := []
    if !done.contains r then
      done := done.insert r ()
      stack := [(r, byName ((calls r).filter inMod.contains))]
    for _ in [0:fuel] do
      match stack with
      | [] => break
      | (i, []) :: rest => out := out.push i; stack := rest
      | (i, c :: cs) :: rest =>
        if done.contains c then stack := (i, cs) :: rest
        else
          done := done.insert c ()
          stack := (c, byName ((calls c).filter inMod.contains)) :: (i, cs) :: rest
  return out.toList

/-- The names of the functions `fs`, refused when two functions have one name. -/
def tableNames (fs : Array Flat.Tab.Fn) : Except String (Array String) := do
  let names := fs.map (·.name)
  let seen : Std.HashMap String Unit := names.foldl (fun m n => m.insert n ()) {}
  unless seen.size == names.size do throw "modules: two functions with one name"
  return names

/-- The functions that the call sites of `sites` and of their callees' bodies call, each once under
its name, after `found`. The walk takes at most `fuel` sites, and a function it does not reach is
missing from the result. -/
def coreDefsFrom : Nat → FnTable → List FnDef → FnTable
  | 0, found, _ | _, found, [] => found
  | fuel + 1, found, f :: sites =>
    if found.any (·.name == f.name) then coreDefsFrom fuel found sites
    else coreDefsFrom fuel (found ++ [f]) (sites ++ f.body.calls)

/-- The functions that program `p` calls, directly or through other functions, each once under its
name, as its Core call sites define them. -/
def coreDefs (p : Program) : FnTable := coreDefsFrom 100000 [] (p.init.calls ++ p.step.calls)

/-- The name of the function whose lowering has table name `n`: `f` for a lowering `f#h` of `f`
and `n` itself otherwise. -/
def loweringOf (n : String) : String := (n.splitOn "#").headD n

/-- The function of `T` that gives the result type of the function with table name `n`, which for a
private copy `f%m` or a lowering `f#h` is `f`. -/
def resultDef (T : FnTable) (n : String) : Option FnDef :=
  T.get? n <|> T.get? (loweringOf ((n.splitOn "%").headD n))

/-- The first function of `names` whose result type has padding and that returns its result in
words (`Exp.wordRet`), or in any way when `inMemory` holds, or whose result type `T` does not give,
which is a function that no table defines. The padding bytes of a result returned in words reach
the caller's registers, so they must be fixed by the value. A larger result goes through a hidden
result pointer into the caller's memory, where its padding bytes are unspecified as they are for a C
struct. A program split into modules as a whole does not refuse that padding, while a module
compiled on its own refuses it with `inMemory`, because the export contract there gives one outcome
per call and so fixes every byte that the call writes, which a result in memory, or a `&mut`
referent that the Core result holds, writes. -/
def firstPadded (T : FnTable) (names : List String) (inMemory : Bool := false) : Option String :=
  names.find? fun n =>
    ((resultDef T n).map fun f => (inMemory || f.body.wordRet) && !f.ret.data.shape.padFree).getD true

/-- When no name of `names` is padded, `T` gives each one a result type, which has no padding
when the function returns its result in words. -/
theorem firstPadded_eq_none {T : FnTable} {names : List String} (h : firstPadded T names = none)
    {n : String} (hn : n ∈ names) :
    ∃ f, resultDef T n = some f ∧ (f.body.wordRet = true → f.ret.data.shape.padFree = true) := by
  unfold firstPadded at h
  have := List.find?_eq_none.mp h n hn
  cases hr : resultDef T n <;> simp_all

/-- Splits the lowered program `l`, named `prog`, into modules, where `modOf n` is the module of
the function with table name `n` and `top` the module of the program, which holds the entry
function. `T` defines the functions, which gives each module the names of its functions whose
parameters are all words. -/
def splitUnits (modOf : String → String) (top prog : String) (info : Info)
    (l : Compile.Lowered) (T : FnTable := []) : Except String (List Src) := do
  let fs := l.tab.funs.toArray
  let modArr := fs.map fun f => modOf f.name
  let _ ← tableNames fs
  let n := fs.size
  let modAt := fun i => modArr[i]?.getD top
  let nameAt := fun i => (fs[i]?.map (·.name)).getD ""
  let callsAt := fun i => (fs[i]?.map (·.body.calls)).getD []
  -- the modules in the order the table first names them, the program's module last
  let names := (modArr.toList.foldl (fun acc m => if acc.contains m then acc else acc ++ [m]) []).filter
    (· != top) ++ [top]
  let edges : Std.HashMap String (List String) := (List.range n).foldl (fun h i =>
    let mi := modAt i
    (callsAt i).foldl (fun h g =>
      let mg := modAt g
      if mg == mi then h else h.insert mi (mg :: h.getD mi [])) h) {}
  let edges := l.tab.main.calls.foldl (fun (h : Std.HashMap String (List String)) g =>
    let mg := modAt g
    if mg == top then h else h.insert top (mg :: h.getD top [])) edges
  let ord ← order names (edges.getD · [])
  unless ord.getLast? == some top do
    throw s!"modules: a function of the program's module {top} is called from another module"
  let byMod : Std.HashMap String (List Nat) := (List.range n).foldr (fun i h =>
    h.insert (modAt i) (i :: h.getD (modAt i) [])) {}
  return ord.map fun m =>
    let mine := ownOrder nameAt callsAt (byMod.getD m [])
    let allCalls := (mine.flatMap callsAt) ++ (if m == top then l.tab.main.calls else [])
    let ext := (allCalls.filter fun g => modAt g != m).eraseDups
    let ext := (ext.toArray.qsort fun a b => nameAt a < nameAt b).toList
    let base := ext.length
    let loc : Std.HashMap Nat Nat :=
      ((ext.zipIdx).foldl (fun h (g, k) => h.insert g k) {} : Std.HashMap Nat Nat) |>
        fun h => (mine.zipIdx).foldl (fun h (g, k) => h.insert g (base + k)) h
    let renumbering := fun g => loc.getD g 0
    let own := mine.map fun i => { fs[i]! with body := fs[i]!.body.mapCalls renumbering }
    let deps := ext.foldl (fun acc g => let d := modAt g; if acc.contains d then acc else acc ++ [d]) []
    { prog, name := m, fns := own, imports := ext.map nameAt, deps,
                      top := if m == top then
                        some { main := l.tab.main.mapCalls renumbering, frame := l.tab.frame,
                               data := l.mainData } else none,
                      info := if m == top then some info else none }

/-- What an importer that assumes the source function `f0` needs of the optimised function `fe`
that the exporter ships, under the frame model `frameModel`. This is proof-only evidence. -/
structure StackRefines (frameModel : FrameModel) (f0 fe : FnDef) : Prop where
  /-- the Core charge of a call of `fe` is within that of `f0`, which the importer counted -/
  stack : fe.coreStack frameModel ≤ f0.coreStack frameModel
  /-- every parameter that `fe` keeps in a frame slot `f0` keeps in one too -/
  wordParam : ∀ i, i < fe.params.length → fe.body.wordParam i = true → f0.body.wordParam i = true
  /-- when `fe` returns its result in words, so does `f0` -/
  wordRet : fe.body.wordRet = true → f0.body.wordRet = true

/-- Whether `StackRefines frameModel f0 fe` holds, which the module compile checks for each
export with its source `f0` and its optimised definition `fe`. -/
def stackWithin (frameModel : FrameModel) (f0 fe : FnDef) : Bool :=
  decide (fe.coreStack frameModel ≤ f0.coreStack frameModel) &&
    (List.range fe.params.length).all (fun i => !fe.body.wordParam i || f0.body.wordParam i) &&
    (!fe.body.wordRet || f0.body.wordRet)

/-- A function pair that passes `stackWithin` meets `StackRefines`; each conjunct of the check is
one field. -/
theorem stackWithin_spec {frameModel : FrameModel} {f0 fe : FnDef}
    (h : stackWithin frameModel f0 fe = true) : StackRefines frameModel f0 fe := by
  simp only [stackWithin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hs, hp⟩, hr⟩ := h
  refine ⟨hs, fun i hi hw => ?_, fun hw => ?_⟩
  · rcases hp i hi with h | h <;> simp_all
  · rcases hr with h | h <;> simp_all

/-- The functions among `names` whose optimised definition in `opt` fails `stackWithin` against
their source definition in `src`, that either table does not define, or that one table defines
under its own name and the other only as a private copy. A private copy `f%m` is compared as `f`. -/
def stackExceeds (frameModel : FrameModel) (src opt : FnTable) (names : List String) : List String :=
  names.filter fun n => match resultDef src n, resultDef opt n with
    | some f0, some fe => !stackWithin frameModel f0 fe || (src.get? n).isSome != (opt.get? n).isSome
    | _, _ => true

/-- Refuses the functions `names` unless each optimised definition in `opt` meets what an importer
that assumes its source definition in `src` needs (`stackWithin`). -/
def checkExportStack (frameModel : FrameModel) (src opt : FnTable) (names : List String) :
    Except String Unit :=
  match stackExceeds frameModel src opt names with
  | [] => pure ()
  | bad => throw s!"modules: the optimised functions {bad} need more stack or more words than their source functions, which the modules that import them assume"

/-- What a successful `checkExportStack` gives: every function of `names` has a source definition
`f0` in `src` and an optimised definition `fe` in `opt` with `StackRefines frameModel f0 fe`. -/
theorem checkExportStack_ok {frameModel : FrameModel} {src opt : FnTable} {names : List String}
    (h : checkExportStack frameModel src opt names = .ok ()) : ∀ n ∈ names, ∃ f0 fe,
      resultDef src n = some f0 ∧ resultDef opt n = some fe ∧ StackRefines frameModel f0 fe := by
  intro n hn
  have hnil : stackExceeds frameModel src opt names = [] := by
    unfold checkExportStack at h; split at h
    · assumption
    · cases h
  have hn' := List.filter_eq_nil_iff.mp hnil n hn
  revert hn'
  cases resultDef src n <;> cases resultDef opt n <;> simp
  exact fun h _ => stackWithin_spec h

/-- A successful `checkExportStack` finds each function of `names` in both tables under its own
name or in both only as a private copy, so both definitions are read under one name. -/
theorem checkExportStack_keys {frameModel : FrameModel} {src opt : FnTable} {names : List String}
    (h : checkExportStack frameModel src opt names = .ok ()) :
    ∀ n ∈ names, (src.get? n).isSome = (opt.get? n).isSome := by
  intro n hn
  have hnil : stackExceeds frameModel src opt names = [] := by
    unfold checkExportStack at h; split at h
    · assumption
    · cases h
  have hn' := List.filter_eq_nil_iff.mp hnil n hn
  revert hn'
  cases resultDef src n <;> cases resultDef opt n <;> simp

/-- The exports of the compiled modules `outs`, other than the entry function, whose recorded stack
does not hold the block of their source definition in `src`, or that `src` does not define. A
module that imports a function sets up the block of its source for each call, inside the stack
that the export records. A private copy `f%m` is compared as `f`. -/
def frameExceeds (src : FnTable) (outs : List Out) : List String :=
  outs.flatMap fun out => (out.exports.filter fun sg => sg.name != entrySym &&
    match resultDef src sg.name with
    | some f0 => !decide ((Flat.callFrame f0.body).data ≤ sg.stack)
    | none => true).map (·.name)

/-- Refuses the compiled modules `outs` unless every export's recorded stack holds the block of
its source definition in `src` (`frameExceeds`). -/
def checkExportFrame (src : FnTable) (outs : List Out) : Except String Unit :=
  match frameExceeds src outs with
  | [] => pure ()
  | bad => throw s!"modules: the recorded stacks of {bad} do not hold the blocks of their source functions, which the modules that import them set up"

/-- What a successful `checkExportFrame` gives: every export of `outs` other than the entry function
has a source definition `f0` in `src` whose block fits in the export's recorded stack. -/
theorem checkExportFrame_ok {src : FnTable} {outs : List Out}
    (h : checkExportFrame src outs = .ok ()) : ∀ out ∈ outs, ∀ sg ∈ out.exports, sg.name ≠ entrySym →
      ∃ f0, resultDef src sg.name = some f0 ∧ (Flat.callFrame f0.body).data ≤ sg.stack := by
  intro out hout sg hsg hne
  have hnil : frameExceeds src outs = [] := by
    unfold checkExportFrame at h; split at h
    · assumption
    · cases h
  have hn := List.flatMap_eq_nil_iff.mp hnil out hout
  have hn' := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp hn) sg hsg
  revert hn'
  cases resultDef src sg.name <;> simp [hne]

/-- The table names of the exports of the lowered program `l`, where `modOf n` is the module of the
function with table name `n` and `top` the module of the program. An export is a function that a
function of another module or, outside `top`, the program's main statement calls, so its result
words cross a module boundary; these are the names that `splitUnits` lists among the other
modules' imports. -/
def exportNames (modOf : String → String) (top : String) (l : Compile.Lowered) : List String :=
  let fs := l.tab.funs.toArray
  let modAt := fun (i : Nat) => (fs[i]?.map fun f => modOf f.name).getD top
  let nameAt := fun (i : Nat) => (fs[i]?.map (·.name)).getD ""
  let cross := fun (m : String) (calls : List Nat) => (calls.filter fun g => modAt g != m).map nameAt
  ((fs.toList.flatMap fun f => cross (modOf f.name) f.body.calls) ++
    cross top l.tab.main.calls).eraseDups

/-- `splitUnits` after the check that no export of the program returns in words a type with
padding, and that `T` gives the result type of every export, which the error names with its module. -/
def split (modOf : String → String) (top prog : String) (info : Info)
    (l : Compile.Lowered) (T : FnTable := []) : Except String (List Src) :=
  match firstPadded T (exportNames modOf top l) with
  | some f =>
    .error (if (resultDef T f).isSome then s!"module {modOf f}: the result of export {f} has padding"
      else s!"module {modOf f}: the result type of export {f} is not given")
  | none => splitUnits modOf top prog info l T

/-- A successful `split` is a successful `splitUnits`. -/
theorem split_units {modOf : String → String} {top prog : String} {info : Info}
    {l : Compile.Lowered} {T : FnTable} {srcs : List Src}
    (h : split modOf top prog info l T = .ok srcs) : splitUnits modOf top prog info l T = .ok srcs := by
  unfold split at h
  cases hp : firstPadded T (exportNames modOf top l) <;> simp_all

/-- A split that succeeds has no export whose result type `T` does not give, and no export that
returns in words a result type with padding. -/
theorem split_firstPadded {modOf : String → String} {top prog : String} {info : Info}
    {l : Compile.Lowered} {T : FnTable} {srcs : List Src}
    (h : split modOf top prog info l T = .ok srcs) :
    firstPadded T (exportNames modOf top l) = none := by
  unfold split at h
  cases hp : firstPadded T (exportNames modOf top l) <;> simp_all

/-! ## Private copies of `inline` functions

A function declared `inline` may be inlined into a caller of another module, so its body is part
of its module's interface. When the inliner leaves such a call in place, the caller's module gets
a copy of the callee of its own, which it calls instead of the callee's module, so the module's
object does not depend on the other module's object for that function. -/

/-- The lowered program with private copies, which the driver computes with. -/
structure Copies where
  /-- the lowered program with the copies after its functions and the calls of each module
  redirected to its copies -/
  lowered : Compile.Lowered
  /-- the module of each copy, by the copy's table name -/
  owner : Std.HashMap String String
  /-- the table name of the function that each copy copies, by the copy's table name -/
  orig : Std.HashMap String String

/-- The table name of the copy of the function with table name `n` in module `m`. -/
def copyName (n m : String) : String := n ++ "%" ++ m

/-- The module of the function with table name `n`, where `modOf` gives the module of every
function that is not a copy. -/
def Copies.modOf (c : Copies) (modOf : String → String) (n : String) : String :=
  c.owner.getD n (modOf n)

/-- The table name of the function that the function with table name `n` copies, or `n` itself. -/
def Copies.origOf (c : Copies) (n : String) : String := c.orig.getD n n

/-- The lowered program `l` with a private copy of each function that a function of another module
calls and that `noInline` does not name, in each module that calls it, where `modOf n` is the
module of the function with table name `n` and `top` the module of the main statement. A copy
calls the copies of its module in turn, so a module that calls an `inline` function calls none of
the functions that the callee calls in its own module, unless `noInline` names them. The table
lists callees before their callers, so one pass from the last function to the first finds every
module that needs a copy of a function before it reaches that function. -/
def privatize (modOf : String → String) (top : String) (noInline : List String)
    (l : Compile.Lowered) : Copies := Id.run do
  let fs := l.tab.funs.toArray
  let n := fs.size
  let modAt := fun (i : Nat) => modOf ((fs[i]?.map (·.name)).getD "")
  let copyable := fun (i : Nat) =>
    !noInline.contains ((((fs[i]?.map (·.name)).getD "").splitOn "#").headD "")
  -- the modules that need a copy of each function, the main statement's first
  let want := fun (need : Array (List String)) (m : String) (calls : List Nat) =>
    calls.foldl (fun need g =>
      if copyable g && modAt g != m && !(need.getD g []).contains m then
        need.modify g (· ++ [m])
      else need) need
  let mut need : Array (List String) := want (Array.replicate n []) top l.tab.main.calls
  for k in [0:n] do
    let i := n - 1 - k
    let calls := (fs[i]?.map (·.body.calls)).getD []
    for m in modAt i :: need.getD i [] do
      need := want need m calls
  -- the number of each copy, after the program's functions
  let pairs := (List.range n).flatMap fun i => (need.getD i []).map (i, ·)
  let num : Std.HashMap (Nat × String) Nat :=
    (pairs.zipIdx).foldl (fun h (pr, k) => h.insert pr (n + k)) {}
  let redirect := fun (m : String) (g : Nat) => num.getD (g, m) g
  let own := (fs.zipIdx).toList.map fun (f, i) => { f with body := f.body.mapCalls (redirect (modAt i)) }
  let copies := pairs.filterMap fun (i, m) => fs[i]?.map fun f =>
    { f with name := copyName f.name m, body := f.body.mapCalls (redirect m) }
  let names := pairs.filterMap fun (i, m) => fs[i]?.map fun f => (copyName f.name m, f.name, m)
  return { lowered := { l with tab := { l.tab with funs := own ++ copies,
                                                   main := l.tab.main.mapCalls (redirect top) } }
           owner := names.foldl (fun h (c, _, m) => h.insert c m) {}
           orig := names.foldl (fun h (c, f, _) => h.insert c f) {} }

/-- How the functions of the program that the modules make together are numbered in the
linearized program, which the compiler computes and its check reads. -/
structure Fold where
  /-- the number in the linearized program of the function that each function copies or is -/
  num : Nat → Nat
  /-- whether a function is one of the linearized program's or a copy of one -/
  covered : Nat → Bool

/-- The numbering of the functions of `Q`, the program that the modules make together, in `P`,
the linearized program of a table of `n` functions: a function of `Q` is numbered by the name of
the function it copies, or by its own, and the entry function is `P`'s main. The functions that
`P` does not hold are not covered. -/
def foldOf (P Q : Lin.Prog) (n : Nat) (origOf : String → String) : Fold :=
  let idx : Std.HashMap String Nat :=
    ((P.funs.take n).zipIdx).foldl (fun h (f, i) => h.insert f.name i) {}
  let qa := Q.funs.toArray
  let at_ := fun (j : Nat) => match qa[j]? with
    | some f => if f.name == entrySym then some P.main else idx.get? (origOf f.name)
    | none => none
  { num := fun j => (at_ j).getD 0, covered := fun j => (at_ j).isSome }

/-! ## Instances and `inline` -/

/-- Whether the table name `n` names an instance of a generic function, `g$…`, possibly with a
suffix `#h`, and not a private copy of one. -/
def isInstance (n : String) : Bool :=
  !n.any (· == '%') && ((n.splitOn "#").headD n).any (· == '$')

/-- The unit of each table name of the lowered program `l`, given the module `modOf n` of each.
An instance whose callees in its module are all instances with units of their own gets its own
unit `M/n` in the directory of its module `M`, so that an edit of a generic function's body
changes only its instances' units. Any other function is in its module's unit. An instance that
calls another function of its module stays in that module's unit, because the module may call
the instance and the two units would then call each other. -/
def unitOf (modOf : String → String) (l : Compile.Lowered) : String → String :=
  let fs := l.tab.funs.toArray
  let modAt := fun (i : Nat) => modOf ((fs[i]?.map (·.name)).getD "")
  let step := fun (own : Array Bool) => (fs.zipIdx).map fun (f, i) =>
    own.getD i false && f.body.calls.all fun g => modAt g != modAt i || own.getD g false
  let own := (List.range (fs.size + 1)).foldl (fun o _ => step o) (fs.map (isInstance ·.name))
  let units : Std.HashMap String String := (fs.zipIdx).foldl (fun h (f, i) =>
    if own.getD i false then h.insert f.name (modOf f.name ++ "/" ++ f.name) else h) {}
  fun n => units.getD n (modOf n)

/-- The instance units that the units `srcs` need, found as the driver finds them: the instances
that the units of modules import, then those that the instances found import, until no new one
appears. Each is named once, whatever the number of units that import it. `unit n` is the unit
of table name `n`, and a unit whose name holds `/` is an instance's. -/
def neededInstances (srcs : List Src) (unit : String → String) : List String :=
  let isInst := fun (u : String) => u.any (· == '/')
  let byName : Std.HashMap String Src := srcs.foldl (fun h s => h.insert s.name s) {}
  let wants := fun (s : Src) => (s.imports.map unit).filter isInst
  let start := ((srcs.filter (!isInst ·.name)).flatMap wants).eraseDups
  let rec go : Nat → List String → List String → List String
    | 0, _, done => done
    | _ + 1, [], done => done
    | fuel + 1, u :: rest, done =>
      if done.contains u then go fuel rest done
      else go fuel (rest ++ ((byName.get? u).map wants).getD []) (done ++ [u])
  go (srcs.length * srcs.length + 1) start []

/-- Compiles the modules `srcs` in order, each against the signatures that the modules before it
export. -/
def compileAll (T : Tgt) (o : Compile.Options) (srcs : List Src) : Except String (List Out) :=
  go srcs [] {}
where
  go : List Src → List Out → Std.HashMap String Sig → Except String (List Out)
    | [], acc, _ => .ok acc.reverse
    | s :: ss, acc, h => do
      let out ← Mod.compile T o s (h[·]?)
      go ss (out :: acc) (out.exports.foldl (fun h sg => h.insert sg.name sg) h)

end Mod

/-! ## The driver -/

/-- The options of a module compile: every default, and no Core pass, since the Core passes run
on the whole program before it is split into modules. -/
def Mod.options (o : Compile.Options) : Compile.Options := { o with opt := Opt.Config.none }

/-- The targets that module compilation supports. -/
def Mod.unitTargets : List Target := targets.filter fun t => (Mod.Tgt.of? t {}).isSome

/-- The program that module compilation compiles for program `p` under options `o` at target `t`.
It is `p` after the Core passes of `o` at the target's cost and frame models, which leave the
bodies of the imported callees `imports` as they are, or `p` itself when `p` fails the checks
before lowering, which the lowering then reports. -/
def Mod.optimized (o : Compile.Options) (t : Target) (p : Program) (imports : List String := []) : Program :=
  if Compile.checks p then o.opt.optimize t.costModel t.frameModel p imports else p

/-- The program that module compilation compiles is an optimisation of the source. -/
theorem Mod.optimized_sim (o : Compile.Options) (t : Target) (p : Program) (imports : List String := []) :
    (Mod.optimized o t p imports).Sim t.costModel t.frameModel p := by
  unfold Mod.optimized; split
  · exact o.opt.optimize_sim t.costModel t.frameModel p imports
  · exact Opt.Sim.refl p

/-- A program that calls each function of `extras` with that function's body still does so after
module compilation's Core passes, when the passes leave the bodies of the functions of `extras`
as they are. -/
theorem Mod.optimized_coh (o : Compile.Options) (t : Target) {p : Program} {extras : FnTable}
    (h : p.Coh extras) : (Mod.optimized o t p (extras.map (·.name))).Coh extras := by
  unfold Mod.optimized; split
  · refine o.opt.optimize_coh t.costModel t.frameModel (fun n f hf => ?_) h
    simp only [List.contains_iff_mem, List.mem_map]
    exact ⟨f, List.mem_of_find?_eq_some hf, FnTable.get?_name hf⟩
  · exact h

/-- A property of call sites that holds of the call sites `sites` and of the functions `found`,
and passes from a function to the call sites of its body, holds of every function that
`coreDefsFrom` collects. -/
theorem Mod.coreDefsFrom_all (P : FnDef → Prop) (hP : ∀ f, P f → ∀ g ∈ f.body.calls, P g) :
    ∀ (fuel : Nat) (found sites : List FnDef), (∀ f ∈ found, P f) → (∀ f ∈ sites, P f) →
      ∀ f ∈ Mod.coreDefsFrom fuel found sites, P f
  | 0, found, _, hf, _ => by simpa [Mod.coreDefsFrom] using hf
  | _ + 1, found, [], hf, _ => by simpa [Mod.coreDefsFrom] using hf
  | fuel + 1, found, f :: sites, hf, hs => by
    simp only [Mod.coreDefsFrom]
    split
    · exact Mod.coreDefsFrom_all P hP fuel found sites hf (fun g hg => hs g (.tail _ hg))
    · refine Mod.coreDefsFrom_all P hP fuel _ _ (fun g hg => ?_) (fun g hg => ?_)
      · rcases List.mem_append.mp hg with hg | hg
        · exact hf g hg
        · exact hs g (by simp_all)
      · rcases List.mem_append.mp hg with hg | hg
        · exact hs g (.tail _ hg)
        · exact hP f (hs f (.head _)) g hg

/-- Every function that the program after module compilation's Core passes calls refines a
coherent table `R` that the source program `p` calls coherently (`FnDef.SiteLe`): where `R` defines
its name, it is `R`'s function with a body that keeps the meaning of `R`'s body, when a division
costs at least another primitive. The source program's call sites refine `R`
(`Exp.sitesLe_of_coh`), the passes keep that (`Config.optimize_sitesLe`), and each function that
`coreDefs` collects is a call site of the program or of a body it calls. -/
theorem Mod.optimized_coreDefs_siteLe (o : Compile.Options) (t : Target)
    (hcost : t.costModel.prim ≤ t.costModel.div) {p : Program} {R : FnTable} (h : p.Coh R)
    (imports : List String) :
    ∀ f ∈ Mod.coreDefs (Mod.optimized o t p imports), f.SiteLe t.costModel R := by
  -- the source program's call sites refine `R`, and so do the optimised program's
  have hp : p.SitesLe t.costModel R := ⟨Exp.sitesLe_of_coh h.1 _ h.2.1, Exp.sitesLe_of_coh h.1 _ h.2.2⟩
  have hq : (Mod.optimized o t p imports).SitesLe t.costModel R := by
    unfold Mod.optimized; split
    · exact o.opt.optimize_sitesLe t.frameModel hcost hp
    · exact hp
  -- each collected function is a call site of `init`, `step` or a body they reach
  intro f hf
  refine (Mod.coreDefsFrom_all (fun f => f.SiteLe t.costModel R ∧ f.body.SitesLe t.costModel R)
    (fun f hf g hg => (Exp.sitesLe_iff_calls f.body).1 hf.2 g hg) _ [] _ (by simp)
    (fun g hg => ?_) f hf).1
  rcases List.mem_append.mp hg with hg | hg
  · exact (Exp.sitesLe_iff_calls _).1 hq.1 g hg
  · exact (Exp.sitesLe_iff_calls _).1 hq.2 g hg

/-- The program of entry `e` after the Core passes of the default options, in which the inliner
leaves the entry's `noInline` callees called, at the cost and frame models of target `t`, with its
lowered form. An entry with a library is optimised and lowered over the library's table, with
each function of the library visited once. The units of target `t` are made from it. -/
def Entry.optimized (e : Entry) (t : Target) : Program × Except String Compile.Lowered :=
  let o := e.options {}
  match e.lib with
  | some l =>
    let q := l.lp.closed
    if o.opt.passes.isEmpty || !Compile.checksT l.T q then (q, Compile.lowerAtT l.T q)
    else
      let st := o.opt.optimizeT t.costModel t.frameModel q l.T l.coh l.T_distinct
      (st.prog, Compile.lowerAtSt st)
  | none => let q := Mod.optimized o t e.prog; (q, Compile.lowerAt q)

/-- An entry without a library is optimised for target `t` as `compileModular` optimises its
program for `t`, at that target's cost and frame models. -/
theorem Entry.optimized_eq (e : Entry) (t : Target) (h : e.lib = none) :
    (e.optimized t).1 = Mod.optimized (e.options {}) t e.prog := by
  simp only [Entry.optimized, h]

/-- The lowered program of entry `e` after the Core passes at target `t`, as `Entry.optimized`
gives it. -/
def Entry.lowered (e : Entry) (t : Target) : Except String Compile.Lowered := (e.optimized t).2

/-- The arguments that pass the variables of the context `ps`, in order, into a context `varTypes`
that holds them where `f` says. -/
def varArgs (varTypes : List Ty) : (ps : List Ty) → (∀ {t : Ty}, Mem t ps → Mem t varTypes) → Args varTypes ps
  | [], _ => .nil
  | _ :: ps, f => .cons (.var (f .here)) (varArgs varTypes ps fun m => f (.there m))

/-- The lowered program `l` with the functions `extras` added, each as the table lowering makes
the callee of a call of it, together with the functions it calls. A function already in the table
is not added again, and one outside the lowered fragment is left out. The added functions are
called from nowhere in `l`, so the program runs as before; a module that holds them exports them,
so a client that starts to call one does not compile the module again. `T` is the program's table
of named functions. -/
def Mod.withExtras (T : FnTable) (extras : FnTable) (l : Compile.Lowered) : Compile.Lowered :=
  -- the table's names without their suffixes `#h`, which the lowering below does not give, so
  -- that a function it lowers again is found, and the functions are named again at the end
  let st0 : Flat.LSt := ⟨l.tab.funs.foldl (fun t f =>
    (Flat.Tab.addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) ⟨#[], ∅⟩, ∅⟩
  let st := extras.foldl (fun st f =>
    if f.body.memOk then
      (Flat.lowerT (T ++ extras) (.callB f.name f.body (varArgs f.params f.params id)) .none
        ⟨Flat.paramLocs f.body.wordParam f.params 0 0, Flat.ctxSize f.params, 0⟩ st).2
    else st) st0
  { l with tab := { l.tab with funs := Flat.Tab.nameFns st.t.fns.toList } }

/-- The lowered program of entry `e` at target `t` with the functions `extras` added, as
`Mod.withExtras` adds them. -/
def Entry.loweredWith (e : Entry) (t : Target) (extras : FnTable) : Except String Compile.Lowered :=
  (e.lowered t).map (Mod.withExtras ((e.lib.map (·.T)).getD []) extras)

/-- The table names of the functions of entry `e`'s lowered programs with `extras` added, at every
target that module compilation supports, each once, whose modules the caller finds. -/
def Entry.tableNames (e : Entry) (extras : FnTable := []) : List String :=
  (Mod.unitTargets.flatMap fun t => match e.loweredWith t extras with
    | .ok l => l.tab.funs.map (·.name)
    | .error _ => []).eraseDups

/-- What the ledger of entry `e` prints. -/
def Entry.info (e : Entry) : Mod.Info :=
  { desc := e.desc, safeThm := e.safeThm, externs := e.externs,
    facts := targets.map fun t => let f := e.facts t; (t.name, f.stack, f.cost0, f.cost1) }

/-- The module units of a program and the unit of each table name, which the driver computes
with. -/
structure Mod.Units where
  /-- the units, in the order of compilation -/
  srcs : List Mod.Src
  /-- the unit of each table name, a private copy's included -/
  unit : String → String

/-- The units of entry `e` at target `t` with the functions `extras` added, where `modOf` gives the
module of each table name and `top` the module of the program. Each module holds a private copy of
each function of another module that it calls and that is not on the entry's `noInline` list, as
`Mod.privatize` makes them. With `separate` an instance has a unit of its own when `Mod.unitOf`
gives it one. Without `copies` no module holds a copy, which is a seeded bug for the tests. -/
def Entry.split (e : Entry) (t : Target) (modOf : String → String) (top : String)
    (extras : FnTable := []) (separate : Bool := true) (copies : Bool := true) :
    Except String Mod.Units :=
  let (q, lowered) := e.optimized t
  (lowered.map (Mod.withExtras ((e.lib.map (·.T)).getD []) extras)).bind fun l =>
    let cp := if copies then Mod.privatize modOf top e.noInline l
      else { lowered := l, owner := {}, orig := {} }
    let modOf' := cp.modOf modOf
    let unit := if separate then Mod.unitOf modOf' cp.lowered else modOf'
    (Mod.split unit top e.name e.info cp.lowered
      (((e.lib.map (·.T)).getD []) ++ extras ++ Mod.coreDefs q)).bind fun srcs =>
      (Mod.checkExportStack t.frameModel (extras ++ Mod.coreDefs e.prog) (extras ++ Mod.coreDefs q)
        (srcs.flatMap fun s => s.fns.map (·.name))).map fun _ => { srcs, unit }

/-- The module that the list `l` of pairs of a name and a module gives to name `n`, or `d`. -/
def Mod.modOfList (l : List (String × String)) (d n : String) : String :=
  ((l.find? (·.1 == n)).map (·.2)).getD d

/-- Whether name `n` is in `l`. -/
def Mod.inList (l : List String) (n : String) : Bool := l.contains n


/-- The assumption ledger of a program linked from the module objects `ms` for target `t` into
`size` bytes. It names the theorem that covers module compilation and the facts of the top
module's `Info`, and refers to the ledger of the whole-program compile for what is trusted, which
is the same. -/
def Mod.ledger (ms : List Mod.Out) (t : Target) (size : Nat) : String :=
  let info := (ms.findSome? (·.info)).getD ⟨"", "", [], []⟩
  let f := (info.facts.find? (·.1 == t.name)).map (·.2)
  let prog := (ms.head?.map (·.prog)).getD ""
  "\n".intercalate [
    "Millipede assumption ledger",
    "",
    s!"program   : {prog} -- {info.desc}",
    s!"externs   : {if info.externs.isEmpty then "none" else ", ".intercalate info.externs}",
    s!"target    : {t.name}",
    s!"image     : {size} bytes, linked from {ms.length} module objects: {" ".intercalate (ms.map (·.name))}",
    s!"safety    : {if info.safeThm.isEmpty then "NOT CHECKED" else info.safeThm ++ " : p.Safe"}",
    "",
    "== What is proved about these bytes ==",
    "NOT PROVED for these bytes: compileModular_sound proves CompileSound.Statement for compileModular, which",
    "  splits the program itself, compiles every module and links the objects with this link; here the",
    "  objects are read from files compiled separately, and nothing proves that they are the modules of one",
    "  program. The tests of scripts/check/modules-check.sh compare these images with compile's. The",
    "  pipeline runs the Core passes at the target's cost model, lowers the program, gives each module",
    "  a private copy of each inline function of another module that it still calls, compiles each",
    "  module against the signatures",
    "  that the modules it calls export, and links the objects; the stack bound the image asks for is",
    "  computed from every function's frame and callees (Mod.stackOf_eq).",
    (match f with
     | some (st, c0, c1) => s!"  the source's bounds, which the statement would carry to these bytes: stack p.stackOwn = {st} bytes; reactor step 0 within {c0} instructions, every later step within {c1}"
     | none => "  (no facts for this target)"),
    "",
    "== Trusted ==",
    "The same as for compile: the Lean kernel and compiler, the ISA, loader and system-call models; see",
    "the ledger that #mp_compile writes for the same program and target.",
    ""]

/-- Writes the module units of entry `e` with the functions `extras` added for each target of
`Mod.unitTargets` to the directory `dir/T`, named by the target `T`, because the Core passes run
at each target's cost model. Each directory holds one file `NAME.mpm` for each module, where
`mods` gives the module of each table name and `top` the module of the program, and the list
`modules.txt` of the modules in the order of compilation, each line a module's name followed by
the modules it calls into. An instance of a generic function has a unit of its own in its module's
directory when `Mod.unitOf` gives it one, and is written only when a unit needs it, as
`Mod.neededInstances` finds them; `instances.txt` lists each such unit followed by the units that
call it. Without `separate` every instance is in its module's unit, and without `copies` no module
holds a private copy (a seeded bug for the tests). It returns the number of units
of the first target. -/
def Entry.writeModules (e : Entry) (mods : List (String × String)) (top dir : String)
    (extras : FnTable := []) (separate : Bool := true) (copies : Bool := true) :
    IO (Except String Nat) := do
  let m : Std.HashMap String String := mods.foldl (fun m (n, d) => m.insert n d) {}
  let mut count : Option Nat := none
  for t in Mod.unitTargets do
    match e.split t (m.getD · top) top extras separate copies with
    | .error err => return .error err
    | .ok us =>
      let insts := Mod.neededInstances us.srcs us.unit
      let srcs := us.srcs.filter fun s => !s.name.any (· == '/') || insts.contains s.name
      let tdir := System.FilePath.mk dir / t.name
      IO.FS.createDirAll tdir
      for s in srcs do
        let f := tdir / (s.name ++ ".mpm")
        if let some d := f.parent then IO.FS.createDirAll d
        IO.FS.writeBinFile f ⟨(ModuleFile.write s).toArray⟩
      IO.FS.writeFile (tdir / "modules.txt")
        (String.join (srcs.map fun s => " ".intercalate (s.name :: s.deps) ++ "\n"))
      IO.FS.writeFile (tdir / "instances.txt")
        (String.join (insts.map fun u =>
          " ".intercalate (u :: (srcs.filter (·.imports.any (us.unit · == u))).map (·.name)) ++ "\n"))
      count := count <|> some srcs.length
  return .ok (count.getD 0)

/-! ## The program the modules make together -/

/-- The Lin program that the modules `srcs` make together, in their order: each module's functions
follow those of the modules before it, a call names its callee's number in this program, the entry
function comes last. With it come the numbers of the
functions by name. -/
def Mod.combined (srcs : List Src) : Lin.Prog × Std.HashMap String Nat :=
  let (funs, idx) := Mod.renumber srcs (srcs.map (·.lin))
  ({ funs, main := funs.length - 1 }, idx)

/-- Whether the linearized program of the lowered program `l` renumbers into `Q`, the program that
the modules make together, read backwards: each function of `Q` that `l` holds, or that copies one
of its functions by `origOf`, is that function with its calls renumbered, and `Q` is well formed. -/
def Mod.foldCheck (l : Compile.Lowered) (Q : Lin.Prog) (origOf : String → String) : Bool :=
  let P := Lin.linearizeTab l.tab l.mainData
  let fold := Mod.foldOf P Q l.tab.funs.length origOf
  Lin.Renum.check Q P fold.num (fun j => decide (j < Q.funs.length) && fold.covered j) &&
    RegAlloc.wfCheck Q

/-- The table name of the function that the function named `n` copies, read with `origOf` only for
the name of a private copy, which holds `%`. -/
def Mod.origName (origOf : String → String) (n : String) : String :=
  if n.toList.contains '%' then origOf n else n

/-- The number of each function in the Lin functions `funs`, by name. When two functions share a
name, the later one's number is kept. -/
def Mod.openIdx (funs : List Lin.Fn) : Std.HashMap String Nat :=
  funs.zipIdx.foldl (fun h (f, i) => h.insert f.name i) {}

/-- The number in the whole program's linearized table, with numbers by name `idx`, of function
`g` of a module's view whose imports are named `imports` and whose own functions are `own`: the
number of the function of the name, or of the function that a private copy copies. -/
def Mod.openRen (idx : Std.HashMap String Nat) (origOf : String → String) (imports : List String)
    (own : List Lin.Fn) (g : Nat) : Nat :=
  let name := if g < imports.length then imports.getD g ""
    else ((own[g - imports.length]?).map (·.name)).getD ""
  idx.getD (Mod.origName origOf name) 0

/-- Whether function `g` of a module's view, with `base` imports and own functions `own`, is an own
function other than the entry function. -/
def Mod.openKeep (base : Nat) (own : List Lin.Fn) (g : Nat) : Bool :=
  decide (base ≤ g) && match own[g - base]? with
    | some fn => fn.name != entrySym
    | none => false

/-- The names that the calls with reference arguments of a term call, in the term and in the bodies
of its calls of functions that the table `T` does not hold. A call of a function of `T` carries that
function's body, whose own names are read once from `T`. This is data. -/
def _root_.Millipede.Exp.refCallees (T : FnTable) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → List String
  | _, _, .let_ e₁ e₂ => e₁.refCallees T ++ e₂.refCallees T
  | _, _, .ite _ e₁ e₂ => e₁.refCallees T ++ e₂.refCallees T
  | _, _, .match_ _ eE eO => eE.refCallees T ++ eO.refCallees T
  | _, _, .extMut _ _ k => k.refCallees T
  | _, _, .callB name body _ => if (T.get? name).isSome then [] else body.refCallees T
  | _, _, .put _ _ _ k => k.refCallees T
  | _, _, .take (dflt := _) _ _ k => k.refCallees T
  | _, _, .borrowShr _ body k => body.refCallees T ++ k.refCallees T
  | _, _, .borrowMut _ body k => body.refCallees T ++ k.refCallees T
  | _, _, .borrowMut2 _ body k => body.refCallees T ++ k.refCallees T
  | _, _, .assign _ _ k => k.refCallees T
  | _, _, .case _ _ eP eQ => eP.refCallees T ++ eQ.refCallees T
  | _, _, .callRefB name _ body _ k =>
    name :: ((if (T.get? name).isSome then [] else body.refCallees T) ++ k.refCallees T)
  | _, _, .loop _ _ _ c body k => c.refCallees T ++ body.refCallees T ++ k.refCallees T
  | _, _, _ => []

/-- Whether the function at the new number of each of the `base` imports, named `names`, in the
whole program's linearized functions `funs`, has the import's name, which holds no `#` and which no
other function of `funs` has, alone or followed by a `#` suffix, and is not among the names `refs`
that calls with reference arguments call. A call of an import is then known by its callee's name,
and every call of an import passes its arguments by value. -/
def Mod.openImpsNamed (funs : List Lin.Fn) (base : Nat) (renumbering : Nat → Nat)
    (names refs : List String) : Bool :=
  (List.range base).all fun g =>
    match funs[renumbering g]? with
    | some fn => fn.name == names.getD g "" && !refs.contains fn.name &&
        !fn.name.toList.contains '#' && funs.zipIdx.all fun (fi, i) =>
        i == renumbering g ||
          !(fi.name == fn.name || (fn.name ++ "#").toList.isPrefixOf fi.name.toList)
    | none => false

/-- Whether the view of module `s` renumbers into the whole program's linearized functions `funs`,
of which the first `n` are the table's, with numbers by name `idx` and the copied functions'
names `origOf`. The imports go to distinct numbers whose functions have the imports' names, which
no other function shares and which are not among the names `refs` that calls with reference
arguments call (`Mod.openImpsNamed`). Each own function other than the entry
function goes to a table function of its name, or of the name its copy copies, that no import
goes to and that is the function with its calls renumbered, and it calls only imports and such
functions. -/
def Mod.openCheck (funs : List Lin.Fn) (n : Nat) (idx : Std.HashMap String Nat)
    (origOf : String → String) (refs : List String) (s : Src) : Bool :=
  let base := s.imports.length
  let renumbering := Mod.openRen idx origOf s.imports s.lin
  let keep := Mod.openKeep base s.lin
  let fa := funs.toArray
  decide ((List.range base).map renumbering).Nodup && Mod.openImpsNamed funs base renumbering s.imports refs &&
  s.lin.zipIdx.all fun (fn, k) => !keep (base + k) ||
    (decide (renumbering (base + k) < n) &&
      (List.range base).all (fun g => renumbering g != renumbering (base + k)) &&
      match fa[renumbering (base + k)]? with
      | some fn' => fn'.name == Mod.origName origOf fn.name && fn'.frame == fn.frame && fn'.data == fn.data &&
          fn'.code == fn.code.map (Lin.Instr.ren renumbering) && fn'.ret == fn.ret &&
          fn.code.all fun | .call g _ _ => decide (g < base) || keep g | _ => true
      | none => false)

/-- Whether the entry function of module `s`, when the module holds it, is function `n` of the whole
program's linearized functions `funs`, which is their entry function, with its calls renumbered as
`Mod.openCheck` renumbers them, and calls only imports and own functions other than the entry
function. The renumbering of a module's view into `funs` then keeps its entry function too. -/
def Mod.openEntryCheck (funs : List Lin.Fn) (n : Nat) (idx : Std.HashMap String Nat)
    (origOf : String → String) (s : Src) : Bool :=
  let base := s.imports.length
  let renumbering := Mod.openRen idx origOf s.imports s.lin
  let keep := Mod.openKeep base s.lin
  s.lin.all fun fn => fn.name != entrySym ||
    match funs[n]? with
    | some fn' => fn'.frame == fn.frame && fn'.data == fn.data && fn'.code == fn.code.map (Lin.Instr.ren renumbering) &&
        fn'.ret == fn.ret && fn.code.all fun | .call g _ _ => decide (g < base) || keep g | _ => true
    | none => false

/-- Whether the table `tab` of the lowered program with the added functions starts with the
functions of the lowered program `l` itself, unchanged and at their numbers, so that the added
functions move no function of the program. -/
def Mod.keepsTab (l : Compile.Lowered) (tab : Flat.Tab.Prog) : Bool :=
  tab.funs.take l.tab.funs.length == l.tab.funs

/-- Whether the program `q` calls no added function of `extras` with reference arguments in its
`init` or `step`, outside the bodies of the added functions it calls. -/
def Mod.extrasByValue (extras : FnTable) (q : Program) : Bool :=
  (q.init.refCallees extras ++ q.step.refCallees extras).all fun n => (extras.get? n).isNone

/-- Whether the functions `extras` that the driver adds to a program can be found again by name in
the modules: their names are distinct and nonempty, none of them is the entry function's name or
holds the `#` of an instance name or the `%` of a private copy's name, and the table lowering
accepts each body, so that it adds every one of them. -/
def Mod.extrasNamed (extras : FnTable) : Bool :=
  decide (extras.map (·.name)).Nodup &&
    extras.all fun f => f.body.memOk && f.name != "" && f.name != Mod.entrySym &&
      !f.name.toList.contains '#' && !f.name.toList.contains '%'

/-- Whether every body of the functions `extras` passes the borrow checker and carries its
certificates, which the source proof of an export needs of the added function it compiles. -/
def Mod.extrasChecked (extras : FnTable) : Bool :=
  extras.all fun f => f.body.wf && f.body.certified

/-- Refuses functions `extras` that `Mod.extrasNamed` or `Mod.extrasChecked` does not accept. -/
def Mod.checkExtras (extras : FnTable) : Except String Unit :=
  if Mod.extrasNamed extras then
    if Mod.extrasChecked extras then pure ()
    else throw "modules: an added function's body fails the borrow checker or lacks its certificates"
  else throw "modules: two added functions with one name, or an added function the modules cannot name"

/-- The modules that `compileModular` splits program `p` into for target `t`: it optimises `p`
with the added functions `extras` as imports, whose bodies the passes keep at their call sites, lowers it, adds the functions `extras` when `Mod.checkExtras` accepts them, gives each module private copies of the functions of other
modules that it calls, splits the program with `modOf` and `top`, and refuses the split unless the
linearized program renumbers into the program the modules make together, the last module holds
the entry function, the added functions leave the lowered program's functions at their numbers
(`Mod.keepsTab`), the program's `init` and `step` pass no references to an added function
(`Mod.extrasByValue`), and each module's view renumbers into the linearized program with the added
functions (`Mod.openCheck`). -/
def Mod.driverSplit (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (t : Target) : Except String (List Src) := do
  let q := Mod.optimized o t p (extras.map (·.name))
  let l ← Compile.lowerAt q
  Mod.checkExtras extras
  let cp := Mod.privatize modOf top o.opt.noInline (Mod.withExtras [] extras l)
  let srcs ← Mod.split (cp.modOf modOf) top "program" ⟨"", "", [], []⟩ cp.lowered (extras ++ Mod.coreDefs q)
  unless Mod.foldCheck l (Mod.combined srcs).1 cp.origOf do
    throw "modules: the modules' functions do not renumber the program's"
  unless srcs.getLast?.any (·.top.isSome) do
    throw "modules: the last module does not hold the entry function"
  let tab := (Mod.withExtras [] extras l).tab
  let funs := (Lin.linearizeTab tab l.mainData).funs
  let idx := Mod.openIdx funs
  let refs := extras.flatMap fun f => f.body.refCallees extras
  unless Mod.keepsTab l tab && Mod.extrasByValue extras q do
    throw "modules: the added functions move a function of the program, or the program passes references to one"
  unless srcs.all (fun s => Mod.openCheck funs tab.funs.length idx cp.origOf refs s &&
      Mod.openEntryCheck funs tab.funs.length idx cp.origOf s) do
    throw "modules: a module's functions do not renumber the program's with the added functions"
  pure srcs

/-- The compiler that compiles program `p` module by module, as the driver does: it runs the Core
passes of `o`, lowers the program, adds the functions `extras`, gives each module a private copy of
each function of another module that it calls and that `o` does not keep from the inliner, splits
the program with `modOf` and `top` as `Mod.split` does, checks that the linearized program
renumbers into the program the modules make together with its copies, checks that the last module
holds the entry function, compiles each module and links the objects. -/
def compileModular (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (t : Target) : Except String ByteArray := do
  let some T := Mod.Tgt.of? t o | throw ("compile: unsupported target " ++ t.name)
  let srcs ← Mod.driverSplit o modOf top extras p t
  Mod.checkExportStack t.frameModel (extras ++ Mod.coreDefs p)
    (extras ++ Mod.coreDefs (Mod.optimized o t p (extras.map (·.name)))) (srcs.flatMap fun s => s.fns.map (·.name))
  let outs ← Mod.compileAll T o srcs
  Mod.checkExportFrame (extras ++ Mod.coreDefs p) outs
  let bs ← Mod.link T outs
  pure ⟨bs.toArray⟩


namespace Mod

/-- Every function that a successful `compileModular` exports from one of its modules has a source
definition in program `p` and an optimised definition in the program it compiles that meets what an importer assuming the source
needs under the target's frame model (`StackRefines`): no larger Core stack charge and the source's word
parameters and word result. A module that imports the
function assumes the source definition, so the export fits the importer's assumptions. The proof
reads the check `checkExportStack` that the compile runs after it splits the program. -/
theorem compile_exportRefinesStack {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {b : ByteArray}
    (h : compileModular o modOf top extras p t = .ok b) :
    ∃ srcs, driverSplit o modOf top extras p t = .ok srcs ∧
      ∀ s ∈ srcs, ∀ f ∈ s.fns, ∃ f0 fe,
        resultDef (extras ++ coreDefs p) f.name = some f0 ∧
        resultDef (extras ++ coreDefs (optimized o t p (extras.map (·.name)))) f.name = some fe ∧
        StackRefines t.frameModel f0 fe ∧
        -- both tables define the name, or both only as a private copy
        ((extras ++ coreDefs p).get? f.name).isSome =
          ((extras ++ coreDefs (optimized o t p (extras.map (·.name)))).get? f.name).isSome := by
  unfold compileModular at h
  -- the compile ran the split and then the check, or it failed
  cases hT : Tgt.of? t o with
  | none => simp [hT, throw, throwThe, MonadExceptOf.throw] at h
  | some T =>
    cases hd : driverSplit o modOf top extras p t with
    | error e => simp [hT, hd, bind, Except.bind] at h
    | ok srcs =>
      cases hc : checkExportStack t.frameModel (extras ++ coreDefs p)
          (extras ++ coreDefs (optimized o t p (extras.map (·.name)))) (srcs.flatMap fun s => s.fns.map (·.name)) with
      | error e => simp [hT, hd, hc, bind, Except.bind] at h
      | ok u =>
        refine ⟨srcs, rfl, fun s hs f hf => ?_⟩
        have hm : f.name ∈ srcs.flatMap fun s => s.fns.map (·.name) :=
          List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hf⟩
        obtain ⟨f0, fe, h0, he, R⟩ := checkExportStack_ok hc _ hm
        exact ⟨f0, fe, h0, he, R, checkExportStack_keys hc _ hm⟩

/-- Every export of a module that a successful `compileModular` compiles, other than the entry
function, has a source definition in program `p` whose block fits in the stack that the export
records. A module that imports the function sets up that block for each call, so the call stays
within the stack the importer counted for the export. The proof reads the check
`checkExportFrame` that the compile runs after it compiles the modules. -/
theorem compile_exportFrame {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {t : Target} {b : ByteArray}
    (h : compileModular o modOf top extras p t = .ok b) :
    ∃ T srcs outs, Tgt.of? t o = some T ∧ driverSplit o modOf top extras p t = .ok srcs ∧
      compileAll T o srcs = .ok outs ∧
      ∀ out ∈ outs, ∀ sg ∈ out.exports, sg.name ≠ entrySym → ∃ f0,
        resultDef (extras ++ coreDefs p) sg.name = some f0 ∧ (Flat.callFrame f0.body).data ≤ sg.stack := by
  unfold compileModular at h
  -- the compile ran the split, the stack check, the module compiles and then the frame check
  cases hT : Tgt.of? t o with
  | none => simp [hT, throw, throwThe, MonadExceptOf.throw] at h
  | some T =>
    cases hd : driverSplit o modOf top extras p t with
    | error e => simp [hT, hd, bind, Except.bind] at h
    | ok srcs =>
      cases hc : checkExportStack t.frameModel (extras ++ coreDefs p)
          (extras ++ coreDefs (optimized o t p (extras.map (·.name)))) (srcs.flatMap fun s => s.fns.map (·.name)) with
      | error e => simp [hT, hd, hc, bind, Except.bind] at h
      | ok u =>
        cases ho : compileAll T o srcs with
        | error e => simp [hT, hd, hc, ho, bind, Except.bind] at h
        | ok outs =>
          cases hf : checkExportFrame (extras ++ coreDefs p) outs with
          | error e => simp [hT, hd, hc, ho, hf, bind, Except.bind] at h
          | ok v => exact ⟨T, srcs, outs, rfl, rfl, ho, checkExportFrame_ok hf⟩

end Mod

/-- Every function of a unit that a successful `Entry.split` gives has a source definition in the
entry's program, or among `extras`, and an optimised definition in the program after the Core
passes that meets what an importer assuming the source needs (`StackRefines`), as `Mod.compile_exportRefinesStack` says for `compileModular`. -/
theorem Entry.split_exportRefinesStack {e : Entry} {t : Target} {modOf : String → String}
    {top : String} {extras : FnTable} {separate copies : Bool} {us : Mod.Units}
    (h : e.split t modOf top extras separate copies = .ok us) :
    ∀ s ∈ us.srcs, ∀ f ∈ s.fns, ∃ f0 fe,
      Mod.resultDef (extras ++ Mod.coreDefs e.prog) f.name = some f0 ∧
      Mod.resultDef (extras ++ Mod.coreDefs (e.optimized t).1) f.name = some fe ∧
      Mod.StackRefines t.frameModel f0 fe := by
  unfold Entry.split at h
  -- the split ran the check on the units it returns
  generalize e.optimized t = r at h ⊢
  obtain ⟨q, lowered⟩ := r
  cases hl : lowered with
  | error err => simp [hl, Except.map, Except.bind] at h
  | ok l =>
    simp only [hl, Except.map, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i srcs _ u hc
        cases h
        intro s hs f hf
        exact Mod.checkExportStack_ok hc _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hf⟩)

end Millipede
