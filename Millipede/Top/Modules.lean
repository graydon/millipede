module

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
and the names it imports. The module of the program also gets the data region's size as a form
over the call sites of `init` and `step`, in which each site names the table functions that the
main statement calls under the site's callee name, so the link sizes the region from the memory
needs that the modules export.

`compileModular o mod p t` runs the Core passes of `o` on `p` at the target's models, lowers it,
splits it, compiles the modules in
order, each against the signatures that the modules before it export, and links them. It is the
pipeline that `#mp_emit_modules`, `mpc --module` and `mpc --link` run through files.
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
  for r in byName fs do
    -- a depth-first walk with an explicit stack of (function, callees still to visit)
    let mut stack : List (Nat × List Nat) := []
    if !done.contains r then
      done := done.insert r ()
      stack := [(r, byName ((calls r).filter inMod.contains))]
    for _ in [0:4 * fs.length + 4] do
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

/-- Whether `n` is a table name of the callee named `cn`: that name, or that name with a hash. -/
def tableNameOf (cn n : String) : Bool := n == cn || n.startsWith (cn ++ "#")

/-- Splits the lowered program `l`, named `prog`, into modules, where `modOf n` is the module of
the function with table name `n` and `top` the module of the program, which holds the entry
function. `form` is the program's `Program.memForm`, whose sites name callees by their names in
Core; each site names instead every function that the main statement calls under that name. -/
def split (modOf : String → String) (top prog : String) (info : Info) (form : MemForm)
    (l : Compile.Lowered) : Except String (List Src) := do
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
  let mainCalls := l.tab.main.calls.eraseDups
  let mut sites : List (Nat × String) := []
  for (o, cn) in form.sites do
    let gs := mainCalls.filter fun g => tableNameOf cn (nameAt g)
    if gs.isEmpty then
      throw s!"modules: the program calls {cn}, which the main statement does not call"
    sites := sites ++ gs.map fun g => (o, nameAt g)
  let topForm : MemForm := { form with sites }
  let byMod : Std.HashMap String (List Nat) := (List.range n).foldr (fun i h =>
    h.insert (modAt i) (i :: h.getD (modAt i) [])) {}
  let mut out : Array Src := #[]
  for m in ord do
    let mine := ownOrder nameAt callsAt (byMod.getD m [])
    let allCalls := (mine.flatMap callsAt) ++ (if m == top then l.tab.main.calls else [])
    let ext := (allCalls.filter fun g => modAt g != m).eraseDups
    let ext := (ext.toArray.qsort fun a b => nameAt a < nameAt b).toList
    let base := ext.length
    let loc : Std.HashMap Nat Nat :=
      ((ext.zipIdx).foldl (fun h (g, k) => h.insert g k) {} : Std.HashMap Nat Nat) |>
        fun h => (mine.zipIdx).foldl (fun h (g, k) => h.insert g (base + k)) h
    let π := fun g => loc.getD g 0
    let own := mine.map fun i => { fs[i]! with body := fs[i]!.body.mapCalls π }
    let deps := ext.foldl (fun acc g => let d := modAt g; if acc.contains d then acc else acc ++ [d]) []
    out := out.push { prog, name := m, fns := own, imports := ext.map nameAt, deps,
                      top := if m == top then some (l.tab.main.mapCalls π, l.tab.frame, topForm) else none,
                      info := if m == top then some info else none }
  return out.toList

/-! ## Instances and `inline` -/

/-- Whether the table name `n` names an instance of a generic function, `g$…`, possibly with a
suffix `#h`. -/
def isInstance (n : String) : Bool := ((n.splitOn "#").headD n).any (· == '$')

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

/-- The program that module compilation compiles for program `p` under options `o` at target `t`.
It is `p` after the Core passes of `o` at the target's cost and frame models, or `p` itself when
`p` fails the checks before lowering, which the lowering then reports. -/
def Mod.optimized (o : Compile.Options) (t : Target) (p : Program) : Program :=
  if Compile.checks p then o.opt.optimize t.κ t.φ p else p

/-- The program that module compilation compiles is an optimisation of the source. -/
theorem Mod.optimized_sim (o : Compile.Options) (t : Target) (p : Program) :
    (Mod.optimized o t p).Sim t.κ t.φ p := by
  unfold Mod.optimized; split
  · exact o.opt.optimize_sim t.κ t.φ p
  · exact Opt.Sim.refl p

/-- The program of entry `e` after the Core passes of the default options, in which the inliner
leaves the entry's `noInline` callees called, at the cost and frame models of x64 Linux, with its
lowered form. An entry with a library is optimised and lowered over the library's table, with
each function of the library visited once. The units of every target are made from it. -/
def Entry.optimized (e : Entry) : Program × Except String Compile.Lowered :=
  let o := e.options {}
  match e.lib with
  | some l =>
    let q := l.lp.closed
    if o.opt.passes.isEmpty || !Compile.checksT l.T q then (q, Compile.lowerAtT l.T q)
    else
      let st := o.opt.optimizeT x64Linux.κ x64Linux.φ q l.T l.coh l.T_distinct
      (st.prog, Compile.lowerAtSt st)
  | none => let q := Mod.optimized o x64Linux e.prog; (q, Compile.lowerAt q)

/-- The lowered program of entry `e` after the Core passes, as `Entry.optimized` gives it. -/
def Entry.lowered (e : Entry) : Except String Compile.Lowered := e.optimized.2

/-- The arguments that pass the variables of the context `ps`, in order, into a context `Γ` that
holds them where `f` says. -/
def varArgs (Γ : List Ty) : (ps : List Ty) → (∀ {t : Ty}, Mem t ps → Mem t Γ) → Args Γ ps
  | [], _ => .nil
  | _ :: ps, f => .cons (.var (f .here)) (varArgs Γ ps fun m => f (.there m))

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
    (Flat.Tab.addFnT { f with name := (f.name.splitOn "#").headD f.name } t).2) ⟨#[], ∅⟩, ∅, ∅⟩
  let st := extras.foldl (fun st f =>
    if f.body.memOk then
      (Flat.lowerT (T ++ extras) (.callB f.name f.body (varArgs f.ps f.ps id)) .none
        (Flat.paramLocs f.body.wordParam f.ps 0 0) (Flat.ctxSize f.ps) 0 st).2
    else st) st0
  { l with tab := { l.tab with funs := Flat.Tab.nameFns st.t.fns.toList } }

/-- The lowered program of entry `e` with the functions `extras` added, as `Mod.withExtras`
adds them. -/
def Entry.loweredWith (e : Entry) (extras : FnTable) : Except String Compile.Lowered :=
  e.lowered.map (Mod.withExtras ((e.lib.map (·.T)).getD []) extras)

/-- The table names of the functions of entry `e`'s lowered program with `extras` added, whose
modules the caller finds. -/
def Entry.tableNames (e : Entry) (extras : FnTable := []) : List String :=
  match e.loweredWith extras with
  | .ok l => l.tab.funs.map (·.name)
  | .error _ => []

/-- What the ledger of entry `e` prints. -/
def Entry.info (e : Entry) : Mod.Info :=
  { desc := e.desc, safeThm := e.safeThm, externs := e.externs,
    facts := targets.map fun t => let f := e.facts t; (t.name, f.stack, f.cost0, f.cost1) }

/-- The units of entry `e` with the functions `extras` added, where `modOf` gives the module of
each table name and `top` the module of the program. With `separate` an instance has a unit of its
own when `Mod.unitOf` gives it one. -/
def Entry.split (e : Entry) (modOf : String → String) (top : String) (extras : FnTable := [])
    (separate : Bool := true) : Except String (List Mod.Src) :=
  (e.loweredWith extras).bind fun l =>
    Mod.split (if separate then Mod.unitOf modOf l else modOf) top e.name e.info
      e.optimized.1.memForm l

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
    "  program. The tests of scripts/modules-check.sh compare these images with compile's. The",
    "  pipeline lowers the program without Core passes, compiles each module against the signatures",
    "  that the modules it calls export, and links the objects; the stack bound the image asks for is",
    "  computed from every function's frame and callees (Mod.stackOf_eq).",
    (match f with
     | some (st, c0, c1) => s!"  the source's bounds, which the statement would carry to these bytes: stack p.stackBytes = {st} bytes; reactor step 0 within {c0} instructions, every later step within {c1}"
     | none => "  (no facts for this target)"),
    "",
    "== Trusted ==",
    "The same as for compile: the Lean kernel and compiler, the ISA, loader and system-call models; see",
    "the ledger that #mp_compile writes for the same program and target.",
    ""]

/-- Writes the module units of entry `e` with the functions `extras` added to the directory `dir`,
one file `NAME.mpm` for each module, where `mods` gives the module of each table name and `top` the module of the program, and
the list `modules.txt` of the modules in the order of compilation, each line a module's name
followed by the modules it calls into. An instance of a generic function has a unit of its own in
its module's directory when `Mod.unitOf` gives it one, and is written only when a unit needs it,
as `Mod.neededInstances` finds them; `instances.txt` lists each such unit followed by the units
that call it. Without `separate` every instance is in its module's unit. It returns the number of
units. -/
def Entry.writeModules (e : Entry) (mods : List (String × String)) (top dir : String)
    (extras : FnTable := []) (separate : Bool := true) : IO (Except String Nat) := do
  let m : Std.HashMap String String := mods.foldl (fun m (n, d) => m.insert n d) {}
  match e.split (m.getD · top) top extras separate with
  | .error err => return .error err
  | .ok srcs =>
    let unit := match e.loweredWith extras with
      | .ok l => if separate then Mod.unitOf (m.getD · top) l else (m.getD · top)
      | .error _ => (m.getD · top)
    let insts := Mod.neededInstances srcs unit
    let srcs := srcs.filter fun s => !s.name.any (· == '/') || insts.contains s.name
    IO.FS.createDirAll dir
    for s in srcs do
      let f := System.FilePath.mk dir / (s.name ++ ".mpm")
      if let some d := f.parent then IO.FS.createDirAll d
      IO.FS.writeBinFile f ⟨(ModuleFile.write s).toArray⟩
    IO.FS.writeFile (System.FilePath.mk dir / "modules.txt")
      (String.join (srcs.map fun s => " ".intercalate (s.name :: s.deps) ++ "\n"))
    IO.FS.writeFile (System.FilePath.mk dir / "instances.txt")
      (String.join (insts.map fun u =>
        " ".intercalate (u :: (srcs.filter (·.imports.any (unit · == u))).map (·.name)) ++ "\n"))
    return .ok srcs.length

/-! ## The program the modules make together -/

/-- The Lin program that the modules `srcs` make together, in their order: each module's functions
follow those of the modules before it, a call names its callee's number in this program, the entry
function comes last, and the data region's size is what the top module's form gives with the
memory needs of the modules' functions, as the link computes it. With it come the numbers of the
functions by name. -/
def Mod.combined (srcs : List Src) : Lin.Prog × Std.HashMap String Nat :=
  let (funs, idx) := Mod.renumber srcs (srcs.map (·.lin))
  ({ funs, main := funs.length - 1,
     mem := match (srcs.flatMap fun s => (s.top.map (·.2.2)).toList).getLast? with
       | some f => Mod.regionOf (Mod.mapOfList (srcs.flatMap Src.memList)) f
       | none => 0 },
    idx)

/-- The compiler that compiles program `p` module by module, as the driver does: it runs the Core
passes of `o`, lowers the program, adds the functions `extras`, splits it with `modOf` and `top`
as `Mod.split` does, checks that the program the modules make together renumbers the linearized
program, checks that the last module holds the entry function, compiles each module and links the
objects. -/
def compileModular (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (p : Program) (t : Target) : Except String ByteArray := do
  let some T := Mod.Tgt.of? t o | throw ("compile: unsupported target " ++ t.name)
  let q := Mod.optimized o t p
  let l ← Compile.lowerAt q
  let le := Mod.withExtras [] extras l
  let srcs ← Mod.split modOf top "program" ⟨"", "", [], []⟩ q.memForm le
  let names ← Mod.tableNames le.tab.funs.toArray
  let (Q, idx) := Mod.combined srcs
  let n := l.tab.funs.length
  let π := fun i => if i < n then idx.getD (names[i]?.getD "") 0 else idx.getD Mod.entrySym 0
  unless Lin.Renum.check (Lin.linearizeTab l.tab l.memBytes) Q π && RegAlloc.wfCheck Q do
    throw "modules: the modules' functions do not renumber the program's"
  unless srcs.getLast?.any (·.top.isSome) do
    throw "modules: the last module does not hold the entry function"
  let outs ← Mod.compileAll T o srcs
  let bs ← Mod.link T outs
  pure ⟨bs.toArray⟩

end Millipede
