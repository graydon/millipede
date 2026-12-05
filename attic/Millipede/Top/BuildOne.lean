module

public import Millipede.Top.Modules
public import Millipede.Top.ModFront

@[expose] public section

/-!
# A whole program as one module

`Mod.buildOne o p t` compiles program `p` as a single module that imports nothing and holds every
function and the entry function. It runs the Core passes of `o` on the program, lowers it, splits
it into the one module, compiles that module with `Mod.compile` and links it alone with
`Mod.link`, which returns the file's bytes. Only the targets of `Mod.Tgt.of?` are supported, and a
program that calls C functions is refused as `Mod.compile` refuses it.

`Mod.buildLib o l t` builds a program over a library `l` in the same way, over the library's table,
so that each function of the library is lowered once. `Mod.buildLib_eq` proves that it gives the
bytes of `Mod.buildOne`, from `Mod.buildOne_tab`, which says that the table never changes the
result.
-/

namespace Millipede

namespace Mod

/-- The module of the lowered program `l` as one module named `main`, compiled for target `t`
under options `o` and linked alone, with the compiled module. `defs` defines the functions, which
the split reads for the result types of exports, and none is needed when no function is exported. -/
def buildLowered (o : Compile.Options) (t : Target) (l : Compile.Lowered) (defs : FnTable := []) :
    Except String (List UInt8 × List Out) := do
  let some T := Tgt.of? t o | throw ("compile: unsupported target " ++ t.name)
  let srcs ← splitUnits (fun _ => "main") "main" "program" ⟨"", "", [], []⟩ l defs
  let outs ← compileAll T (options o) srcs
  let bs ← link T outs
  pure (bs, outs)

/-- The bytes of the executable file of program `p` compiled as one module for target `t` under
options `o`, lowered over the table `tab` of its named functions when there is one, so that each of
them is lowered once. For x64 Linux the module is built by `Mod.build` from a source with no
imports, no exports and `p` as the root program, and linked alone. Other targets, which `Mod.build`
does not compile, run the Core passes of `o`, lower the program and compile its single unit. -/
def buildOne (o : Compile.Options) (p : Program) (t : Target) (tab : Option (ProgTab p) := none) :
    Except String ByteArray := do
  if t.name == x64Linux.name then
    let m : ModSrc := { name := "main", own := coreDefs p, exports := [], imports := [], cImports := [],
                        root := some p,
                        tab := tab.map fun tab => ⟨tab.T, tab.distinct, tab.coh.1,
                          fun _ h => by cases h; exact tab.coh, fun _ h => by simp [Mod.extrasOf] at h⟩ }
    let out ← build o m (fun _ => none)
    let bs ← link (x64Tgt o) [out]
    pure ⟨bs.toArray⟩
  else
    let some T := Tgt.of? t o | throw ("compile: unsupported target " ++ t.name)
    let ol := optimizedL o T.target p [] tab
    let l ← ol.lowered
    let (bs, _) ← buildLowered o t l (coreDefs ol.prog)
    pure ⟨bs.toArray⟩

/-- `buildOne` with or without a table gives the same bytes, so the table changes the time the
build takes and never its result. The front is the only part that reads the table
(`Mod.front_tab`), and the other targets read it through `Mod.optimizedL`. -/
theorem buildOne_tab (o : Compile.Options) (p : Program) (t : Target) (tab : Option (ProgTab p)) :
    buildOne o p t tab = buildOne o p t none := by
  dsimp only [buildOne]
  rw [build_tab]
  simp only [optimizedL_prog, optimizedL_lowered]; rfl

/-- The bytes of the executable file of the program `p` over the library `l`, compiled as one
module for target `t` under options `o`. It compiles the library's closed program, which is `p`,
over the library's table (`Compile.Lib.progTab`), so that each function of the library is checked,
optimised and lowered once. -/
def buildLib (o : Compile.Options) {p : Program} (l : Compile.Lib p) (t : Target) :
    Except String ByteArray :=
  buildOne o l.lp.closed t (some l.progTab)

/-- `buildLib` gives the bytes of `buildOne` on the program. -/
theorem buildLib_eq (o : Compile.Options) {p : Program} (l : Compile.Lib p) (t : Target) :
    buildLib o l t = buildOne o p t := by
  rw [buildLib, buildOne_tab]
  obtain ⟨lp, closed, named, distinct⟩ := l
  subst closed; rfl

/-- Writes the executable file of `p` for x64 Linux under options `o` to `out`, built by
`Mod.buildOne`, and marks it executable. It throws the refusal when `p` does not build. -/
def writeOne (p : Program) (out : String) (o : Compile.Options := {}) : IO Unit := do
  match buildOne o p x64Linux with
  | .error e => throw (IO.userError e)
  | .ok b =>
    IO.FS.writeBinFile out b
    IO.setAccessRights out
      { user := { read := true, write := true, execution := true },
        group := { read := true, execution := true },
        other := { read := true, execution := true } }

end Mod

end Millipede
