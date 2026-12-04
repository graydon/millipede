# Tools

This part of the reference describes the commands that report on a program, compile it and audit
the proofs it rests on, together with the compiler backend `mpc`.

| form | does |
|---|---|
| `#mp_cost f`, `#mp_cost f with costModel` | prints the static cost bound of `f` |
| `#mp_analyse f` | prints what the analyser certified for `f` |
| `#mp_report X` | prints a program's figures and how each proof was made |
| `#mp_compile p "out"`, `#mp_compile p "out" "arm64-linux"` | compiles a program to an executable file |
| `#mp_emit p "file"`, `#mp_emit p "file" "arm64-linux"` | writes a program's unit file |
| `#mp_emit_modules p "dir"` | writes a program's module units |
| `lake exe mpc --module UNIT --sigs DIR -o OBJ`, `mpc --link OBJ… -o FILE` | compiles one module unit, links module objects |
| `#mp_emit_mods p "dir"` | writes a program's build units, one per module |
| `lake exe mpc --build UNIT… -o FILE` | compiles build units in order and links them |
| `mp_entry% "name" "desc" p` | a registry entry, whose unit `mpc NAME` compiles |
| `#audit`, `#audit X` | checks the axioms that theorems depend on |
| `#audit_ledger` | prints the skeleton of the assumption ledger |
| `lake exe mpc UNIT -o FILE` | compiles a unit file to an ELF file |
| `lake exe mpc --object UNIT -o OBJ` | compiles a unit whose program calls C functions to an object for the system linker |

## #mp_cost

`#mp_cost f` prints a bound on the cost of running `f` as a formula over a cost model `costModel`, which
gives the cost of each kind of operation. `#mp_cost f with costModel` prints the value of the bound under
the given cost model. From `Tests/MpDef.lean`:

```lean
#mp_cost clampAdd                      -- cost clampAdd ≤ costModel.atom + costModel.ite + 2 * costModel.let_ + 2 * costModel.prim + costModel.word
#mp_cost clampAdd with CostModel.ones  -- cost clampAdd ≤ 7
```

## #mp_analyse

`#mp_analyse f` prints what the verified analyser certified for the obligations of `f`, counting
overflow obligations and other partial operations, and whether `f.safe` is proved. From
`Tests/Tutorial.lean`:

```lean
#mp_analyse closerOf
-- `Millipede.Tests.Tutorial.closerOf`: the analyser certified all (0 overflow, 1 other partial
-- operations); `safe` proved
```

## #mp_report

`#mp_report X` prints the figures of a program and the status of its proofs. `X` is an
`mp program`, any other constant of type `Program`, or an `mp def`.

For a program, the report gives the size of the root, the static footprint, the entry function's data block `p.mainData`, the
stack bound and the number of instructions of `init` and of each step, and the size of the
compiled image, first for x64 and then for arm64. The instruction counts are bounds computed from
the cost model, not measurements. The report then lists each function the program calls, with
its stack bound on each target and how its obligations and contract were established. The status
is one of `none`, for a function with nothing to prove, `automatic`, `mp_auto`, `by hand` or
`open`. A generic function is marked as proved once. The report also notes how many
times wrapping arithmetic flows into an index or a slice bound, and what the analyser certified.
A line after the figures says for which widths of a size the program is proved safe, and for a
program proved at one width it names the chain of `requires` that needs the wider size. A line
`64-bit only` lists the functions whose `requires` states `Word.max = 2^64 - 1`.
When `step` has a contract about events, a line after the figures names the trace theorem
`p.events_reach`, or says that it waits for `mp prove` of the step's contract.

For a generic `mp def`, the report gives the number of variables and how its proofs were
established, and it has no figures, which exist only at a closed instance. From
`Tests/Modules.lean`:

```text
Millipede.Tests.Modules.Echo.echo: generic over 1 variable(s); proved once, for every value of
them (figures: at a closed instance, `#mp_report` of a program)
  obligations automatic; contract automatic
```

## #mp_compile

`#mp_compile p "out"` compiles the program `p` for x64 Linux. It writes the executable file `out`, and
next to it the assumption ledger, a list of what the binary relies on, in a file whose name ends
in `.ledger.txt`. A third argument names the target, `"x64-linux"`, `"arm64-linux"`, `"rv64-linux"`, `"x64-windows"` or
`"arm64-macos"`, and an unknown name is refused before anything is written. The Windows target
writes a PE32+ console image and the macOS target a Mach-O executable with an ad-hoc signature.

The command refuses a program whose `p.safe` is not proved, and its message names what is
missing. A program proved safe only for 64-bit sizes, by `p.safe64`, is compiled only for a target
whose sizes have 64 bits, and the unit file records the widths, so `mpc` refuses it for another
target with the chain of `requires` that needs the wider size. It also refuses a `p.safe` that depends on `sorryAx` or on an axiom of the user, which
`#audit` would reject. The compiler itself may refuse a program it cannot translate, with a
message that names the construct. From `Tests/Tutorial.lean`:

```lean
#mp_compile brackets ".lake/brackets"
```

The options `mp.opt.inline`, `mp.opt.fold`, `mp.opt.dce` and `mp.opt.strength` switch the Core
optimisation pass of that name on or off, and all four are on by default. The correctness
theorem covers every setting of these options. The option `mp.lib`, on by default, makes `mp
program` build the library of the program's named functions, from which the compiler checks,
optimises and lowers each function once; without the library, a callee is lowered at each of its
calls. `mp program` places each function's by-name term in the library, after its callees, and
proves from each function's `f.close_eq` that the library's closure holds the functions' terms. The
compiler lowers the library program's closed program through the table of that closure, which is
coherent because every body of the library calls by name and the names are distinct, so `mp
program` builds the library without reading a body. `#mp_compile`, `#mp_emit` and `mp_entry%`
build it where they emit a program that has none, such as an instance of a generic `mp program`.

## #mp_emit

A unit file holds a program after the compiler's checks, Core passes and lowering, as plain data
that the backend `mpc` compiles without Lean. `#mp_emit p "file"` writes the unit file of the
program `p` for every target, and `lake exe mpc file -o out` then writes the executable file and ledger
that `#mp_compile p "out"` writes. A third argument names the one target to write. The command
refuses a program the way `#mp_compile` does, and the options `mp.opt.inline` to
`mp.opt.strength` act as they do there. The file holds the program optimised by the passes left on and by each
shorter prefix of them, so that `mpc` can fall back to fewer passes.

## #mp_emit_modules

`#mp_emit_modules p "dir"` writes, for each target that module compilation supports, one module
unit `dir/T/M.mpm` for each Lean module `M` that declares a function of `p`, and
`dir/T/modules.txt`, which lists the modules in the order of compilation, each followed by the
modules it calls into. `T` is the target's name, such as `x64-linux`, because the units hold the
program after the Core passes at that target's cost model. A unit holds, besides the functions the
program calls, every closed `mp def` of its module whose parameters are values and whose
obligations are proved, but not the program's `init` unless a function calls it. It also holds a
private copy, named `f%M`, of each `inline` function `f` of another module that its functions
still call after the Core passes. `mpc --module` compiles one unit against the signature files of the modules it calls into
and writes the object and the module's own signature file, `mpc --imports` prints the signatures
a unit imports, and `mpc --link` links the objects and writes the ELF file and its ledger.
`scripts/check/modules.sh --target T UNITDIR BUILDDIR OUT` reads the units of `UNITDIR/T`, compiles only
the modules whose unit or imported signatures changed, and relinks.

## #mp_emit_mods

`#mp_emit_mods p "dir"` writes a build unit `dir/M.mpb` for each module `M` of the program `p` and
`dir/modules.txt`, which lists the unit files in the order of compilation. The modules are those of
`#mp_mod_srcs`, one for each Lean module that declares a function of the program, and the command
declares them first when they are missing. Under `set_option mp.emit.oneModule true`, and for a
program without a library of named functions, the program is one module named `main` that holds
every function. Each unit holds its module after the Core passes and lowering, with the size of
the block that each call of an import pushes, the C functions the program calls, and the names of
the program's safety theorem and of the theorem that its modules fit together. The command refuses
a program the way `#mp_compile` does, a program proved safe only for 32-bit sizes, and a module
that `Mod.build` refuses before it reads other modules' signatures, and then it writes nothing.
The options `mp.opt.inline` to `mp.opt.strength` choose the Core passes. This test writes the
three units of a program whose step calls functions of two other modules:

```lean
#mp_emit_mods mbProg ".lake/test-modbuild"
```

`lake exe mpc --build UNIT… -o FILE` compiles the units in the order given, each against the
signatures of the units before it, and links them into the ELF file `FILE`. One argument that names
a directory stands for the units of its `modules.txt`. When the units declare C functions, `FILE`
is instead a relocatable object for the system linker, and `mpc` prints its entry symbol and stack
bound. The ledger next to `FILE` names the program's theorems and the entry function's stack.

## mp_entry%

`mp_entry% "name" "description" p` is a term that makes an entry of the registry from the
program `p` and its proof `p.safe`. It refuses a program the way `#mp_compile` does. The registry
is `Examples.registry` in `Millipede/Top/Examples.lean`:

```lean
mp_entry% "exit42" "exit(42)" exit42
```

## mpc

`lake exe mpc UNIT -o FILE` compiles a unit file and writes the ELF file and its ledger. `UNIT`
is a path, or the name of a unit in `.lake/units`, which `scripts/check/units.sh` fills with the units
of the registry and `lake exe mpc --list` lists. `--target T` selects the target, which is
`x64-linux`, `arm64-linux`, `rv64-linux`, `x64-windows` or `arm64-macos`, and whose default is `x64-linux` or
the value of the environment variable `MP_TARGET`; any other name is refused. `--no-opt` and
`--no-opt-PASS` choose a configuration of Core passes whose program the unit holds. Calls follow
the standard C calling convention. `--no-idops`, `--no-copies`, `--no-jumps` and `--no-branches`
each turn off one backend improvement. The variable `MP_OPT` also selects passes.

`lake exe mpc --object UNIT -o OBJ` compiles a unit for `x64-linux` to a relocatable object, whose
undefined symbols are the C functions the program calls, and writes the ledger next to it. The
system linker links the object with the C code. The ledger names the theorem that covers the
object, which assumes that the system linker loads the object's code and data at the addresses of
their symbols and starts the program at its entry, and it lists the cost and stack each C function
declares. `mpc` prints the object's entry
symbol and its stack bound. When a C function declares no stack the program's stack has no bound,
and `mpc` and the ledger say that the object relies on the system linker's default stack and name
that function.

## #audit

`#audit X` collects the axioms the theorem `X` depends on and reports an error when one of them
is `sorryAx`, which an incomplete proof leaves, or an axiom of the user. Lean's standard axioms
propext, Classical.choice and Quot.sound are accepted, and so are the axioms that `bv_decide`
adds in the modules that decode and encode instructions. `#audit` with no argument audits every theorem
and axiom of the `Millipede` modules and the current file, and `#audit Ns` does the same under
the namespace `Ns`.

```lean
#audit Seeded.clean   -- #audit: 1 declarations checked, no incomplete proofs, no user axioms
```

`#audit_ledger` prints the skeleton of the assumption ledger, which names the trusted models and
the theorems that rest on compiled code. `scripts/check/audit.sh` runs both commands over the whole
library.
