# Tools

This part of the reference describes the commands that report on a program, compile it and audit
the proofs it rests on, together with the compiler backend `mpc`.

| form | does |
|---|---|
| `#mp_cost f`, `#mp_cost f with costModel` | prints the static cost bound of `f` |
| `#mp_analyse f` | prints what the analyser certified for `f` |
| `#mp_report X` | prints a program's figures and how each proof was made |
| `#mp_emit_modules p "dir"` | writes a program's module units |
| `lake exe mpc --module UNIT --sigs DIR -o OBJ`, `mpc --link OBJ… -o FILE` | compiles one module unit, links module objects |
| `#mp_emit_mods p "dir"` | writes a program's build units, one per module |
| `#mp_emit_mod "dir"` | writes the interface unit of the Lean module it ends |
| `lake exe mpc --build UNIT… -o FILE` | compiles build units in order and links them |
| `mp_entry% "name" "desc" p` | a registry entry, which scripts/check/units.sh builds |
| `#audit`, `#audit X` | checks the axioms that theorems depend on |
| `#audit_ledger` | prints the skeleton of the assumption ledger |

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

## Core passes and the library

The options `mp.opt.inline`, `mp.opt.fold`, `mp.opt.dce` and `mp.opt.strength` switch the Core
optimisation pass of that name on or off, and all four are on by default. The correctness
theorem covers every setting of these options. The option `mp.lib`, on by default, makes `mp
program` build the library of the program's named functions, from which the compiler checks,
optimises and lowers each function once; without the library, a callee is lowered at each of its
calls. `mp program` places each function's by-name term in the library, after its callees, and
proves from each function's `f.close_eq` that the library's closure holds the functions' terms. The
compiler lowers the library program's closed program through the table of that closure, which is
coherent because every body of the library calls by name and the names are distinct, so `mp
program` builds the library without reading a body. `#mp_emit_mods` and `mp_entry%` build it
where they emit a program that has none, such as an instance of a generic `mp program`.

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

## #mp_emit_mod

`#mp_emit_mod "dir"` ends a Lean module and writes `dir/M.mpb`, the interface unit of that module
`M`. The unit lists the module's functions that have an interface `f.iface` and the functions of
other modules that they call, each by its symbol with the declaration it was built from and that
declaration's hash. An import's entry is read from the public constant `g.iface` of its module,
so the command reads no body of another module, and an edit of a body that keeps the function's
type and contract leaves the unit's bytes as they were. The unit holds no compiled code.

## #mp_emit_mods

`#mp_emit_mods p "dir"` writes a build unit `dir/M.mpb` for each module `M` of the program `p` and
`dir/modules.txt`, which lists the unit files in the order of compilation. The modules are those of
`#mp_mod_srcs`, one for each Lean module that declares a function of the program, and the command
declares them first when they are missing. Under `set_option mp.emit.oneModule true`, and for a
program without a library of named functions, the program is one module named `main` that holds
every function. Each unit holds its module after the Core passes and lowering, with the size of
the block that each call of an import pushes, the C functions the program calls, and the names of
the program's safety theorem and of the theorem that its modules fit together. The command refuses
a program whose `p.safe` is not proved, a program proved safe only for 32-bit sizes, and a module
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
program `p` and its proof `p.safe`. It refuses a program whose `p.safe` is not proved, naming what is missing,. The registry
is `Examples.registry` in `Millipede/Top/Examples.lean`:

```lean
mp_entry% "exit42" "exit(42)" exit42
```

## mpc

`lake exe mpc --build UNIT… -o FILE` compiles build units in order and links them into the ELF
file `FILE`, and writes its ledger next to it; when the units declare C functions it writes a
relocatable object for the system linker instead and prints its entry symbol and stack bound. The
module-unit commands `--module` and `--link` are those of `#mp_emit_modules` above. `--target T`
selects the target, which is `x64-linux` or `arm64-linux`, and whose default is `x64-linux` or the
value of the environment variable `MP_TARGET`; any other name is refused. Calls follow the standard
C calling convention. `--no-idops`, `--no-copies`, `--no-jumps` and `--no-branches` each turn off
one backend improvement.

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
