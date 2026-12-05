# Tools

This part of the reference describes the commands that report on a program, compile it and audit
the proofs it rests on, together with the compiler backend `mpc`.

| form | does |
|---|---|
| `#mp_cost f`, `#mp_cost f with costModel` | prints the static cost bound of `f` |
| `#mp_analyse f` | prints what the analyser certified for `f` |
| `#mp_report X` | prints a program's figures and how each proof was made |
| `#mp_emit_unit p "dir"` | writes a program's build unit, the program as one module |
| `#mp_emit_mod "dir"`, `#mp_emit_mod "dir" for M` | writes the interface unit of a Lean module and declares its source `M.modSrcI` |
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
program` builds the library without reading a body. `#mp_emit_unit` and `mp_entry%` build it
where they emit a program that has none, such as an instance of a generic `mp program`.

## #mp_emit_mod

`#mp_emit_mod "dir"` ends a Lean module and writes `dir/M.mpb`, the interface unit of that module
`M`. The unit lists the module's functions that have an interface `f.iface` and the functions of
other modules that they call, each by its symbol with the declaration it was built from and that
declaration's hash. An import's entry is read from the public constant `g.iface` of its module,
so the command reads no body of another module, and an edit of a body that keeps the function's
type and contract leaves the unit's bytes as they were. The unit holds no compiled code.

The command also declares `M.modSrcI`, the source of the module that `Mod.build` compiles. Its
library holds the module's functions, each placed after the functions it calls, and the instances
of generic functions that they call, which each calling module compiles for itself. Each import is
known by its interface. A module without a
program exports each of its functions that has an interface, and a module with a program exports
nothing and holds the root, which calls `init` and then `step` on `&mut root`. The form
`#mp_emit_mod "dir" for M` does the same for an imported Lean module `M`, as
Tests/EmitModSep.lean does for the modules of `Tests.Sep`.

## #mp_emit_unit

`ModUnit.writeAll o "dir" ms` writes a build unit `dir/M.mpb` for each module source `M` of the list
`ms`, such as the sources that `#mp_emit_mod` declares, and `dir/modules.txt`, which lists the unit
files in the order given. Each unit holds its module after the front of `Mod.build`, with each
import's name, convention and stack ceiling and the names of the module's exports, and it writes
nothing when the front refuses a module. `#mp_emit_unit p "dir"` writes the program `p` as one
module named `main` that holds every function. It
refuses a program whose `p.safe` is not proved and a program proved safe only for 32-bit sizes, and
the options `mp.opt.inline` to `mp.opt.strength` choose the Core passes. This test writes the unit
of a program over the pool allocator:

```lean
#mp_emit_unit Examples.PoolTally.prog ".lake/test-modbuild-pool"
```

`lake exe mpc --build UNIT… -o FILE` compiles the units in the order given, each against the
signatures of the units before it, and links them into the ELF file `FILE`. One argument that names
a directory stands for the units of its `modules.txt`. The ledger next to `FILE` names the
program's theorems and the entry function's stack.

## mp_entry%

`mp_entry% "name" "description" p` is a term that makes an entry of the registry from the
program `p` and its proof `p.safe`. It refuses a program whose `p.safe` is not proved, naming what is missing,. The registry
is `Examples.registry` in `Millipede/Top/Examples.lean`:

```lean
mp_entry% "exit42" "exit(42)" exit42
```

## mpc

`lake exe mpc --build UNIT… -o FILE` compiles build units in order and links them into the ELF
file `FILE`, and writes its ledger next to it. `--target T` selects the target, whose default is
the value of the environment variable `MP_TARGET`, and only `x64-linux` is accepted. Calls follow the standard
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
