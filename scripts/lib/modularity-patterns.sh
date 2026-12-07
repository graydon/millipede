# The whole-program patterns that scripts/test-modularity.sh and the pre-commit check refuse.
# Shared so that the two can never disagree.
patterns=(
  # several modules' functions or bodies joined together
  'flatMap Core\.Module\.fns'
  'flatMap \(·\.fns\)'
  '\(·\.fns\)'
  '\.fns \+\+ [A-Za-z_0-9]+\.fns'
  '\.fns \+\+ [A-Za-z_0-9.]+\.fns'
  'flatMap \(·\.core\)'
  'flatMap \(·\.allocated\.fns\)'
  # a program as a list of Core modules
  '(Array|List) \(?(Millipede\.)?(Core\.)?Module\b'
  'List \(List (Millipede\.)?(Core\.)?Fn\)'
  'modules : List Core'
  '\.modules\.'
  # a module exporting its Core terms for other modules to compile, splice or run
  '^mp module '
  '\.core with name'
  # a pass handed the bodies of imported functions instead of their declarations
  'imported : List (Core\.)?Fn\b'
  # an import that exposes another module's private bodies
  '^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+all\b'
  # the removed whole-program driver and build entry points
  'compileModuleParts'
  'Driver\.compileModule\b'
  'Link\.build\b'
  # a registry record that carries a Core body into importers
  'core : Fn[[:space:]]*$'
  # a premise of a module's theorem about every symbol of the program or every unit of a run
  'ProgramCode\.Ok\b|program\.Ok\b'
  '∀ decl ∈ CompiledUnit\.exports run\.units'
  '∀ \(?sym( : String\)?)?,[[:space:]]*[[:alnum:]_.]*Realises\b'
  # the same with any name for the bound symbol, which the pattern above, kept as it was, matches
  # only for `sym`
  '∀[[:space:]]*\(?[[:alnum:]_]+([[:space:]]*:[[:space:]]*String)?\)?[[:space:]]*,[[:space:]]*[[:alnum:]_.]*Realises\b'
  # the inliner's premises about the meanings of every callee, imports included, given as build
  # data rather than taken from the callees' own conclusions
  'Premises program\.coreCtx'
)

# Meta code, which can write the elaborator's registries or build terms the proof checks do not
# see, is refused in every Lean file outside Millipede/Meta/, the elaborator itself. The scanners
# apply these patterns only to Lean files whose path does not match `meta_exempt`.
meta_exempt='^Millipede/Meta/'
meta_patterns=(
  '\bmeta[[:space:]]+(def|partial|unsafe|instance|abbrev|structure|section|opaque)\b'
  '\bsetEnv\b|\baddDecl\b|addDeclWithoutChecking|ofKernelEnv|evalExpr|readModuleData'
  'command_elab|@\[tactic\b|\brun_tac\b'
  '\b(addLocalFn|recordContract)\b'
  'CommandElabM|TermElabM|TacticM|\bMetaM\b|\bCoreM\b'
  'Expr\.proj|mkProj'
  'term_elab|elab_rules|^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?elab\b'
  'run_cmd|run_elab|run_meta'
  '^[[:space:]]*(builtin_)?initialize\b'
  'modifyEnv|addEntry|PersistentEnvExtension'
  'unitExt|contractExt|declExt|localExt'
  'implemented_by|@\[extern'
  # syntax extensions, which can rewrite the declarations `mp` generates before they are
  # elaborated, read in raw lines, comments included, at the start of a line; `syntax_pcre` below
  # refuses every syntax extension anywhere in the code, tactic macros included, and these stay as
  # a second reading that does not depend on how comments are removed
  '^[[:space:]]*((@\[[^]]*\]|local|scoped|public|private|meta)[[:space:]]+)*(notation[0-9]*|infixl|infixr|infix|prefix|postfix)[[:space:]]*(:|"|\(|$)'
  '^[[:space:]]*((@\[[^]]*\]|local|scoped|public|private|meta)[[:space:]]+)*(declare_syntax_cat|syntax_abbrev|binder_predicate|syntax[[:space:]]+[a-zA-Z_]+[[:space:]]*:=)\b'
  '^[[:space:]]*((@\[[^]]*\]|local|scoped|public|private|meta)[[:space:]]+)*syntax\b(.*[^c[:space:]]|.*[^i]c|.*[^t]ic|.*[^c]tic|.*[^a]ctic|.*[^t]actic|.*[^:[:space:]][[:space:]]*tactic)?[[:space:]]*$'
  '^[[:space:]]*((@\[[^]]*\]|local|scoped|public|private|meta)[[:space:]]+)*macro_rules[[:space:]]*($|\(|\|[[:space:]]*($|[^[:space:]`]|`[^(]|`\(($|[^t]|t[^a]|ta[^c]|tac[^t]|tact[^i]|tacti[^c]|tactic[^|])))'
  '^[[:space:]]*\|[[:space:]]*`\(($|[^t]|t[^a]|ta[^c]|tac[^t]|tact[^i]|tacti[^c]|tactic[^|])'
  '^[[:space:]]*((@\[[^]]*\]|local|scoped|public|private|meta)[[:space:]]+)*macro[[:space:]]+($|[^"[:space:]]|"[^"]*"[[:space:]]*($|[^:[:space:]]|:[[:space:]]*($|[^t[:space:]]|t[^a]|ta[^c]|tac[^t]|tact[^i]|tacti[^c]|tactic[^[:space:]=])))'
  '`\((command|term|doElem|attr|attrKind|ident|num|str|stx|prec|prio|declId|declModifiers|Lean\.[A-Za-z.]+)\|'
  '`\([[:space:]]*(@\[|public|private|def|theorem|abbrev|instance|noncomputable|protected|structure|inductive|namespace|section|attribute|set_option|#|mp[[:space:]])'
  '@\[[^]]*\b(macro|term_parser|command_parser|builtin_[a-z_]+|delab|app_unexpander|command_elab|term_elab)\b'
  # elaborator code run in place, through `#eval` or a `by_elab` term, which can elaborate commands
  # from strings or load another module's private part (`importModules` is refused by
  # `import_patterns` below, in every Lean file but the elaborator and the audit's own reader)
  '#eval|\bby_elab\b'
  '\belabCommand\b|\brunParserCategory\b|enableInitializersExecution|\bimportAll\b'
  '\bLean\.Elab\b|^[[:space:]]*open\b.*\bElab\b'
  '\bunsafe(Base|E)?IO\b|\bunsafeCast\b'
  # code run when a program starts or a module is loaded
  '@\[[^]]*\b(init|builtin_init)\b'
  # the same and code implemented elsewhere, however the attribute is spaced or given: `@[ extern`,
  # `attribute [init f] x`, `public initialize`, `private initialize`, and an attribute whose
  # name starts a line of its own, as in `@[` followed by `init f]` on the next line
  '@\[[^]]*\b(extern|export|implemented_by)\b'
  '\battribute[[:space:]]*\[[^]]*\b(init|builtin_init|extern|export|implemented_by)\b'
  '\b(builtin_)?initialize\b'
  '^[[:space:]]*(init|builtin_init|implemented_by)[[:space:]]+[A-Za-z_]'
  '^[[:space:]]*(extern|export)[[:space:]]*("|[0-9]|$)'
  # simplification procedures, which run elaborator code inside `simp` and can replace the
  # environment, and the elaborator's state they would reach. `Core.State` is refused by
  # `core_state_pcre` below, which both scanners apply to every Lean file outside Millipede/Meta/
  # but the five files of `core_state_exempt` that use Millipede's own `Core.State`; in those,
  # `lean_open_patterns`, also applied by both, refuses it as soon as the file mentions the word
  # `Lean` anywhere or imports the elaborator.
  'simproc|Simproc|sevalproc|modifyThe|StateRefT'
  # the same, spelled by the elaborator's full name; `getThe` is refused in every form through
  # `getthe_pattern` below, which both scanners apply to every Lean file outside Millipede/Meta/,
  # with the one exception of a simp lemma list in the file of `getthe_exempt`
  '\bLean\.Core\b'
  # `getThe` applied to anything, its argument on the same line or the next (only the bare name in
  # a list of simp lemmas, followed by `,` or `]`, as the proofs use it to unfold `StateT`, is not)
  '\bgetThe\b[[:space:]]*([^],[:space:]]|$)'
  # escaped names, such as `«Lean».Core.State`, which can spell any name past the patterns
  '«|»'
  # `meta` at the end of a line, with the declaration it marks on the next
  '\bmeta[[:space:]]*($|--|/-)'
  # the erasure of an instance, as in `attribute [-instance] T.instLinear`, by which a module could
  # change how it sees a type another module defines (the elaborator reads a type's linearity and
  # layout from the type's own module whatever is erased, and this refuses the attempt)
  '\[[^]]*-[[:space:]]*instance\b'
)

# The elaborator's state and context by their short names, which Millipede's own `Core.State`
# shares: the scanners apply these patterns to each Lean file outside Millipede/Meta/ that opens,
# enters or imports Lean, where a short name can name the elaborator's (`core_state_pcre` below
# refuses `Core.State` in every such file as well, except in the files it exempts, where this one
# still applies).
# The marker is any mention of the word `Lean` anywhere in the file (an `open Lean in` inside a
# term, or `open` and `Lean` on two lines, included) or an import of the elaborator, which brings
# Lean with it.
lean_open_marker='\bLean\b|^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(Lean|Millipede\.Meta)\b|^[[:space:]]*(open|namespace|export|section)\b.*\bLean\b'
lean_open_patterns=(
  '\bCore\.(State|Context|Cache|CoreM|Exception)\b|\b(Meta|Elab|Term|Command|Tactic)\.(State|Context|SavedState)\b'
)

# `Core.State` in every spelling, refused (a perl pattern) in each Lean file outside
# Millipede/Meta/ except the files of `core_state_exempt`, which use Millipede's own `Core.State`
# and neither mention Lean nor import the elaborator; `lean_open_patterns` still applies to them,
# and refuses it there as soon as the file mentions Lean or imports the elaborator.
core_state_pcre='Core\.State'

# `getThe` in any form, refused in each Lean file outside Millipede/Meta/ except the one file of
# `getthe_exempt`, whose proofs name it in a list of simp lemmas to unfold Lean's `StateT`; there
# every line that holds `getThe` must start a list of lemmas of `simp` (`getthe_simp_line`), and
# the pattern of `meta_patterns` for `getThe` applied to anything still refuses every other use.
getthe_pattern='getThe'
getthe_exempt='^Millipede/Compile/LowerSimAlloc\.lean$'
getthe_simp_line='^[[:space:]]*(simp|simp only|simp_all|dsimp|dsimp only)[[:space:]]*\['
core_state_exempt='^Millipede/(Compile/LowerSimFresh|Compile/LowerSimInv|Compile/LowerSimReturn|Compile/LowerSimScope|Tests/LowerSimCheck)\.lean$'

# The same refusals read across lines, for a declaration or an attribute split over several lines
# such as `@[` and `init f]`, or `meta` and `def`. The scanners apply these perl patterns to the
# whole of each Lean file whose path does not match `meta_exempt`, with comments removed for the
# second (the first also finds an attribute behind a comment).
meta_multiline=(
  '@\[[^\]]*\b(init|builtin_init|extern|export|implemented_by)\b'
  '\bmeta\b(?!\s+import\b)'
)

# Input and output on files and processes, which a module could use at elaboration or load time to
# read another module's private part or to run a child `lean`, is refused in every Lean file except
# these: the writing and reading of objects, the two executables' mains and the scripts' mains.
io_exempt='^(Millipede/Object/Emit\.lean|Millipede/Object/Main\.lean|Millipede/Tests/E2EMain\.lean|scripts/elf/WriteObjects\.lean|scripts/select/WriteObject\.lean|scripts/abi/Gen\.lean)$'
io_patterns=(
  '\bIO\.(Process|FS|Prim)\b|\b(FS|Process)\.[A-Za-z]|^[[:space:]]*open\b.*\b(IO|FS|Process)\b'
)
# In the library, Millipede/ and Millipede.lean, any mention of input and output at all (`IO.println`,
# `IO.mkRef`, `EIO`, `BaseIO`, …) is refused outside the files of `io_exempt` and the two files of
# the elaborator in `io_library_exempt`, whose tactic prints a trace and whose registry creates its
# environment extensions in `IO`; the scripts' Lean files, which print what they read, are held
# only to `io_patterns`.
io_library='^Millipede(/.*)?\.lean$'
io_library_exempt='^Millipede/Meta/(Denote|Registry)\.lean$'
io_library_patterns=(
  '\b(IO|EIO|BaseIO)\b'
)

# Syntax extensions, which can run elaborator code when they are expanded or rewrite the
# declarations `mp` generates before they are elaborated, are refused in every Lean file outside
# Millipede/Meta/, whatever they extend and wherever they stand on their line (after `open X in`,
# after a doc comment, in a later alternative of a `macro_rules`): every command that declares
# syntax, a macro, notation, an elaborator or a parser, every syntax quotation, and the names that
# build syntax by hand. The tactics the proofs share are macros of Millipede/Meta/ProofTactics.lean.
# These are perl patterns, which scripts/lib/lean-code.pl applies to each line of the file's code
# with its comments removed (a keyword that ends an identifier's dotted name, as in
# `Stored.prefix`, is a name and not a command); it also refuses a string it cannot read, and, with
# `--header`, a file of `module_header` whose first line of code is not `module`.
syntax_pcre=(
  '(?:(?<![\p{L}\p{N}_'"'"'!?.])|(?<=\.\.))(?:syntax|macro|macro_rules|notation\d*|infixl|infixr|infix|prefix|postfix|declare_syntax_cat|syntax_abbrev|binder_predicate|elab|elab_rules|declare_simp_like_tactic|declare_config_elab|register_simp_attr|register_label_attr|register_option|register_builtin_option|register_tactic_tag|register_parser_alias|unif_hint|tactic_extension|dsimproc|simproc|cbv_simproc|grind_propagator|initialize|builtin_initialize)(?![\p{L}\p{N}_'"'"'!?])'
  '`\('
  '(?<![\p{L}\p{N}_'"'"'!?])(?:mkAtom|mkIdent|mkCIdent|mkNode|byElab|ParserDescr|TrailingParserDescr|MacroM|TSyntax|SourceInfo|Macro\.[\p{L}_]+|Syntax\.(?:node|atom|ident|missing|mkApp))(?![\p{L}\p{N}_'"'"'!?])'
  # a binder whose default is a tactic given as syntax, which the elaborator runs wherever the
  # binder is filled in, as a `by_elab` term built by hand would be
  '(?<![\p{L}\p{N}_'"'"'!?])autoParam(?![\p{L}\p{N}_'"'"'!?])'
)
# Every Lean file of the library starts with the `module` header (its first line of code), so that
# it is a module of the module system, which sees no other module's private part.
module_header='^Millipede(/.*)?\.lean$'

# A lakefile that builds or loads code from outside Millipede/: a dependency, another source
# directory, more modules by glob, extra arguments to `lean`, a plugin or a shared library to load.
# The scanners refuse each line of lakefile.toml that matches; the roots and names of its libraries
# and executables are checked separately.
lakefile_patterns=(
  '\brequire\b|\bsrcDir\b|\bglobs\b|[Aa]rgs\b|load-dynlib|plugin|dynlib|extern_lib|input_file|input_dir|extraDepTargets|\bneeds\b|buildDir|packagesDir'
  # a library or an executable given as an inline table or a dotted key, which the check of roots,
  # reading only `[[lean_lib]]` and `[[lean_exe]]` tables, would not read (the pre-commit check
  # reads the lines a change adds as git prints them, after a `+`)
  '^\+?[[:space:]]*["'"'"']?lean_(lib|exe)["'"'"']?[[:space:]]*[=.]'
)

# Loading modules at run time, which reads what an `import` would not show when combined with the
# patterns above, is refused in every Lean file except the elaborator and the audit's own reader
# of claims, scripts/lib/Statements.lean, a script outside the build that loads the public part of
# the library to list its `…Statement` definitions. The scanners apply these patterns to Lean
# files whose path does not match `import_exempt`.
import_exempt='^(Millipede/Meta/|scripts/lib/Statements\.lean$)'
import_patterns=(
  '\b(with)?[Ii]mportModules\b|\breadModuleData\b'
  # every spelling of loading modules or elaborating source at run time, prefixes included
  '\bElab\b|\brunFrontend\b|\bprocessHeader\b|\bimportModulesCore\b|\bfinalizeImport\b|\b(with)?[Ii]mportModules|\breadModuleData'
)

# The files of the elaborator, which `meta_exempt` exempts, are the ones listed in this file: both
# scanners refuse any other file under Millipede/Meta/, so that a new or renamed file there, which
# would be exempt from every refusal of meta code and syntax, needs an audited edit of the list (a
# guard file) by the lead. The pre-commit scan reads the list as the change records it.
meta_files_list='scripts/lib/meta-files.txt'
meta_files_dir='^Millipede/Meta/'

# The tactic macros that the proofs outside the elaborator share live in this one file of
# Millipede/Meta/, an ordinary edit path, so both scanners hold it to what it is for: it imports
# nothing and holds only its header, its section and namespace, `set_option hygiene false in`,
# `syntax … : tactic` and `macro`/`macro_rules` whose right-hand sides are tactic quotations, with no
# `do`, no `$(…)` antiquotation, no quotation of another category, no name under `Lean` (but the
# parser of simp lemmas its `syntax` names), no declaration, and none of the names through which a
# tactic runs elaborator code. These are perl patterns, which scripts/lib/lean-code.pl applies to
# each line of the file's code with its comments removed.
proof_tactics_file='^Millipede/Meta/ProofTactics\.lean$'
proof_tactics_pcre=(
  # a command at the start of a line that is not one of the forms above
  '^(?!module\s*$|public section\s*$|namespace Millipede\.Meta\.ProofTactics\s*$|end Millipede\.Meta\.ProofTactics\s*$|set_option hygiene false in\s*$|macro_rules(?:\s|$)|syntax\s.*:\s*tactic\s*$|macro\s+"[^"]*"\s*:\s*tactic\s*=>\s*`\(tactic\|)\S'
  # a quotation of any category but tactics, and an antiquotation of a term
  '`\((?!tactic\|)'
  '\$\('
  # names that import, declare, or run or build elaborator code
  '(?<![\p{L}\p{N}_'"'"'!?.])(?:import|do|open|export|elab|elab_rules|by_elab|run_tac|term_elab|command_elab|initialize|builtin_initialize|run_cmd|run_elab|run_meta|meta|unsafe|partial|def|theorem|lemma|abbrev|instance|structure|inductive|class|opaque|axiom|example|attribute|notation|infix|infixl|infixr|prefix|postfix|declare_syntax_cat|syntax_abbrev|native_decide|implemented_by|extern|pure|return|bind|Macro|MacroM|Syntax|TSyntax|mkIdent|mkCIdent|mkAtom|mkNode|evalExpr|ofReduceBool|IO|Elab|Meta|Environment)(?![\p{L}\p{N}_'"'"'!?])'
  'Lean\.(?!Parser\.Tactic\.simpLemma\b)'
  '«|»|@\[|#|%'
  'set_option(?!\s+hygiene\s+false\s+in\s*$)'
)

# Options under `debug`, such as `debug.skipKernelTC`, which lets a declaration skip the kernel's
# check, refused in every Lean file, Millipede/Meta/ included, read in raw lines. The one exception
# is the line of the file of `debug_exempt` that reads the options in force to refuse an `mp`
# command while one under `debug` is set: there a line that is exactly `debug_exempt_line` is not
# refused, and every other line holding the word still is.
debug_patterns=(
  '\bdebug\b|skipKernel'
)
debug_exempt='^Millipede/Meta/Foreign\.lean$'
debug_exempt_line='^    if \(`debug : Name\)\.isPrefixOf n then$'
