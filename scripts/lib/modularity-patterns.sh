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
  # elaborated; outside Millipede/Meta/ only one-line tactic syntax and tactic macros are allowed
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
