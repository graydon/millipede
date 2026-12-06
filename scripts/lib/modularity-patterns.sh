# The whole-program patterns that scripts/test-modularity.sh and the pre-commit check refuse.
# Shared so that the two can never disagree.
patterns=(
  # several modules' functions or bodies joined together
  'flatMap Core\.Module\.fns'
  'flatMap \(·\.fns\)'
  '\(·\.fns\)'
  '\.fns \+\+ [A-Za-z_0-9]+\.fns'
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
)

# Meta code, which can write the elaborator's registries or build terms the proof checks do not
# see, is refused in every Lean file outside Millipede/Meta/, the elaborator itself. The scanners
# apply these patterns only to Lean files whose path does not match `meta_exempt`.
meta_exempt='^Millipede/Meta/'
meta_patterns=(
  'Expr\.proj|mkProj'
  'term_elab|elab_rules|^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?elab\b'
  'run_cmd|run_elab|run_meta'
  '^[[:space:]]*(builtin_)?initialize\b'
  'modifyEnv|addEntry|PersistentEnvExtension'
  'unitExt|contractExt|declExt|localExt'
  'implemented_by|@\[extern'
)
