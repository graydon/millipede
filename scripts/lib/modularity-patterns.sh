# The whole-program patterns that scripts/test-modularity.sh and the pre-commit check refuse, in
# every line of the library, the scripts and the documents outside doc/agents/. Shared so that the
# two can never disagree. The refusals of meta code, macros and syntax are in scripts/lib/lean-code.pl.
patterns=(
  # several modules' functions or bodies joined together
  'flatMap Core\.Module\.fns'
  'flatMap \(·\.fns\)'
  '\(·\.fns\)'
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
  '∀[[:space:]]*\(?[[:alnum:]_]+([[:space:]]*:[[:space:]]*String)?\)?[[:space:]]*,[[:space:]]*[[:alnum:]_.]*Realises\b'
  # the inliner's premises about the meanings of every callee, imports included, given as build
  # data rather than taken from the callees' own conclusions
  'Premises program\.coreCtx'
)

# A lakefile that builds or loads code from outside Millipede/: a dependency, another source
# directory, more modules by glob, extra arguments to `lean`, a plugin or a shared library.
lakefile_patterns=(
  '\brequire\b|\bsrcDir\b|\bglobs\b|[Aa]rgs\b|load-dynlib|plugin|dynlib|extern_lib'
)
