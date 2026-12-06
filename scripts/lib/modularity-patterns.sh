# The whole-program patterns that scripts/test-modularity.sh and the pre-commit check refuse.
# Shared so that the two can never disagree.
patterns=(
  # several modules' functions or bodies joined together
  'flatMap Core\.Module\.fns'
  'flatMap \(·\.fns\)'
  'flatMap \(·\.core\)'
  'flatMap \(·\.allocated\.fns\)'
  # a program as a list of Core modules
  'List \(?(Core\.)?Module\b'
  'modules : List Core'
  '\.modules\.'
  # a module exporting its Core terms for other modules to compile, splice or run
  '^mp module '
  '\.core with name'
  # a pass handed the bodies of imported functions instead of their declarations
  'imported : List (Core\.)?Fn\b'
  # the removed whole-program driver and build entry points
  'compileModuleParts'
  'Driver\.compileModule\b'
  'Link\.build\b'
  # a registry record that carries a Core body into importers
  'core : Fn[[:space:]]*$'
)
