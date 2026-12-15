#!/usr/bin/env bash
# Checks the roots of the library MillipedeElab in lakefile.toml, whose shared object every module of
# a program loads. Every module that a listed module imports must be listed too, or the shared
# objects of MillipedeElab and Millipede need each other and Lake reports a build cycle without
# naming the import. A program, a module of Millipede/Lib/ or Millipede/Examples/, must import from
# the compiler only listed modules, or it waits for the whole compiler and its proofs. The script
# prints each import that breaks a rule.
#
# Seeded check: `--seed` reads `Millipede.Meta.Trace` as importing `Millipede.Core.Rename`, a proof
# that is not listed, and fails unless the check is then red.
set -u
cd "$(dirname "$0")/.."
python3 -I - "${1:-}" <<'EOF'
import os, re, sys
toml = open('lakefile.toml').read()
section = re.search(r'name = "MillipedeElab"(.*?)(?=\n\[)', toml, re.S)
listed = set(re.findall(r'"([\w.]+)"', re.search(r'roots = \[(.*?)\]', section[1], re.S)[1]))
pattern = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Millipede[\w.]*)', re.M)
imports = {}
for top, _, files in os.walk('Millipede'):
    for f in files:
        if f.endswith('.lean'):
            path = os.path.join(top, f)
            imports[path[:-5].replace('/', '.')] = pattern.findall(open(path).read())
if sys.argv[1] == '--seed':
    imports['Millipede.Meta.Trace'].append('Millipede.Core.Rename')
def program(m):
    return m.startswith('Millipede.Lib.') or m.startswith('Millipede.Examples.')
def elab(m):
    return any(m == r or m.startswith(r + '.') for r in listed)
bad = []
for module, imps in sorted(imports.items()):
    for imp in imps:
        if elab(module) and not elab(imp):
            bad.append(f'{module}, in MillipedeElab, imports {imp}, which is not listed')
        if program(module) and not program(imp) and not elab(imp):
            bad.append(f'the program module {module} imports {imp}, which is not in MillipedeElab')
for line in bad:
    print('elab-lib: ' + line)
red = bool(bad)
if sys.argv[1] == '--seed':
    print('elab-lib: ' + ('ok (seeded: red)' if red else 'red (seeded: the unlisted import passed)'))
    sys.exit(0 if red else 1)
print('elab-lib: ' + ('red' if red else 'ok'))
sys.exit(1 if red else 0)
EOF
