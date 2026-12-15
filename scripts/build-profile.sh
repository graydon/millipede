#!/usr/bin/env bash
# build-profile.sh [--clean] [--log FILE] [TARGET...] : time a build module by module.
#
# Runs `lake build` of the targets, by default the six the gate builds, with each line of Lake's
# output stamped with the time it was printed, and keeps the log in .lake/build-profile.log. Lake
# prints a line when a job ends, with the job's own time, so a job started at its end less its time.
# The script prints when each library's shared object was linked, when the first program module
# started, the slowest jobs, and the critical path: from the job that ended last, back through the
# import, object or shared library that ended last before each job started. `--clean` removes
# .lake/build first, so it is for a worktree's own build. `--log FILE` reads a stored log instead
# of building.
set -u
cd "$(dirname "$0")/.."
log=.lake/build-profile.log
clean=0
targets=()
while [ $# -gt 0 ]; do
  case "$1" in
    --clean) clean=1 ;;
    --log) log="$2"; shift ;;
    *) targets+=("$1") ;;
  esac
  shift
done
if [ ! -f "$log" ] || [ "$clean" = 1 ] || [ ${#targets[@]} -gt 0 ]; then
  [ ${#targets[@]} -gt 0 ] || targets=(Millipede Millipede.Tests MillipedeLib Millipede.Examples
    Millipede.Tests.Programs MillipedeMulti)
  [ "$clean" = 1 ] && rm -rf .lake/build
  mkdir -p .lake
  { date +%s.%N; lake build "${targets[@]}" 2>&1 | ts '%.s'; } >"$log"
fi
python3 - "$log" <<'EOF'
import os, re, sys
lines = open(sys.argv[1]).read().splitlines()
t0 = float(lines[0])
unit = {'ms': 0.001, 's': 1.0, 'min': 60.0}
jobs = {}
for line in lines[1:]:
    m = re.match(r'(\d+\.\d+) . \[\d+/\d+\] Built (\S+)(?: \(([\d.]+)(ms|s|min)\))?', line)
    if m:
        dur = float(m[3]) * unit[m[4]] if m[3] else 0.0
        end = float(m[1]) - t0
        jobs[m[2]] = (end - dur, end, dur)
if not jobs:
    sys.exit('build-profile: no jobs in the log')
imports = {}
pattern = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Millipede[\w.]*)', re.M)
for name in jobs:
    path = name.split(':')[0].replace('.', '/') + '.lean'
    if ':' not in name and os.path.exists(path):
        imports[name] = pattern.findall(open(path).read())
def deps(job):
    module, _, facet = job.partition(':')
    if facet == 'shared':
        return [j for j in jobs if j.endswith(':c.o') or j.endswith(':shared')]
    if facet:
        return [module, module + ':c.o'] + [i + ':dynlib' for i in imports.get(module, [])]
    return ([i for i in imports.get(module, [])] + [i + ':dynlib' for i in imports.get(module, [])]
            + [j for j in jobs if j.endswith(':shared')])
print(f'wall time {max(e for _, e, _ in jobs.values()):.0f} s, {len(jobs)} jobs')
for job, (s, e, d) in sorted(jobs.items(), key=lambda kv: kv[1][1]):
    if job.endswith(':shared'):
        waiting = [j for j, (s2, _, _) in jobs.items() if ':' not in j and e <= s2 <= e + 2]
        print(f'{job} linked at {e:.0f} s, and {len(waiting)} modules started within 2 s of it')
print('\nslowest jobs:')
for job, (s, e, d) in sorted(jobs.items(), key=lambda kv: -kv[1][2])[:15]:
    print(f'  {d:6.1f} s  {job}  ({s:.0f} to {e:.0f})')
print('\ncritical path, last job first:')
job = max(jobs, key=lambda j: jobs[j][1])
while job:
    s, e, d = jobs[job]
    print(f'  {s:6.0f} {e:6.0f} {d:6.1f}  {job}')
    before = [j for j in deps(job) if j in jobs and j != job and jobs[j][1] <= s + 0.5]
    job = max(before, key=lambda j: jobs[j][1]) if before else None
EOF
