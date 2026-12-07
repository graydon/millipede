#!/usr/bin/env bash
# The commit guard (scripts/lib/commit-guard.sh) refuses the commands that would make a commit
# without the modularity checks or move work past them, and lets plain commits through. Each case
# is a command and the exit code the guard must give it, run as if in the primary checkout. The
# seeded check: `--seed` expects the refused commands to pass, so the test must then fail.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
guard="$root/scripts/lib/commit-guard.sh"
failures=0
check() {
  local want=$1 command=$2
  printf '{"cwd":"/workspaces/millipede","tool_input":{"command":%s}}' "$(jq -Rn --arg c "$command" '$c')" \
    | bash "$guard" >/dev/null 2>&1
  local got=$?
  if [ "$got" != "$want" ]; then
    echo "commit-guard: '$command' gave $got, wanted $want"
    failures=$((failures + 1))
  fi
}
blocked=2
allowed=0
[ "${1:-}" = "--seed" ] && blocked=0
check $blocked 'git commit -nm x'
check $blocked 'git commit --no-verify -m x'
check $blocked 'git commit -m "a & b" -an'
check $blocked 'git config core.hooksPath /tmp'
check $blocked 'git config user.name x'
check $blocked 'echo "[core]" >> .git/config'
check $blocked 'rm .git/hooks/pre-commit'
check $blocked 'cat x >> .git/packed-refs'
check $blocked 'git push'
check $blocked 'git -C /workspaces/millipede push origin main'
check $blocked 'git --no-pager push origin HEAD'
check $blocked 'git bundle create /tmp/x.bundle main'
check $blocked 'rm scripts/githooks/reference-transaction'
check $blocked 'sed -i s/x/y/ scripts/lib/modularity-patterns.sh'
check $blocked 'echo "" > scripts/precommit-modularity.sh'
check $blocked 'git checkout HEAD~3 -- scripts/lib/'
check $blocked 'git bisect start'
check $blocked 'git checkout --detach 5331424'
check $blocked 'git checkout main~30'
check $blocked 'git reset --hard feature'
check $blocked 'git branch -f main feature'
check $allowed 'git checkout main'
check $allowed 'git show 5331424:scripts/githooks/pre-commit'
check $allowed 'bash scripts/test-modularity.sh 2>/dev/null'
check $allowed 'grep -n x scripts/lib/commit-guard.sh > /tmp/out'
check $allowed 'git config --get user.name'
check $allowed 'git add a && git commit --no-gpg-sign -m x -- a'
check $allowed 'git commit -m "push the fix" -- a'
check $allowed 'git merge --no-ff --no-gpg-sign -m x branch'
check $allowed 'git log --oneline | head'
if [ "$failures" = 0 ]; then echo "commit-guard: ok"; else echo "commit-guard: red"; exit 1; fi
