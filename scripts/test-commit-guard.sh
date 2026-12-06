#!/usr/bin/env bash
# The commit guard (scripts/lib/commit-guard.sh) refuses every command that would make a commit
# without the modularity checks and lets plain commits through. Each case is a command and the
# exit code the guard must give it. The seeded check: `--seed` expects a bypass to pass, so the
# test must then fail.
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
check $blocked 'git commit --no-verif -m x'
check $blocked 'git commit --no-verify -m x'
check $blocked 'git commit -m x -n'
check $blocked 'git commit -m "fix; parser" -n'
check $blocked 'git commit -m "a & b | c" -an'
check $blocked 'GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.HooksPath GIT_CONFIG_VALUE_0=/x git commit -m x'
check $blocked 'git config core.hookspath /tmp'
check $blocked "git config core.hooksP''ath /tmp"
check $blocked "git config --unset core.hooks''path"
check $blocked 'git config include.path /tmp/x'
check $blocked 'git config alias.ci "commit -n"'
check $blocked 'echo "[core]" >> .git/config'
check $blocked 'rm .git/hooks/pre-commit'
check $blocked 'echo 0123abcd > .git/refs/heads/main'
check $blocked 'cat x >> .git/packed-refs'
check $blocked 'git -C ".git" branch -f main abc'
check $blocked 'cd .git/; git branch -f main abc'
check $blocked 'sha=$(git stash create); git branch -f main $sha'
check $blocked 'git --work-tree=/tmp/x reset --soft abc'
check $blocked 'git --git-dir=/tmp/x/.git branch -f main abc'
check $blocked 'GIT_DIR=/tmp/x git branch -f main abc'
check $blocked 'rm scripts/githooks/reference-transaction'
check $blocked 'sed -i s/x/y/ scripts/lib/modularity-patterns.sh'
check $blocked 'git checkout HEAD~3 -- scripts/lib/'
check $blocked 'echo "" > scripts/precommit-modularity.sh'
check $blocked 'echo "" > scripts/test-meta-audit.sh'
check $blocked 'rm scripts/test-scan-seeds.sh'
check $blocked 'python3 -c "open(\".claude/settings.json\",\"w\")"'
check $blocked 'git stash -q && git push origin stash@{0}:main'
check $blocked 'git push'
check $blocked 'git -C /workspaces/millipede push entrepot stash@{0}:main'
check $blocked 'git -C . push'
check $blocked 'git --no-pager push origin HEAD'
check $blocked 'git -c core.pager=cat push origin HEAD'
check $blocked 'git bundle create /tmp/x.bundle main'
check $blocked 'git bisect start'
check $blocked 'git checkout --detach 5331424'
check $blocked 'git checkout 5331424'
check $blocked 'git switch --detach HEAD~3'
check $blocked 'git checkout entrepot/main'
check $blocked 'git checkout main~30'
check $blocked 'git checkout @~30'
check $blocked 'git checkout -b feature entrepot/main'
check $blocked 'git restore --source=entrepot/main .'
check $blocked 'git checkout entrepot/main -- scripts'
check $blocked 'git reset --hard feature'
check $blocked 'git checkout -B main feature'
check $blocked 'git branch -f main feature'
check $blocked 'cd /workspaces/millipede && git reset --hard feature'
check $allowed 'git checkout main'
check $allowed 'git show 5331424:scripts/githooks/pre-commit'
check $allowed 'bash scripts/test-modularity.sh'
check $allowed 'cat scripts/lib/modularity-patterns.sh'
check $allowed 'git config --list --local'
check $allowed 'git config --get user.name'
check $blocked 'git cherry-pick abc'
check $blocked 'git rebase main'
check $blocked 'git pull'
check $blocked 'git -C /x commit -m y'
check $blocked 'env FOO=1 git commit -m y'
check $blocked 'git -c alias.ci=commit ci -m y'
check $allowed 'git add a && git commit --no-gpg-sign -m x -- a'
check $allowed 'cd /workspaces/millipede && git commit -m "fix the parser" -- a'
check $allowed 'git merge --no-ff --no-gpg-sign -m x branch'
check $allowed 'git log --oneline | head'
if [ "$failures" = 0 ]; then echo "commit-guard: ok"; else echo "commit-guard: red"; exit 1; fi
