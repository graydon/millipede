#!/usr/bin/env bash
# Called by Claude Code's PreToolUse hook on every Bash command, with the tool call as JSON on
# standard input. It refuses a command that would make a commit without the modularity checks:
# one that skips git's hooks, changes the hooks path, makes a commit with a command other than
# `git commit` or `git merge`, or spells a commit so that the commit auditor does not see it.
# Exit code 2 blocks the command and shows the reason.
set -u
input_json=$(cat)
command=$(jq -r '.tool_input.command' <<<"$input_json")
cwd=$(jq -r '.cwd // empty' <<<"$input_json")

refuse() {
  echo "BLOCKED: $1 Every commit must run the whole-program checks: use a plain \`git commit\` (or \`git merge\`), without skipping hooks." >&2
  exit 2
}

# skipping hooks: --no-verify and its abbreviations, and -n alone or among combined short flags
printf '%s' "$command" | grep -qiE -- '--no-v(e(r(i(fy?)?)?)?)?\b' && refuse "skipping git hooks."
printf '%s' "$command" | grep -qiE -- '\bcommit\b.* -[a-z]*n[a-z]*( |$)' && refuse "skipping git hooks."
# changing the hooks path or git config through the environment, in any letter case
printf '%s' "$command" | grep -qiE -- 'hooks *path|GIT_CONFIG_(COUNT|PARAMETERS|KEY_|GLOBAL|SYSTEM)|GIT_DIR=|GIT_WORK_TREE=' \
  && refuse "changing the git hooks or git's configuration."
# any write of git's configuration (only reads are allowed), and any command that touches the
# repository's own configuration or hooks directly
if printf '%s' "$command" | grep -qiE -- '\bgit +config\b'; then
  printf '%s' "$command" | grep -qiE -- '\bgit +config +(--get|--get-all|--get-regexp|--list|-l)\b' \
    || refuse "git's configuration may only be read."
fi
printf '%s' "$command" | grep -qiE -- '\.git/(config|hooks|info)|\.git/?$|\.git[[:space:]]' \
  && refuse "the repository's own configuration and hooks are not to be touched."
printf '%s' "$command" | grep -qiE -- '\.git/|\.git["'"'"';&|)]|packed-refs|refs/heads' \
  && refuse "the repository's own git directory, references and hooks are not to be touched."
# pushing, which can send to a remote commits that no branch update here was checked for (the
# owner pushes; agents never do)
printf '%s' "$command" | grep -qiE -- '\bgit +push\b|\bgit +send-pack\b|\bgit +bundle\b' \
  && refuse "agents do not push or bundle; the owner publishes."
# the same with options between `git` and the subcommand, such as -C <dir>, -c k=v or --no-pager
printf '%s' "$command" | grep -qiE -- '\bgit\b([[:space:]]+(-[Cc][[:space:]]+[^[:space:];&|]+|--?[a-zA-Z-]+(=[^[:space:];&|]+)?))*[[:space:]]+(push|send-pack|bundle)\b' \
  && refuse "agents do not push or bundle; the owner publishes."
# the git hooks run from the primary checkout's working tree, so moving that checkout to an old
# commit (bisect, a detached checkout) would run old, weaker hooks for every worktree; agents
# examine old commits with `git show` or in a worktree of their own instead
if [ "$cwd" = "/workspaces/millipede" ]; then
  printf '%s' "$command" | grep -qiE -- '\bgit +bisect\b|\bgit +(checkout|switch)\b[^;&|]*(--detach|[[:space:]][0-9a-f]{7,40}\b|HEAD[~^])' \
    && refuse "the primary checkout stays on a branch; examine old commits with git show or in a worktree."
fi
# the same anywhere in the primary checkout, its subdirectories included, and for every way of
# putting an older tree there: a remote's branch, an ancestor (~, ^, @{}), restoring files from
# another revision, a hard reset, or forcing a branch; agents' own worktrees are exempt
case "$cwd" in
  /workspaces/millipede/.claude/worktrees/*) ;;
  /workspaces/millipede|/workspaces/millipede/*)
    printf '%s' "$command" | grep -qiE -- '\bgit +bisect\b|\bgit +(checkout|switch|restore)\b[^;&|]*(entrepot/|origin/|[~^]|@\{|--source=|--detach)|\bgit +checkout +[^[:space:];&|]+ +-- |\bgit +(reset +--hard|checkout +-B|switch +-C|branch +-[fFM])\b' \
      && refuse "the primary checkout keeps the current tree; examine old commits with git show or in a worktree."
    ;;
esac
# commands that move into the primary checkout from elsewhere and then do the same
printf '%s' "$command" | grep -qiE -- 'cd +/workspaces/millipede([[:space:];&|]|/?$)[^|]*\bgit +(bisect|reset +--hard|checkout +-B|switch +-C|branch +-[fFM]|restore)\b' \
  && refuse "the primary checkout keeps the current tree; examine old commits with git show or in a worktree."
# commit objects made without hooks, and git run against another directory or work tree
printf '%s' "$command" | grep -qiE -- '\bgit +stash +create\b|--git-dir|--work-tree|\bGIT_(DIR|WORK_TREE|INDEX_FILE|OBJECT_DIRECTORY)\b' \
  && refuse "git must run on the repository itself, with its hooks."
# shell writes to the files that enforce modularity; edit them with the Edit or Write tool, whose
# auditor checks that an edit does not weaken them
guarded='scripts/githooks|scripts/lib/|precommit-modularity|test-modularity|test-ref-guard|test-commit-guard|test-multimodule|test-meta-audit|test-scan-seeds|\.claude/'
if printf '%s' "$command" | grep -qE -- "$guarded"; then
  printf '%s' "$command" | grep -qE -- '(^|[[:space:];&|(])(rm|mv|cp|ln|tee|truncate|chmod|install|dd|perl|python3?|ruby|awk|ed)[[:space:]]|sed +-[a-z]*i|>|\bgit +(checkout|restore|rm|mv|reset|apply|stash)\b' \
    && refuse "a guard file may be changed only with the Edit or Write tool, whose auditor checks it."
fi
# commits made by commands that skip pre-commit, or that the auditor does not match
printf '%s' "$command" | grep -qiE -- '\bgit +(cherry-pick|rebase|am|pull|revert|commit-tree|replace|filter-branch|update-ref)\b' \
  && refuse "this git command makes commits that skip the checks."
printf '%s' "$command" | grep -qiE -- 'alias\.[^ =]*=' && refuse "git aliases hide the command."
# commit spellings the auditor does not see
printf '%s' "$command" | grep -qiE -- 'git +(-[Cc]|--git-dir|--work-tree|--exec-path)[ =][^;&|]* (commit|merge)|(env|command|exec|xargs|sh -c|bash -c|eval)[^;&|]*git[^;&|]* (commit|merge)|\\git +(commit|merge)|/git +(commit|merge)' \
  && refuse "commit with a plain \`git commit\` so the commit auditor sees it."
exit 0
