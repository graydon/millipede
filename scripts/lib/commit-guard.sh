#!/usr/bin/env bash
# Called by Claude Code's PreToolUse hook on every Bash command, with the tool call as JSON on
# standard input. It refuses the commands an agent could run by habit that would make a commit
# without the modularity checks or move work past them: skipping git's hooks, changing the hooks
# path or git's configuration, writing into the git directory, pushing, writing a guard file from
# the shell, and putting an older tree into the primary checkout, whose hooks every worktree runs.
# The reference-transaction hook checks every branch update whatever command makes it. Exit code 2
# blocks the command and shows the reason.
set -u
input_json=$(cat)
command=$(jq -r '.tool_input.command' <<<"$input_json")
cwd=$(jq -r '.cwd // empty' <<<"$input_json")

refuse() {
  echo "BLOCKED: $1 Every commit must run the whole-program checks: use a plain \`git commit\` (or \`git merge\`), without skipping hooks." >&2
  exit 2
}
has() { printf '%s' "$command" | grep -qiE -- "$1"; }

# skipping hooks: --no-verify and its abbreviations, and -n alone or among combined short flags
has '--no-v(e(r(i(fy?)?)?)?)?\b' && refuse "skipping git hooks."
has '\bcommit\b.* -[a-z]*n[a-z]*( |$)' && refuse "skipping git hooks."
# changing the hooks path, or writing git's configuration (only reads are allowed)
has 'hooks *path' && refuse "changing the git hooks."
if has '\bgit +config\b'; then
  has '\bgit +config +(--get|--get-all|--get-regexp|--list|-l)\b' || refuse "git's configuration may only be read."
fi
# the repository's own git directory: its configuration, hooks and references
has '\.git/|\.git$|\.git[[:space:];&|)"'"'"']|packed-refs' \
  && refuse "the repository's own git directory, references and hooks are not to be touched."
# pushing (the owner publishes; agents never do), with or without options before the subcommand
has '\bgit\b([[:space:]]+-[^[:space:]]+([[:space:]]+[^-[:space:];&|][^[:space:];&|]*)?)*[[:space:]]+(push|send-pack|bundle)\b' \
  && refuse "agents do not push or bundle; the owner publishes."
# shell writes to the files that enforce modularity; they are edited with the Edit or Write tool,
# whose auditor checks that an edit does not weaken them
guarded='scripts/githooks|scripts/lib/|precommit-modularity|test-modularity|test-ref-guard|test-commit-guard|test-multimodule|test-meta-audit|test-scan-seeds|\.claude/settings'
if has "$guarded"; then
  has "(^|[[:space:];&|(])(rm|mv|cp|ln|tee|truncate|chmod|install|dd)[[:space:]]|sed +-[a-z]*i|>>? *[^[:space:]&]*($guarded)|\bgit +(checkout|restore|rm|mv|reset|apply|stash)\b" \
    && refuse "a guard file may be changed only with the Edit or Write tool, whose auditor checks it."
fi
# the primary checkout keeps the current tree, because every worktree runs the hooks in it
case "$cwd" in
  /workspaces/millipede/.claude/worktrees/*) ;;
  /workspaces/millipede|/workspaces/millipede/*)
    has '\bgit +bisect\b|\bgit +(checkout|switch|restore)\b[^;&|]*([~^]|@\{|--source=|--detach|[[:space:]][0-9a-f]{7,40}\b)|\bgit +reset +--hard\b|\bgit +(checkout +-B|switch +-C|branch +-[fFM])\b' \
      && refuse "the primary checkout keeps the current tree; examine old commits with git show or in a worktree."
    ;;
esac
exit 0
