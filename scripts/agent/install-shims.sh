#!/usr/bin/env bash
# Install transparent PATH shims in ~/.local/bin for `lake` and `lean` so even direct invocations
# that forget `scripts/agent/cg-run` run inside a bounded cgroup under /run/agent-cgroup/agents.
# Invocations already inside a bounded leaf cgroup exec the real binary directly with zero nesting.
set -euo pipefail

repo_root=$(cd "$(dirname "$0")/../.." && pwd)
shim_dir="${MILLIPEDE_SHIM_DIR:-$HOME/.local/bin}"
mkdir -p "$shim_dir"

write_shim() {
  local tool="$1" default_mem="$2" env_var="$3"
  cat >"$shim_dir/$tool" <<EOF
#!/usr/bin/env bash
set -u
self_dir="\$(cd "\$(dirname "\$0")" && pwd)"

find_real() {
  local IFS=: dir cand
  for dir in \$PATH; do
    [ -n "\$dir" ] || continue
    [ "\$dir" = "\$self_dir" ] && continue
    cand="\$dir/$tool"
    if [ -x "\$cand" ] && [ ! -d "\$cand" ]; then
      printf '%s\n' "\$cand"
      return 0
    fi
  done
  if [ -x "\$HOME/.elan/bin/$tool" ]; then
    printf '%s\n' "\$HOME/.elan/bin/$tool"
    return 0
  fi
  return 1
}

real_bin=\$(find_real) || {
  printf '%s: real binary not found in PATH or ~/.elan/bin\n' "$tool" >&2
  exit 127
}

# Already inside a bounded leaf cgroup: pass straight through.
if grep -qE '^0::/agents\.slice/([^/]+/)?agents/' /proc/self/cgroup 2>/dev/null; then
  exec "\$real_bin" "\$@"
fi

cg_run=""
if [ -x "./scripts/agent/cg-run" ]; then
  cg_run="./scripts/agent/cg-run"
elif [ -x "$repo_root/scripts/agent/cg-run" ]; then
  cg_run="$repo_root/scripts/agent/cg-run"
fi

if [ -n "\$cg_run" ] && [ -w "/run/agent-cgroup/agents" ]; then
  exec "\$cg_run" --name "$tool" --mem "\${$env_var:-$default_mem}" -- "\$real_bin" "\$@"
fi
exec "\$real_bin" "\$@"
EOF
  chmod +x "$shim_dir/$tool"
}

write_shim lake 32G MILLIPEDE_LAKE_MEM
write_shim lean 12G MILLIPEDE_LEAN_MEM

# Ensure ~/.local/bin precedes ~/.elan/bin in interactive and login shells.
ensure_path_line() {
  local rc="$1"
  local marker="# millipede-cg-shims"
  [ -f "$rc" ] || touch "$rc"
  if ! grep -q "$marker" "$rc"; then
    cat >>"$rc" <<'EOF'

# millipede-cg-shims: keep ~/.local/bin ahead of ~/.elan/bin so lake/lean stay cgroup-bounded
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
EOF
  fi
}

ensure_path_line "$HOME/.bashrc"
ensure_path_line "$HOME/.profile"
echo "installed cgroup shims in $shim_dir/lake and $shim_dir/lean"
