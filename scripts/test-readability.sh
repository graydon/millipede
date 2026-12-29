#!/usr/bin/env bash
# Seeded self-test for scripts/lib/lean-readability.py. Verifies that clean bundled Lean passes,
# every one of the 7 readability checks catches its seeded fault with exact rule name and line
# number, permitted escape hatches (`binders` and `length`) work while disallowed or empty ones are
# rejected, and `--staged`, `--diff`, and `--enforced` modes scope findings accurately.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
linter="$root/scripts/lib/lean-readability.py"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

failures=0

expect_pass() {
  local name="$1"; shift
  local out rc
  out=$("$@" 2>&1)
  rc=$?
  if [ "$rc" != 0 ]; then
    echo "test-readability: FAIL [$name]: expected exit 0, got $rc"
    printf '%s\n' "$out" | sed 's/^/  /'
    failures=$((failures + 1))
  fi
}

expect_fail_match() {
  local name="$1" pattern="$2"; shift 2
  local out rc
  out=$("$@" 2>&1)
  rc=$?
  if [ "$rc" = 0 ]; then
    echo "test-readability: FAIL [$name]: expected non-zero exit, got 0"
    failures=$((failures + 1))
    return
  fi
  if ! printf '%s\n' "$out" | grep -qE -- "$pattern"; then
    echo "test-readability: FAIL [$name]: output did not match /$pattern/"
    printf '%s\n' "$out" | sed 's/^/  /'
    failures=$((failures + 1))
  fi
}

# 1. Clean bundled Lean modeled on doc/agents/style/readable-lean-example.md plus comments, strings,
#    char literals, `<;>`, `do`-block semicolons, and `mp def` / `mp prove` forms.
cat >"$work/Clean.lean" <<'LEAN'
module

/-!
# Clean bundled example

A clean module using named data and Prop bundles, short linear proofs, `<;>`, comments, strings,
and Millipede `mp def` / `mp prove` blocks.
-/

/-- How one run of compiled code is judged. This is data. -/
public structure RunSetting where
  /-- the cost model that prices each step -/
  costModel : Nat
  /-- the memory span the code may touch -/
  span : Nat

/-- What the argument code starts from. This is data. -/
public structure ArgCall (setting : RunSetting) where
  /-- the first argument slot -/
  firstSlot : Nat
  /-- the argument count -/
  argCount : Nat
  deriving Repr

/-- The entry precondition bundle. This is proof-only evidence. -/
public structure Entry (setting : RunSetting) (call : ArgCall setting) : Prop where
  /-- the first slot lies above scratch slots -/
  afterScratch : 2 < call.firstSlot
  /-- the arguments fit below the frame -/
  fits : call.firstSlot + call.argCount ≤ 16

/-- The exit outcome bundle. This is proof-only evidence. -/
public structure Exit (setting : RunSetting) (call : ArgCall setting) (final : Nat) : Prop where
  /-- the final slot is at least the first slot -/
  advanced : call.firstSlot ≤ final
  /-- the final slot stays within the setting span -/
  bounded : final ≤ setting.span

/-- Extended structure with a default override and constructor name. This is data. -/
public structure SubSetting extends RunSetting where
  mk ::
  costModel := 1
  /-- an extra tag -/
  tag : Nat

/-- Non-proof definitions may use `do` semicolons, strings, and char literals freely. -/
def nonProofHelper (x : Nat) : String :=
  let a := x + 1;
  let b := ';';
  let c := '▸';
  s!"{a}; {b} ▸ _ _ _ _"

/-- Clean theorem with 4 explicit arguments and a single named existential outcome. -/
public theorem extArgs_runs (setting : RunSetting) (call : ArgCall setting)
    (entry : Entry setting call) (spanOk : call.firstSlot ≤ setting.span) :
    ∃ final : Nat, Exit setting call final := by
  -- stage 1: strings, char literals, comments, and <;> must not trigger lints
  let _msg := "a; b ▸ _ _ _ _ obtain ⟨a, b, c, d⟩"
  let _ch1 := ';'
  let _ch2 := '▸'
  -- semicolon; ▸ _ _ _ _ inside a comment
  /- nested /- semicolon; ▸ _ _ _ _ -/ block comment -/
  obtain ⟨_, _⟩ := entry
  refine ⟨call.firstSlot, ?_⟩
  constructor <;> first
    | exact Nat.le_refl _
    | exact spanOk

/-- Clean theorem with 2-conjunct existential and 3 wildcards (both within thresholds). -/
private theorem small_exists (a b : Nat) : ∃ c, c = a ∧ c ≤ a + b := by
  have h := Nat.le_add_right a b
  obtain ⟨x, y, z⟩ := (⟨a, rfl, h⟩ : ∃ c, c = a ∧ c ≤ a + b)
  exact ⟨x, y, z⟩

-- Clean `mp def` and `mp prove` blocks must not trip theorem or structure rules.
public mp def demoFn (x : UInt64) : UInt64 := do
  let y := x;
  return y

mp prove demoFn by
  mp_vcgen
  all_goals try exact trivial
LEAN
expect_pass "clean bundled Lean" python3 -I "$linter" --files "$work/Clean.lean"

# 2. Seeded violation: binders (> 6 total binder groups)
cat >"$work/BadBindersTotal.lean" <<'LEAN'
module

/-- Too many total binder groups (7 total, 2 explicit). -/
theorem wide_total {a : Nat} {b : Nat} {c : Nat} {d : Nat} {e : Nat} (x : Nat) (y : Nat) :
    x + y = x + y := by
  rfl
LEAN
expect_fail_match "binders (>6 total)" "BadBindersTotal\.lean:4: \[binders\]" \
  python3 -I "$linter" --files "$work/BadBindersTotal.lean"

# 3. Seeded violation: binders (> 4 explicit binder groups)
cat >"$work/BadBindersExplicit.lean" <<'LEAN'
module

/-- Too many explicit binder groups (5 explicit). -/
theorem wide_explicit (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) :
    a + b + c + d + e = a + b + c + d + e := by
  rfl
LEAN
expect_fail_match "binders (>4 explicit)" "BadBindersExplicit\.lean:4: \[binders\]" \
  python3 -I "$linter" --files "$work/BadBindersExplicit.lean"

# 4. Escape hatch for binders: accepted with reason, rejected without reason
cat >"$work/AllowBinders.lean" <<'LEAN'
module

-- readability-allow: binders (matches external ABI signature)
/-- Allowed wide binder theorem. -/
theorem wide_allowed (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) :
    a + b + c + d + e = a + b + c + d + e := by
  rfl
LEAN
expect_pass "allow binders with reason" python3 -I "$linter" --files "$work/AllowBinders.lean"

cat >"$work/AllowBindersEmpty.lean" <<'LEAN'
module

-- readability-allow: binders ()
/-- Empty reason must be rejected. -/
theorem wide_empty (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) :
    a + b + c + d + e = a + b + c + d + e := by
  rfl
LEAN
expect_fail_match "allow binders empty reason" "AllowBindersEmpty\.lean:3: \[invalid-escape\]" \
  python3 -I "$linter" --files "$work/AllowBindersEmpty.lean"

# 5. Seeded violation: proof body length (> 60 code lines), plus boundary (60 code + comments passes),
#    plus length escape hatch.
{
  echo "module"
  echo ""
  echo "/-- 61-line tactic proof must fail. -/"
  echo "theorem too_long : True := by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  exact trivial"
} >"$work/BadLength.lean"
expect_fail_match "length (>60 lines)" "BadLength\.lean:4: \[length\]" \
  python3 -I "$linter" --files "$work/BadLength.lean"

{
  echo "module"
  echo ""
  echo "/-- 60 code lines plus comments must pass. -/"
  echo "theorem ok_length : True := by"
  for i in $(seq 1 59); do
    echo "  -- comment $i"
    echo "  have h$i : True := trivial"
  done
  echo "  exact trivial"
} >"$work/OkLength.lean"
expect_pass "length (=60 code lines + comments)" python3 -I "$linter" --files "$work/OkLength.lean"

{
  echo "module"
  echo ""
  echo "-- readability-allow: length (irreducible 12-way ISA case split)"
  echo "/-- Waived long proof. -/"
  echo "theorem allowed_long : True := by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  exact trivial"
} >"$work/AllowLength.lean"
expect_pass "allow length with reason" python3 -I "$linter" --files "$work/AllowLength.lean"

# 6. Seeded violation: semicolon-packed tactic line, and rejection of escape hatch for semicolon.
cat >"$work/BadSemicolon.lean" <<'LEAN'
module

/-- Packed tactics on one line. -/
theorem packed (n : Nat) : n + 0 = n := by
  have h : n = n := rfl; simp [h]
LEAN
expect_fail_match "semicolon-packed line" "BadSemicolon\.lean:5: \[semicolon\]" \
  python3 -I "$linter" --files "$work/BadSemicolon.lean"

cat >"$work/AllowSemicolonRejected.lean" <<'LEAN'
module

-- readability-allow: semicolon (cannot waive semicolon chaining)
/-- Attempt to waive semicolon chaining must fail. -/
theorem packed_waive (n : Nat) : n + 0 = n := by
  have h : n = n := rfl; simp [h]
LEAN
expect_fail_match "semicolon escape rejected (invalid-escape)" "AllowSemicolonRejected\.lean:3: \[invalid-escape\]" \
  python3 -I "$linter" --files "$work/AllowSemicolonRejected.lean"
expect_fail_match "semicolon escape rejected (still catches semicolon)" "AllowSemicolonRejected\.lean:6: \[semicolon\]" \
  python3 -I "$linter" --files "$work/AllowSemicolonRejected.lean"

# 7. Seeded violation: anonymous multi-conjunct existential (3+ conjuncts) in theorem statement.
cat >"$work/BadExists.lean" <<'LEAN'
module

/-- Three conjuncts under an anonymous existential. -/
theorem three_conjuncts (a : Nat) :
    ∃ b, b = a ∧ b ≤ a ∧ a ≤ b := by
  exact ⟨a, rfl, Nat.le_refl a, Nat.le_refl a⟩
LEAN
expect_fail_match "multi-exists (3 conjuncts)" "BadExists\.lean:5: \[multi-exists\]" \
  python3 -I "$linter" --files "$work/BadExists.lean"

# 8. Seeded violation: positional destructuring (`obtain ⟨...⟩` with 4+ fields).
cat >"$work/BadObtain.lean" <<'LEAN'
module

/-- Destructuring four fields positionally. -/
theorem wide_obtain (h : True ∧ True ∧ True ∧ True) : True := by
  obtain ⟨a, b, c, d⟩ := h
  exact a
LEAN
expect_fail_match "destructure (4-field obtain)" "BadObtain\.lean:5: \[destructure\]" \
  python3 -I "$linter" --files "$work/BadObtain.lean"

# 9. Seeded violation: wildcard run (4+ consecutive `_` arguments).
cat >"$work/BadWildcards.lean" <<'LEAN'
module

/-- Passing four consecutive wildcards. -/
theorem four_wildcards (f : Nat → Nat → Nat → Nat → True) : True := by
  exact f _ _ _ _
LEAN
expect_fail_match "wildcards (4 consecutive _)" "BadWildcards\.lean:5: \[wildcards\]" \
  python3 -I "$linter" --files "$work/BadWildcards.lean"

# 10. Seeded violation: raw transport cast (`▸`) in proof body.
cat >"$work/BadTransport.lean" <<'LEAN'
module

/-- Raw transport cast in proof body. -/
theorem raw_cast {a b : Nat} (h : a = b) (p : a = a) : b = a := by
  exact h ▸ p
LEAN
expect_fail_match "transport cast" "BadTransport\.lean:5: \[transport\]" \
  python3 -I "$linter" --files "$work/BadTransport.lean"

# 11. Seeded violation: undocumented structure and undocumented field, plus escape hatch rejection.
cat >"$work/BadStruct.lean" <<'LEAN'
module

/-! Section header is not a declaration doc comment. -/
structure UndocRecord where
  /-- documented field -/
  good : Nat
  bad : Nat
LEAN
expect_fail_match "undoc structure" "BadStruct\.lean:4: \[undoc-structure\]" \
  python3 -I "$linter" --files "$work/BadStruct.lean"
expect_fail_match "undoc field" "BadStruct\.lean:7: \[undoc-structure\]" \
  python3 -I "$linter" --files "$work/BadStruct.lean"

cat >"$work/AllowStructRejected.lean" <<'LEAN'
module

-- readability-allow: undoc-structure (cannot waive undocumented structure)
structure WaivedRecord where
  /-- x -/
  x : Nat
LEAN
expect_fail_match "undoc-structure escape rejected (invalid-escape)" "AllowStructRejected\.lean:3: \[invalid-escape\]" \
  python3 -I "$linter" --files "$work/AllowStructRejected.lean"
expect_fail_match "undoc-structure escape rejected (still catches undoc)" "AllowStructRejected\.lean:4: \[undoc-structure\]" \
  python3 -I "$linter" --files "$work/AllowStructRejected.lean"

# 12. Git modes: `--staged` (diff-only), `--diff`, and `--enforced`.
mkdir -p "$work/repo/Millipede/Legacy"
(
  cd "$work/repo"
  git init -q
  git config user.email test@example.invalid
  git config user.name test
  git config commit.gpgsign false
  cat >Millipede/Legacy/Old.lean <<'LEAN'
module

/-- Legacy untouched theorem with multiple violations. -/
theorem old_legacy (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) : a = a := by
  have h : a = a := rfl; exact h
LEAN
  git add Millipede/Legacy/Old.lean
  git commit -q -m "initial legacy commit"
)

# Adding a clean theorem to the same file must pass `--staged` without blaming `old_legacy`.
cat >>"$work/repo/Millipede/Legacy/Old.lean" <<'LEAN'

/-- Clean new theorem added beside legacy code. -/
theorem new_clean (a : Nat) : a = a := by
  rfl
LEAN
git -C "$work/repo" add Millipede/Legacy/Old.lean
expect_pass "staged clean addition beside untouched legacy decl" \
  python3 -I "$linter" --root "$work/repo" --staged

git -C "$work/repo" commit -q -m "add clean theorem"
expect_pass "diff range with clean addition" \
  python3 -I "$linter" --root "$work/repo" --diff HEAD~1..HEAD

# Adding a violating theorem must fail `--staged` on the new theorem only.
cat >>"$work/repo/Millipede/Legacy/Old.lean" <<'LEAN'

/-- Violating new theorem. -/
theorem new_bad (a : Nat) : a = a := by
  have h : a = a := rfl; exact h
LEAN
git -C "$work/repo" add Millipede/Legacy/Old.lean
expect_fail_match "staged bad addition caught" "Millipede/Legacy/Old\.lean:13: \[semicolon\]" \
  python3 -I "$linter" --root "$work/repo" --staged

# Confirm `old_legacy` (line 4/5) was NOT blamed in diff-only `--staged` mode.
staged_out=$(python3 -I "$linter" --root "$work/repo" --staged 2>&1 || true)
if printf '%s\n' "$staged_out" | grep -q "old_legacy"; then
  echo "test-readability: FAIL [staged diff-only]: untouched legacy theorem 'old_legacy' was blamed"
  printf '%s\n' "$staged_out" | sed 's/^/  /'
  failures=$((failures + 1))
fi

# Confirm `--enforced` catches `old_legacy` across the whole directory.
expect_fail_match "enforced mode catches untouched legacy" "Millipede/Legacy/Old\.lean:4: \[binders\]" \
  python3 -I "$linter" --root "$work/repo" --enforced --enforced-dir Millipede/Legacy

# Confirm `--enforced` on the real repository passes while ENFORCED_DIRS is empty.
expect_pass "enforced mode on repo (initially empty ENFORCED_DIRS)" \
  python3 -I "$linter" --root "$root" --enforced

if [ "$failures" = 0 ]; then
  echo "test-readability: green (all 7 rules, escape hatches, clean Lean, and git modes verified)"
  exit 0
else
  echo "test-readability: red ($failures failure(s))"
  exit 1
fi
