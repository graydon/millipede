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

# 13. Seeded tests: stale-escape and orphan-escape (always-on).
cat >"$work/StaleBinders.lean" <<'LEAN'
module

-- readability-allow: binders (no longer wide after bundling)
/-- Clean 2-binder theorem with stale binders escape. -/
theorem clean_with_stale_binders (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b
LEAN
expect_fail_match "stale-escape (binders)" "StaleBinders\.lean:3: \[stale-escape\]" \
  python3 -I "$linter" --files "$work/StaleBinders.lean"

cat >"$work/StaleLength.lean" <<'LEAN'
module

-- readability-allow: length (short proof does not need length waiver)
/-- Clean short theorem with stale length escape. -/
theorem clean_with_stale_length : True := by
  trivial
LEAN
expect_fail_match "stale-escape (length)" "StaleLength\.lean:3: \[stale-escape\]" \
  python3 -I "$linter" --files "$work/StaleLength.lean"

cat >"$work/StaleMultiEscape.lean" <<'LEAN'
module

-- readability-allow: binders, length (only binders actually fires here)
/-- Wide but short theorem: length part of multi-rule escape is stale. -/
theorem wide_but_short (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) :
    a + b + c + d + e = a + b + c + d + e := by
  rfl
LEAN
expect_fail_match "stale-escape (partial multi-rule)" "StaleMultiEscape\.lean:3: \[stale-escape\]" \
  python3 -I "$linter" --files "$work/StaleMultiEscape.lean"

{
  echo "module"
  echo ""
  echo "-- readability-allow: binders, length (both wide and long)"
  echo "/-- Wide and long theorem: both rules in multi-rule escape are needed. -/"
  echo "theorem wide_and_long (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) : True := by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  exact trivial"
} >"$work/ValidMultiEscape.lean"
expect_pass "valid multi-rule escape (binders + length both fire)" \
  python3 -I "$linter" --files "$work/ValidMultiEscape.lean"

cat >"$work/DuplicateEscape.lean" <<'LEAN'
module

-- readability-allow: binders (first)
-- readability-allow: binders (duplicate)
/-- Duplicate escape for the same rule must fail. -/
theorem dup_escape (a : Nat) (b : Nat) (c : Nat) (d : Nat) (e : Nat) : True := by
  trivial
LEAN
expect_fail_match "stale-escape (duplicate)" "DuplicateEscape\.lean:4: \[stale-escape\]" \
  python3 -I "$linter" --files "$work/DuplicateEscape.lean"

cat >"$work/OrphanEscape.lean" <<'LEAN'
module

-- readability-allow: binders (separated by blank line)

/-- Clean theorem after blank line. -/
theorem clean_after_blank : True := by
  trivial

-- readability-allow: length (attached to non-proof def)
def plainNonProof (x : Nat) : Nat := x + 1

-- readability-allow: binders (dangling at EOF)
LEAN
expect_fail_match "orphan-escape (blank line)" "OrphanEscape\.lean:3: \[orphan-escape\]" \
  python3 -I "$linter" --files "$work/OrphanEscape.lean"
expect_fail_match "orphan-escape (non-proof def)" "OrphanEscape\.lean:9: \[orphan-escape\]" \
  python3 -I "$linter" --files "$work/OrphanEscape.lean"
expect_fail_match "orphan-escape (EOF)" "OrphanEscape\.lean:12: \[orphan-escape\]" \
  python3 -I "$linter" --files "$work/OrphanEscape.lean"

# 14. Seeded tests: `:= fun ... => by` and `:= λ ... => by` (length + semicolon).
{
  echo "module"
  echo ""
  echo "/-- Long fun => by proof must fail length. -/"
  echo "theorem long_fun_by : ∀ n : Nat, n = n := fun n => by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  rfl"
} >"$work/BadFunByLength.lean"
expect_fail_match "fun => by length (>60 lines)" "BadFunByLength\.lean:4: \[length\]" \
  python3 -I "$linter" --files "$work/BadFunByLength.lean"

{
  echo "module"
  echo ""
  echo "/-- 60-line fun => by proof must pass. -/"
  echo "theorem ok_fun_by : ∀ n : Nat, n = n := fun n => by"
  for i in $(seq 1 59); do
    echo "  have h$i : True := trivial"
  done
  echo "  rfl"
} >"$work/OkFunByLength.lean"
expect_pass "fun => by length (=60 lines)" python3 -I "$linter" --files "$work/OkFunByLength.lean"

cat >"$work/BadFunBySemi.lean" <<'LEAN'
module

/-- Semicolon-packed fun => by proof must fail. -/
theorem semi_fun_by : ∀ n : Nat, n = n := λ n => by
  have h : n = n := rfl; exact h
LEAN
expect_fail_match "fun => by semicolon" "BadFunBySemi\.lean:5: \[semicolon\]" \
  python3 -I "$linter" --files "$work/BadFunBySemi.lean"

# 15. Seeded tests: `theorem ... where`, `def ... where`, and `def ... := by`.
{
  echo "module"
  echo ""
  echo "/-- Structure-where theorem with a 61-line tactic field must fail length. -/"
  echo "theorem bad_thm_where : And True True where"
  echo "  left := trivial"
  echo "  right := by"
  for i in $(seq 1 60); do
    echo "    have h$i : True := trivial"
  done
  echo "    exact trivial"
} >"$work/BadThmWhereLen.lean"
expect_fail_match "theorem where single field length (>60 lines)" "BadThmWhereLen\.lean:6: \[length\]" \
  python3 -I "$linter" --files "$work/BadThmWhereLen.lean"

cat >"$work/BadThmWhereSemi.lean" <<'LEAN'
module

/-- Structure-where theorem with semicolon-packed field must fail. -/
theorem bad_thm_where_semi : And True True where
  left := trivial
  right := by
    have h : True := trivial; exact h
LEAN
expect_fail_match "theorem where semicolon" "BadThmWhereSemi\.lean:7: \[semicolon\]" \
  python3 -I "$linter" --files "$work/BadThmWhereSemi.lean"

{
  echo "module"
  echo ""
  echo "/-- Local-helper where theorem with 61-line tactic helper must fail length. -/"
  echo "theorem bad_helper_where : True := helper"
  echo "where"
  echo "  helper : True := by"
  for i in $(seq 1 60); do
    echo "    have h$i : True := trivial"
  done
  echo "    exact trivial"
} >"$work/BadHelperWhere.lean"
expect_fail_match "theorem helper-where length (>60 lines)" "BadHelperWhere\.lean:4: \[length\]" \
  python3 -I "$linter" --files "$work/BadHelperWhere.lean"

{
  echo "module"
  echo ""
  echo "/-- Tactic def with 61 lines must fail length. -/"
  echo "def bad_def_by : True := by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  exact trivial"
} >"$work/BadDefBy.lean"
expect_fail_match "def := by length (>60 lines)" "BadDefBy\.lean:4: \[length\]" \
  python3 -I "$linter" --files "$work/BadDefBy.lean"

{
  echo "module"
  echo ""
  echo "/-- def ... where with 61-line tactic field and semicolon must fail both. -/"
  echo "def bad_def_where : And True True where"
  echo "  left := by"
  echo "    have h : True := trivial; exact h"
  echo "  right := by"
  for i in $(seq 1 60); do
    echo "    have h$i : True := trivial"
  done
  echo "    exact trivial"
} >"$work/BadDefWhere.lean"
expect_fail_match "def where semicolon" "BadDefWhere\.lean:6: \[semicolon\]" \
  python3 -I "$linter" --files "$work/BadDefWhere.lean"
expect_fail_match "def where single field length (>60 lines)" "BadDefWhere\.lean:7: \[length\]" \
  python3 -I "$linter" --files "$work/BadDefWhere.lean"

cat >"$work/OkDefWhere.lean" <<'LEAN'
module

/-- Non-proof def with where helper using let-semicolons and do-semicolons must pass. -/
def ok_nonproof_where (x : Nat) : Nat :=
  go x
where
  go (n : Nat) : Nat :=
    let a := n + 1;
    let b := a + 2;
    b

/-- Clean def ... where with short tactic fields must pass. -/
def ok_def_where : And True True where
  left := by
    trivial
  right := by
    exact trivial
LEAN
expect_pass "clean def where (non-proof semicolons + short tactic fields)" \
  python3 -I "$linter" --files "$work/OkDefWhere.lean"

# 16. Seeded tests: `_split_theorem` handling `let` and `match` in theorem statements.
{
  echo "module"
  echo ""
  echo "/-- Theorem with let in statement must not bypass length. -/"
  echo "theorem let_in_stmt (n : Nat) :"
  echo "    let m := n + 1"
  echo "    m = n + 1 := by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  rfl"
} >"$work/BadLetInStmt.lean"
expect_fail_match "let in statement does not bypass length" "BadLetInStmt\.lean:4: \[length\]" \
  python3 -I "$linter" --files "$work/BadLetInStmt.lean"

{
  echo "module"
  echo ""
  echo "/-- Theorem with match in statement must not bypass length. -/"
  echo "theorem match_in_stmt (x : Option Nat) :"
  echo "    match x with"
  echo "    | none => True"
  echo "    | some _ => True := by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  cases x <;> trivial"
} >"$work/BadMatchInStmt.lean"
expect_fail_match "match in statement does not bypass length" "BadMatchInStmt\.lean:4: \[length\]" \
  python3 -I "$linter" --files "$work/BadMatchInStmt.lean"

cat >"$work/OkLetSemiInStmt.lean" <<'LEAN'
module

/-- Semicolon separating a statement-level let binding is not a tactic semicolon. -/
theorem ok_let_semi (n : Nat) :
    let m := n + 1; m = n + 1 := by
  rfl
LEAN
expect_pass "let-semicolon inside theorem statement" python3 -I "$linter" --files "$work/OkLetSemiInStmt.lean"

# 17. Seeded tests: Rule 13 `[contract-conjuncts]` on `mp def` (4 vs 5 conjuncts + nested parens).
cat >"$work/OkContract.lean" <<'LEAN'
module

-- 4 top-level conjuncts in requires and 4 in ensures, with nested parens, strings, comments,
-- and quantified implications containing inner conjunctions.
public mp def okFn (a b c d : UInt64)
    requires
      a < 10 ∧
      (b < 10 ∧ c < 10 ∧ d < 10) ∧
      -- comment with ∧ ∧ ∧ ∧ ∧
      a + b < 20 ∧
      c + d < 20
    ensures
      result = a + b ∧
      (result < 20 ∧ a < 10 ∧ b < 10) ∧
      c < 10 ∧
      ∀ k : Nat, k < 4 → k < 5 ∧ k < 6 ∧ k < 7 ∧ k < 8 ∧ k < 9 :
    UInt64 := do
  return a + b

public mp def okImpFn (a : UInt64)
    ensures (a < 10) → result = a ∧ a < 10 ∧ a < 20 ∧ a < 30 ∧ a < 40 :
    UInt64 := do
  return a
LEAN
expect_pass "Rule 13 contract-conjuncts (4 top-level + nested parens/quantifier/implication)" \
  python3 -I "$linter" --files "$work/OkContract.lean"

cat >"$work/BadContractReq.lean" <<'LEAN'
module

public mp def badReqFn (a b c d e : UInt64)
    requires a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧ e < 10
    ensures result = a :
    UInt64 := do
  return a
LEAN
expect_fail_match "Rule 13 contract-conjuncts (5 in requires)" "BadContractReq\.lean:4: \[contract-conjuncts\]" \
  python3 -I "$linter" --files "$work/BadContractReq.lean"

cat >"$work/BadContractEns.lean" <<'LEAN'
module

public mp def badEnsFn (a : UInt64)
    ensures (result = a ∧ a < 10 ∧ a < 20 ∧ a < 30 ∧ a < 40) :
    UInt64 := do
  return a
LEAN
expect_fail_match "Rule 13 contract-conjuncts (5 in outer-paren ensures)" "BadContractEns\.lean:4: \[contract-conjuncts\]" \
  python3 -I "$linter" --files "$work/BadContractEns.lean"

# 18. Seeded tests: `mp prove` coverage (length, semicolon, destructure, wildcards, transport, escapes).
{
  echo "module"
  echo ""
  echo "mp prove longMp by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  exact trivial"
} >"$work/BadMpProveLen.lean"
expect_fail_match "mp prove length (>60 lines)" "BadMpProveLen\.lean:3: \[length\]" \
  python3 -I "$linter" --files "$work/BadMpProveLen.lean"

{
  echo "module"
  echo ""
  echo "-- readability-allow: length (complex multi-arm vcgen proof)"
  echo "mp prove waivedMp by"
  for i in $(seq 1 60); do
    echo "  have h$i : True := trivial"
  done
  echo "  exact trivial"
} >"$work/OkMpProveWaived.lean"
expect_pass "mp prove length waived with reason" python3 -I "$linter" --files "$work/OkMpProveWaived.lean"

cat >"$work/StaleMpProveEscape.lean" <<'LEAN'
module

-- readability-allow: length (stale on short mp prove)
mp prove shortMp by
  mp_vcgen
LEAN
expect_fail_match "mp prove stale-escape" "StaleMpProveEscape\.lean:3: \[stale-escape\]" \
  python3 -I "$linter" --files "$work/StaleMpProveEscape.lean"

cat >"$work/BadMpProveFaults.lean" <<'LEAN'
module

mp prove semiMp := by
  have h : True := trivial; exact h

mp prove
  multiLineMp by
  obtain ⟨a, b, c, d⟩ := h1
  rcases h2 with ⟨e, f, g, k⟩
  exact foo _ _ _ _
  exact eq_proof ▸ val
LEAN
expect_fail_match "mp prove semicolon" "BadMpProveFaults\.lean:4: \[semicolon\]" \
  python3 -I "$linter" --files "$work/BadMpProveFaults.lean"
expect_fail_match "mp prove obtain destructure" "BadMpProveFaults\.lean:8: \[destructure\]" \
  python3 -I "$linter" --files "$work/BadMpProveFaults.lean"
expect_fail_match "mp prove rcases destructure" "BadMpProveFaults\.lean:9: \[destructure\]" \
  python3 -I "$linter" --files "$work/BadMpProveFaults.lean"
expect_fail_match "mp prove wildcards" "BadMpProveFaults\.lean:10: \[wildcards\]" \
  python3 -I "$linter" --files "$work/BadMpProveFaults.lean"
expect_fail_match "mp prove transport" "BadMpProveFaults\.lean:11: \[transport\]" \
  python3 -I "$linter" --files "$work/BadMpProveFaults.lean"

# 19. Seeded tests: diff-only ratchet checks (fire on touched lines in --staged/--diff, never on untouched legacy).
mkdir -p "$work/diffrepo/Millipede/Enf"
(
  cd "$work/diffrepo"
  git init -q
  git config user.email test@example.invalid
  git config user.name test
  git config commit.gpgsign false
  cat >Millipede/Enf/Existing.lean <<'LEAN'
module

/-- Legacy untouched theorem containing diff-only patterns (must pass --enforced). -/
theorem legacy_patterns (h : True ∧ True ∧ True ∧ True) : True ∧ True ∧ True := by
  rcases h with ⟨a, b, c, d⟩
  have h2 := (⟨a, b, c, d⟩ : True ∧ True ∧ True ∧ True).2.2.1
  exact ⟨a, b, h2⟩
LEAN
  git add Millipede/Enf/Existing.lean
  git commit -q -m "initial enforced legacy"
)

# `--enforced` must pass on legacy diff-only patterns.
expect_pass "enforced mode ignores diff-only legacy patterns" \
  python3 -I "$linter" --root "$work/diffrepo" --enforced --enforced-dir Millipede/Enf

# Adding a clean theorem to the same enforced file must pass `--staged` without blaming legacy lines.
cat >>"$work/diffrepo/Millipede/Enf/Existing.lean" <<'LEAN'

/-- Clean new theorem added to enforced file. -/
theorem clean_addition (n : Nat) : n = n := by
  rfl
LEAN
git -C "$work/diffrepo" add Millipede/Enf/Existing.lean
expect_pass "staged clean addition in enforced file with legacy diff-only lines" \
  python3 -I "$linter" --root "$work/diffrepo" --staged
git -C "$work/diffrepo" commit -q -m "clean addition"

# Adding new diff-only violations must be caught in `--staged` and `--diff`.
cat >>"$work/diffrepo/Millipede/Enf/Existing.lean" <<'LEAN'

/-- New theorem with diff-only violations. -/
theorem new_diff_violations (h : True ∧ True ∧ True ∧ True) : True ∧ True ∧ True := by
  rcases h with ⟨a, b, c, d⟩
  have ⟨e, f, g, k⟩ := h
  have x := h.2.2.1
  have y : True ∧ True ∧ True ∧ True := ⟨_, _, _, _⟩
  exact ⟨a, b, x⟩

/-- New theorem with rintro destructure. -/
theorem new_rintro : True ∧ True ∧ True ∧ True → True := by
  rintro ⟨a, b, c, d⟩
  exact a

/-- New theorem with post-colon binder overflow. -/
theorem new_post_colon (a : Nat) (b : Nat) :
    ∀ (c : Nat) (d : Nat) (e : Nat), a + b + c + d + e = a + b + c + d + e := by
  intro c d e
  rfl

/-- New theorem with multi-exists after let. -/
theorem new_let_exists (a : Nat) :
    let b := a
    ∃ c, c = a ∧ c = b ∧ a = b := by
  exact ⟨a, rfl, rfl, rfl⟩
LEAN
git -C "$work/diffrepo" add Millipede/Enf/Existing.lean
expect_fail_match "diff-only anon-hyp-pack" "Existing\.lean:14: \[anon-hyp-pack\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf
expect_fail_match "diff-only pure-conj-conclusion" "Existing\.lean:14: \[pure-conj-conclusion\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf
expect_fail_match "diff-only rcases destructure" "Existing\.lean:15: \[destructure\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf
expect_fail_match "diff-only have destructure" "Existing\.lean:16: \[destructure\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf
expect_fail_match "diff-only proj-chain" "Existing\.lean:17: \[proj-chain\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf
expect_fail_match "diff-only angle wildcards" "Existing\.lean:18: \[wildcards\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf
expect_fail_match "diff-only rintro destructure" "Existing\.lean:23: \[destructure\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf
expect_fail_match "diff-only post-colon binders" "Existing\.lean:27: \[binders\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf
expect_fail_match "diff-only multi-exists after let" "Existing\.lean:35: \[multi-exists\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf

# Confirm legacy_patterns (lines 4-7) was NOT blamed in `--staged`.
diff_staged_out=$(python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf 2>&1 || true)
if printf '%s\n' "$diff_staged_out" | grep -q "legacy_patterns"; then
  echo "test-readability: FAIL [diff-only scoping]: untouched legacy_patterns was blamed"
  printf '%s\n' "$diff_staged_out" | sed 's/^/  /'
  failures=$((failures + 1))
fi

# Commit and verify `--diff HEAD~1..HEAD` catches the same diff-only violations.
git -C "$work/diffrepo" commit -q -m "add diff-only violations"
expect_fail_match "diff range catches proj-chain" "Existing\.lean:17: \[proj-chain\]" \
  python3 -I "$linter" --root "$work/diffrepo" --diff HEAD~1..HEAD --enforced-dir Millipede/Enf

# Test diff-only total struct-where length (>60 code lines across two <=60L fields).
{
  echo ""
  echo "/-- Structure-where theorem exceeding 60 total code lines across two fields. -/"
  echo "theorem long_total_where : And True True where"
  echo "  left := by"
  for i in $(seq 1 31); do
    echo "    have a$i : True := trivial"
  done
  echo "    exact trivial"
  echo "  right := by"
  for i in $(seq 1 31); do
    echo "    have b$i : True := trivial"
  done
  echo "    exact trivial"
} >>"$work/diffrepo/Millipede/Enf/Existing.lean"
git -C "$work/diffrepo" add Millipede/Enf/Existing.lean
expect_fail_match "diff-only total struct-where length (>60 lines)" "Existing\.lean:39: \[length\]" \
  python3 -I "$linter" --root "$work/diffrepo" --staged --enforced-dir Millipede/Enf

# 20. Adversarial regression tests (Bugs #1-#6 + diff-only negative boundaries).

# Bug #1: Waived diff-only rules (total struct-where length on theorem & def, and post-colon
# binders) must pass under BOTH `--staged` and `--enforced` (never false `[stale-escape]`).
mkdir -p "$work/waiverepo/Millipede/Waive"
(
  cd "$work/waiverepo"
  git init -q
  git config user.email test@example.invalid
  git config user.name test
  git config commit.gpgsign false
  {
    echo "module"
    echo ""
    echo "-- readability-allow: binders (matches upstream multi-forall spec)"
    echo "/-- Post-colon binder overflow waived with reason. -/"
    echo "theorem waived_post_colon (a : Nat) (b : Nat) :"
    echo "    ∀ (c : Nat) (d : Nat) (e : Nat), a + b + c + d + e = a + b + c + d + e := by"
    echo "  intro c d e"
    echo "  rfl"
    echo ""
    echo "-- readability-allow: length (multi-field struct-where exceeds 60 total lines)"
    echo "/-- Waived total struct-where theorem length. -/"
    echo "theorem waived_thm_where : And True True where"
    echo "  left := by"
    for i in $(seq 1 31); do
      echo "    have a$i : True := trivial"
    done
    echo "    exact trivial"
    echo "  right := by"
    for i in $(seq 1 31); do
      echo "    have b$i : True := trivial"
    done
    echo "    exact trivial"
    echo ""
    echo "-- readability-allow: length (multi-field def-where exceeds 60 total lines)"
    echo "/-- Waived total struct-where def length. -/"
    echo "def waived_def_where : And True True where"
    echo "  left := by"
    for i in $(seq 1 31); do
      echo "    have a$i : True := trivial"
    done
    echo "    exact trivial"
    echo "  right := by"
    for i in $(seq 1 31); do
      echo "    have b$i : True := trivial"
    done
    echo "    exact trivial"
  } >Millipede/Waive/Waived.lean
  git add Millipede/Waive/Waived.lean
)
expect_pass "Bug #1: waived diff-only rules pass --staged" \
  python3 -I "$linter" --root "$work/waiverepo" --staged --enforced-dir Millipede/Waive
git -C "$work/waiverepo" commit -q -m "waived diff-only decls"
expect_pass "Bug #1: waived diff-only rules pass --enforced (no stale-escape)" \
  python3 -I "$linter" --root "$work/waiverepo" --enforced --enforced-dir Millipede/Waive

# Bug #2: digit-suffixed identifier `h1.2.2.1` caught, depth-2 `.2.2` allowed.
cat >"$work/waiverepo/Millipede/Waive/ProjEdge.lean" <<'LEAN'
module

/-- Depth-2 projection is allowed; depth-3 on digit-suffixed identifier `h1.2.2.1` is caught. -/
theorem proj_edge (h1 : True ∧ True ∧ True ∧ True) : True := by
  have ok2 := h1.2.2
  exact h1.2.2.1
LEAN
git -C "$work/waiverepo" add Millipede/Waive/ProjEdge.lean
expect_fail_match "Bug #2: proj-chain catches h1.2.2.1" "ProjEdge\.lean:6: \[proj-chain\]" \
  python3 -I "$linter" --root "$work/waiverepo" --staged --enforced-dir Millipede/Waive

cat >"$work/waiverepo/Millipede/Waive/ProjOk.lean" <<'LEAN'
module

/-- Depth-2 projections on digit-suffixed identifiers must pass. -/
theorem proj_ok (h1 : True ∧ True ∧ True) : True := by
  exact h1.2.2
LEAN
git -C "$work/waiverepo" reset -q HEAD Millipede/Waive/ProjEdge.lean
rm -f "$work/waiverepo/Millipede/Waive/ProjEdge.lean"
git -C "$work/waiverepo" add Millipede/Waive/ProjOk.lean
expect_pass "Bug #2: depth-2 .2.2 allowed" \
  python3 -I "$linter" --root "$work/waiverepo" --staged --enforced-dir Millipede/Waive
git -C "$work/waiverepo" commit -q -m "proj ok"

# Bug #3: dotted `.cost`/`.ensures`/`.requires` in `mp def` contracts must not truncate clauses.
cat >"$work/BadDotCostContract.lean" <<'LEAN'
module

public mp def dotCostBad (s : State) (a b c d : UInt64)
    requires s.cost < 10 ∧ a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10
    cost 50 :
    UInt64 := do
  return a
LEAN
expect_fail_match "Bug #3: s.cost in 5-conjunct requires caught" "BadDotCostContract\.lean:4: \[contract-conjuncts\]" \
  python3 -I "$linter" --files "$work/BadDotCostContract.lean"

cat >"$work/OkDotCostContract.lean" <<'LEAN'
module

public mp def dotCostOk (s : State) (a b c : UInt64)
    requires s.cost < 10 ∧ a < 10 ∧ b < 10 ∧ c < 10
    cost 50 :
    UInt64 := do
  return a
LEAN
expect_pass "Bug #3: s.cost in 4-conjunct requires with cost clause (no ensures)" \
  python3 -I "$linter" --files "$work/OkDotCostContract.lean"

# Bug #4 & diff-only negative boundaries:
# - `A ∧ B ↔ P → Q ∧ R ∧ S` and `∃ x, P x → A ∧ B ∧ C` allowed by pure-conj-conclusion
# - 2-conjunct conclusion allowed
# - `let f : Nat → Nat → Nat → Nat` and 2 post-colon arrows on a 4-arg theorem allowed by binders
# - 3-conjunct `(h : A ∧ B ∧ C)` allowed by anon-hyp-pack
# - 3-wildcard `⟨_, _, _, a⟩` and 3-field `rcases`/`rintro`/`have` allowed
cat >"$work/waiverepo/Millipede/Waive/DiffNegatives.lean" <<'LEAN'
module

/-- Equivalence containing implication into 3 conjuncts is not a bare conjunction conclusion. -/
theorem iff_with_arrow (P Q R S A B : Prop) :
    A ∧ B ↔ P → Q ∧ R ∧ S := by
  sorry

/-- Existential containing implication into 3 conjuncts is not a bare conjunction conclusion. -/
theorem exists_with_arrow (P : Nat → Prop) (A B C : Prop) :
    ∃ x : Nat, P x → A ∧ B ∧ C := by
  sorry

/-- Two-conjunct bare conclusion is within the threshold. -/
theorem two_conj_concl : True ∧ True := by
  exact ⟨trivial, trivial⟩

/-- Statement-level `let` with arrow type must not inflate post-colon binder count. -/
theorem let_arrow_type (a b c d : Nat) :
    let f : Nat → Nat → Nat → Nat := fun x y z => x + y + z
    f a b c = f a b c := by
  rfl

/-- Two post-colon arrows on a 4-arg theorem stay below the post-colon threshold (>= 3). -/
theorem two_post_arrows (a : Nat) (b : Nat) (c : Nat) (d : Nat) :
    a = b → c = d → a + c = b + d := by
  intro h1 h2
  rw [h1, h2]

/-- Three-conjunct hyp pack, 3-field destructuring, and 3-wildcard angle ctor all pass. -/
theorem three_within_bounds (h : True ∧ True ∧ True) : True ∧ True ∧ True → True := by
  rcases h with ⟨a, b, c⟩
  have ⟨d, e, f⟩ := (⟨a, b, c⟩ : True ∧ True ∧ True)
  have _ : True ∧ True ∧ True ∧ True := ⟨_, _, _, a⟩
  rintro ⟨x, y, z⟩
  exact x
LEAN
git -C "$work/waiverepo" add Millipede/Waive/DiffNegatives.lean
expect_pass "Bug #4 & diff-only negative boundaries pass --staged" \
  python3 -I "$linter" --root "$work/waiverepo" --staged --enforced-dir Millipede/Waive
git -C "$work/waiverepo" commit -q -m "diff negatives ok"

# Bug #5: `def ... where` with `do` + inline `:= by omega` + `let a := 1; let b := 2` allowed,
# and primed identifier `by'` must not match tactic `by`.
cat >"$work/Bug5DefWhereDo.lean" <<'LEAN'
module

/-- Non-proof def ... where with do-block containing inline `:= by omega` and semicolons. -/
def doOverlay : MyRec where
  run x := do
    have h : 0 < 1 := by omega
    let a := x + 1;
    let b := a + 2;
    pure (b + if h then 1 else 0)

/-- Primed identifier `by'` must not be misclassified as tactic `by`. -/
theorem primed_by (by' : True) : True := by'
LEAN
{
  echo ""
  echo '/-- Multi-line term proof starting with primed identifier by'\'' must not trigger tactic length. -/'
  echo "theorem primed_by_long (by' : Nat → True) : True := by'"
  echo "  (0"
  for i in $(seq 1 60); do
    echo "    + 0"
  done
  echo "  )"
} >>"$work/Bug5DefWhereDo.lean"
expect_pass "Bug #5: def ... where do-block with inline := by and primed by' allowed" \
  python3 -I "$linter" --files "$work/Bug5DefWhereDo.lean"

# Bug #6: Leading attribute containing substring of theorem name (`@[simp (foo)] theorem p ...`).
cat >"$work/Bug6AttrName.lean" <<'LEAN'
module

/-- Single-letter theorem name occurring inside leading attribute `@[simp (foo)]`. -/
@[simp (foo)] theorem p (a b c d : Nat) : a = a := by
  rfl
LEAN
expect_pass "Bug #6: @[simp (foo)] theorem p parses binders cleanly" \
  python3 -I "$linter" --files "$work/Bug6AttrName.lean"

# Confirm `--enforced` on the real repository passes across all ENFORCED_DIRS.
expect_pass "enforced mode on repo (ENFORCED_DIRS)" \
  python3 -I "$linter" --root "$root" --enforced

if [ "$failures" = 0 ]; then
  echo "test-readability: green (all always-on & diff-only rules, escapes, mp def/prove, regressions, and git modes verified)"
  exit 0
else
  echo "test-readability: red ($failures failure(s))"
  exit 1
fi
