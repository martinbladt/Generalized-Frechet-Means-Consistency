#!/usr/bin/env bash
# Checks the Lean formalisation.
#   bash check.sh              re-checks the record made when the library was compiled (Python only, no Lean)
#   bash check.sh --lean       also runs `lean Check.lean` and compares its output with expected_output.txt;
#                              needs LEAN_SYSROOT (Lean), MATHLIB (Mathlib) and PHI_BUILD (a build made by replay.py)
#   bash check.sh --recompile  compiles the library with Lean and Mathlib first (several hours), checks the new build
#                              against the record, and then does the same as --lean
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-offline}"

offline() {
  python3 -B verify.py ${1+"$1"}
}

run_lean() {
  : "${LEAN_SYSROOT:?set LEAN_SYSROOT to the Lean toolchain}" "${MATHLIB:?set MATHLIB to the Mathlib checkout}" "${PHI_BUILD:?set PHI_BUILD to the build of replay.py}"
  echo "== Running Check.lean"
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' EXIT
  libs="$PHI_BUILD/lib:$MATHLIB/.lake/build/lib/lean"
  for p in "$MATHLIB"/.lake/packages/*; do libs="$libs:$p/.lake/build/lib/lean"; done
  LEAN_PATH="$libs:$LEAN_SYSROOT/lib/lean" LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean" \
    "$LEAN_SYSROOT/bin/lean" Check.lean > "$tmp/raw.txt"
  # Lean breaks long lines inside the axiom list; join them
  python3 -c 'import re,sys; sys.stdout.write(re.sub(r",\n\s*", ", ", sys.stdin.read()))' < "$tmp/raw.txt" > "$tmp/out.txt"
  cat "$tmp/out.txt"
  if ! diff "$tmp/out.txt" expected_output.txt; then echo "FAIL: output differs from expected_output.txt"; exit 1; fi
  total=$(grep -c "^#print axioms" Check.lean)
  found=$(grep -c "depends on axioms" "$tmp/out.txt" || true)
  [ "$found" -eq "$total" ] || { echo "FAIL: expected $total results, found $found"; exit 1; }
  if grep -q "sorryAx" "$tmp/out.txt"; then echo "FAIL: sorryAx"; exit 1; fi
  free=$(grep -vc "Classical.choice" "$tmp/out.txt" || true)
  echo "OK: all $total statements of Check.lean are proved; $free of them depend only on propext and Quot.sound."
}

recompile() {
  command -v elan >/dev/null || { echo "install elan first: https://github.com/leanprover/elan"; exit 1; }
  ROOT="$(pwd)"
  TOOLCHAIN="$(cat lean-toolchain)"
  elan toolchain install "$TOOLCHAIN"
  export LEAN_SYSROOT="$(elan run "$TOOLCHAIN" lean --print-prefix)"
  export PATH="$LEAN_SYSROOT/bin:$PATH"
  export MATHLIB="${MATHLIB:-$ROOT/../mathlib-phi1}"
  if [ ! -d "$MATHLIB/.git" ]; then
    git clone --no-checkout https://github.com/leanprover-community/mathlib4.git "$MATHLIB"
  fi
  git -C "$MATHLIB" checkout --detach 905b95818eb32af7874a58b427f50c1711a5e96c
  (cd "$MATHLIB" && MATHLIB_CACHE_FROM=legacy lake exe cache get $(cat "$ROOT/deps.txt"))
  unset DEV_REUSE
  export PHI_BUILD="$(mktemp -d)" JOBS="${JOBS:-1}"
  echo "== Compiling the library into $PHI_BUILD (one worker; set JOBS=n for more)"
  python3 replay.py
  offline "$PHI_BUILD"
  run_lean
}

case "$mode" in
  offline)    offline ;;
  --lean)     offline; run_lean ;;
  --recompile) recompile ;;
  *) echo "usage: bash check.sh [--lean | --recompile]"; exit 2 ;;
esac
