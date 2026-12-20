#!/usr/bin/env bash
# See VERIFICATION.md. Both main theorems and the audit are checked by replay.sh.
set -euo pipefail
cd "$(dirname "$0")/.."

mode=${1:-normal}
if (($# > 1)); then mode=invalid; fi
case "$mode" in
  normal|--archives|--no-cache|--check-files) ;;
  *) echo "usage: bash scripts/verify.sh [--archives|--no-cache|--check-files]" >&2; exit 2 ;;
esac
python3 -B scripts/check_files.py
if [[ "$mode" == --check-files ]]; then exit 0; fi
python3 -B tests/check_paper.py
if [[ "$mode" == --archives ]]; then
  python3 -B scripts/bootstrap.py --local-lean
  export PATH="$PWD/.lake/lean/bin:$PATH"
  bash replay.sh --archives --release
  lake --packages=.lake/overrides.json env lean -DwarningAsError=true UnitCostReview.lean
  lake --packages=.lake/overrides.json env lean -DwarningAsError=true --run examples/Paper.lean width
else
  if [[ "$mode" == normal ]]; then
    roots=$(python3 -B scripts/mathlib_imports.py)
    if [[ -z "$roots" ]]; then echo "No mathlib imports found" >&2; exit 1; fi
    # The helper emits a list of module identifiers, one per line.
    imports=()
    while IFS= read -r module; do imports+=("$module"); done <<<"$roots"
    lake exe cache get "${imports[@]}"
  fi
  bash replay.sh --release
  lake env lean -DwarningAsError=true UnitCostReview.lean
  lake env lean -DwarningAsError=true --run examples/Paper.lean width
fi
echo "Both main theorems, audit, kernel replay and review statements passed."
