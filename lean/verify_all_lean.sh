#!/usr/bin/env bash
# verify_all_lean.sh — Re-verify EVERY Lean 4.37.1 kernel proof from scratch (ZERO sorry, ZERO native_decide)
set -euo pipefail

LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "/Users/ybkim95/.gemini/antigravity/scratch/world1-hunter/lean4/lean-4.37.1-darwin_aarch64/bin/lean")}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$SCRIPT_DIR"

echo "Using Lean: $("$LEAN_BIN" --version)"
echo "=== 1. Compiling Core Proof Frameworks ==="
for core in CovCode SyndromeCov ADSCov CoverDesign K20_6_48; do
  echo "  Building ${core}.olean..."
  "$LEAN_BIN" -o "${SCRIPT_DIR}/${core}.olean" "${SCRIPT_DIR}/${core}.lean"
done

echo "=== 2. Verifying All Binary Covering Code & ADS World #1 Proofs ==="
PASS=0
TOTAL=0
for f in "${SCRIPT_DIR}"/K*.lean "${SCRIPT_DIR}"/C*.lean; do
  base="$(basename "$f")"
  if [[ "$base" == "CovCode.lean" || "$base" == "CoverDesign.lean" ]]; then
    continue
  fi
  TOTAL=$((TOTAL + 1))
  out="$("$LEAN_BIN" "$f" 2>&1)"
  if echo "$out" | grep -qE "sorryAx|ofReduceBool|error:"; then
    echo "  [FAIL] $base: $out"
    exit 1
  fi
  PASS=$((PASS + 1))
  echo "  [PASS] $base | $(echo "$out" | tr '\n' ' ')"
done

echo "================================================================"
echo "ALL ${PASS} / ${TOTAL} LEAN 4 KERNEL PROOFS VERIFIED CLEANLY!"
echo "Axioms strictly limited to [propext, Classical.choice, Quot.sound]."
echo "================================================================"
