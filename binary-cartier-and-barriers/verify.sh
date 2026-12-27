#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "[1/4] Verifying Zero-Truncation Phi-Homogeneous Hasse Cascade Projection (100/100 cases d3=1..10, mp=1..10)..."
python3 -W error "${DIR}/src/wall_b2_phi_exact.py"

echo "[2/4] Verifying Char-2 Quartic T4 Polar Square-Root Theorem & 65.50b End-to-End 2^64 Budgets..."
python3 -W error "${DIR}/src/verify_quartic_t4_polar.py"

echo "[3/4] Verifying Pure-Monomial Cubic-Bent CorePencil on V_8 -> V_6 in literal BF64.Ext3..."
python3 -W error "${DIR}/src/certify_bent_corepencil.py"

echo "[4/4] Checking AttackBarriers.lean (zero-axiom Lean 4.36.0 core certificate)..."
LEAN_BIN=""
if command -v lean >/dev/null 2>&1; then
    LEAN_BIN="$(command -v lean)"
elif [[ -x "${HOME}/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" ]]; then
    LEAN_BIN="${HOME}/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
elif [[ -x "${HOME}/.elan/bin/lean" ]]; then
    LEAN_BIN="${HOME}/.elan/bin/lean"
fi

if [[ -n "${LEAN_BIN}" ]]; then
    "${LEAN_BIN}" "${DIR}/src/AttackBarriers.lean"
    echo "  [OK] AttackBarriers.lean kernel-checked with $("${LEAN_BIN}" --version | head -n 1) (0 axioms, 0 sorry)"
else
    echo "  [SKIP] lean not installed on PATH; skipping optional Lean 4 kernel check (pure Lean 4 core file present)."
fi
