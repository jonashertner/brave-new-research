#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "[1/3] Running Front 1 exact-Fraction Merkle dominance, 3-regime QROM floors & exhaustive DP lower bounds..."
python3 -W error "${DIR}/src/verify_front1_lower_bound.py"

echo "[2/3] Running Front 2 certified global-minimum True Q-128 Pure WHIR vs true-DegCor STIR frontier (54/54 schedules)..."
python3 -W error "${DIR}/src/verify_front2_global_min.py"

echo "[3/3] Running Front 3 QROM PoW grinding sweep, Rabin irreducibles & Q-64/80/96/100/128 engineering ladder..."
python3 -W error "${DIR}/src/verify_front3_escape_hatches.py"
