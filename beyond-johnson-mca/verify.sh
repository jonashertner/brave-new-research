#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/4] Compiling All-Order Block-Min & 2D-DP shared library with ${CC} ${CFLAGS}..."
"${CC}" ${CFLAGS} -shared -fPIC "${DIR}/src/rbm_allorder.c" -o "${DIR}/build/librbm_allorder.so"

echo "[2/4] Verifying C 2D-DP exact max_wb parity, GF(1009) RREF, and d=1..6 frontier..."
python3 -W error "${DIR}/src/verify_rbm_allorder_dp.py"

echo "[3/4] Verifying 75/75 exact-Fraction WHIR schedules, 9/9 soundcalc zkVMs, B_min=50B & 2-adic primes..."
python3 -W error "${DIR}/src/verify_q128_and_beyond_johnson_whir.py"

echo "[4/4] Verifying Plain One-Point AG-Code Beyond-Johnson MCA (g=1 & g=2 live Taylor-ODE over F_1009)..."
python3 -W error "${DIR}/src/verify_plain_ag_mca.py"
