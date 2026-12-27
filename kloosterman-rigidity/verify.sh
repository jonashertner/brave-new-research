#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/7] Compiling all 6 Kloosterman Rigidity C verifiers with ${CC} ${CFLAGS}..."
for src in \
    exp1_cphi_second_moment \
    exp2_lattes_and_primitive \
    exp3_gowers_and_energy \
    exp5_fiber_product_gapb \
    exp6_twisted_imprim_and_universal_barrier \
    verify_adversarial_kloosterman
do
    "${CC}" ${CFLAGS} "${DIR}/src/${src}.c" -o "${DIR}/build/${src}" -lm
done

echo "[2/7] Running Theorem 2.1 degree-free C_phi second-moment verification..."
"${DIR}/build/exp1_cphi_second_moment"

echo "[3/7] Running Theorem 2.3 universal Lattes & primitive S_m wr S_2 / Rank-3 verification..."
"${DIR}/build/exp2_lattes_and_primitive"

echo "[4/7] Running Theorem 2.4(1) Fourier, cross-ratio & Gowers U^3 verification..."
"${DIR}/build/exp3_gowers_and_energy"

echo "[5/7] Running Theorem 2.4(2)-(3) Target-Parseval & twisted-imprimitivity verifiers..."
"${DIR}/build/exp5_fiber_product_gapb"
"${DIR}/build/exp6_twisted_imprim_and_universal_barrier"

echo "[6/7] Running independent adversarial C stress suite (supersingular Lattes, pathological phi, non-monotone L^q)..."
"${DIR}/build/verify_adversarial_kloosterman"

echo "[7/7] Running exact constants, N=4000 Sanov rates, d1=2 involution rescue & permutation verifier..."
python3 -W error "${DIR}/src/verify_constants_and_sanov.py"
