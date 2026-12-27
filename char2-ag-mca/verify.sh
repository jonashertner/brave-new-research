#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/7] Compiling Char-2 AG Cartier-X^2 & tau-Folded Hermitian C decoders with ${CC} ${CFLAGS}..."
"${CC}" ${CFLAGS} "${DIR}/src/front1_live_cartier_x2.c" -o "${DIR}/build/front1_live_cartier_x2"
"${CC}" ${CFLAGS} "${DIR}/src/front2_folded_char2_ag.c" -o "${DIR}/build/front2_folded_char2_ag" -lm

echo "[2/7] Running Front 1 plain char-2 AG Hasse Miracle+1, Cartier-X^2 & pullback verifier..."
python3 -W error "${DIR}/src/front1_plain_char2_ag.py"
"${DIR}/build/front1_live_cartier_x2"

echo "[3/7] Running Front 2 live C tau-folded Hermitian FAG_tau(H_q) decoder (H_4, H_8, H_16 past Johnson)..."
"${DIR}/build/front2_folded_char2_ag" --fast

echo "[4/7] Running Front 2 exact F_q[Z] Bareiss Cramer-Pruning MCA & Riemann-Hurwitz verifier..."
python3 -W error "${DIR}/src/front2_cramer_pruning_mca.py"

echo "[5/7] Running Front 3 char-2 Tango-Cartier & vector-bundle obstruction verifier..."
python3 -W error "${DIR}/src/front3_vb_obstructions.py"

echo "[6/7] Running Front 4 binary folded & unfolded True Q-128 WHIR / STIR exact-Fraction frontier..."
PYTHONPATH="${DIR}/src" python3 -W error "${DIR}/src/front4_binary_q128_whir_frontier.py"
PYTHONPATH="${DIR}/src" python3 -W error "${DIR}/src/front4_deep_q128_sweep.py"

echo "[7/7] Running Front 4 Dyadic-Triangle S_k basis & final exhaustive Q-128 certification..."
PYTHONPATH="${DIR}/src" python3 -W error "${DIR}/src/front4_q128_final_cert.py"
