#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/5] Compiling Constant-Base-Field Frobenius GS95/GS96 Tower C decoder with ${CC} ${CFLAGS}..."
"${CC}" ${CFLAGS} "${DIR}/src/front2_tower_beyond_johnson_decoder.c" -o "${DIR}/build/front2_tower_beyond_johnson_decoder" -pthread -lm

echo "[2/5] Running Front 1 Routes A/B/C obstruction, Tsfasman-Vladut & Carlitz-Hayes verifier..."
python3 -W error "${DIR}/src/front1_obstructions_and_carlitz.py"

echo "[3/5] Running Front 2 live exact F_{256}[Z] Bareiss Cramer-Pruning MCA (GS96 L2 & GS95 Level 3)..."
python3 -W error "${DIR}/src/front2_live_cramer_pruning_tower_mca.py"

echo "[4/5] Running Front 2 compiled-C beyond-Johnson tower decoder (GS95 L3/F_16, GS96 L2/F_64, GS95 L2/F_64 > dJ_Rtr & Obstruction A1)..."
"${DIR}/build/front2_tower_beyond_johnson_decoder" --fast

echo "[5/5] Running Front 3 exact-Fraction Binius / small-base-field post-quantum IOP comparison..."
python3 -W error "${DIR}/src/front3_binius_iop_exact_comparison.py"
