#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/6] Compiling all 5 smooth-subgroup & Hasse quotient-jet C verifiers with ${CC} ${CFLAGS}..."
for src in \
    theta_vs_dx_jet_rank \
    integral_jet_rank \
    deep_integral_jet_rank \
    linear_separant_jet_rank \
    hasse_qjet_fp6
do
    "${CC}" ${CFLAGS} "${DIR}/src/${src}.c" -o "${DIR}/build/${src}"
done

echo "[2/6] Running theta vs d/dX vs uncoupled shift-jet local rank C verifier over F_1009..."
"${DIR}/build/theta_vs_dx_jet_rank"

echo "[3/6] Running exact symbolic cyclic-coset, Casoratian, and Kronecker syndrome-pencil Python suite..."
python3 -W error "${DIR}/src/verify_cyclic_coset_and_pencil.py"

echo "[4/6] Running integral jet-scheme rank & deep symbolic separant-vanishing C verifiers..."
"${DIR}/build/integral_jet_rank"
"${DIR}/build/deep_integral_jet_rank"
"${DIR}/build/linear_separant_jet_rank"

echo "[5/6] Running live end-to-end Hasse quotient-jet interpolation over F_{37^6} (S*A = 60 > p = 37)..."
"${DIR}/build/hasse_qjet_fp6"

echo "[6/6] Running exact KoalaBear Hasse characteristic-p range audit (S + d <= p)..."
python3 -W error "${DIR}/src/verify_koala_hasse_range.py"
