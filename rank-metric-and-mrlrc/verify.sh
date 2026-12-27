#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/5] Compiling Folded-Gabidulin MCA, Binary MDS(3), and Cloud MR-LRC C engines with ${CC} ${CFLAGS}..."
"${CC}" ${CFLAGS} "${DIR}/src/exp_fgab_rank_mca.c" -o "${DIR}/build/exp_fgab_rank_mca" -lm
"${CC}" ${CFLAGS} "${DIR}/src/exp_mds3_binary.c" -o "${DIR}/build/exp_mds3_binary"
"${CC}" ${CFLAGS} "${DIR}/src/exp_mrlrc_cloud.c" -o "${DIR}/build/exp_mrlrc_cloud"

echo "[2/5] Running live Folded-Gabidulin & Skew-Cramer rank-metric MCA C engine..."
"${DIR}/build/exp_fgab_rank_mca"

echo "[3/5] Running exhaustive binary-field MDS(3) C verifier (GF(2^8)..GF(2^16), full raw BGM23)..."
"${DIR}/build/exp_mds3_binary"

echo "[4/5] Running exhaustive Cloud MR-LRC C engine & byte-exact JSON diff against data/certified_mrlrc_matrices.json..."
"${DIR}/build/exp_mrlrc_cloud" "${DIR}/build/certified_mrlrc_matrices.json"
diff -u "${DIR}/data/certified_mrlrc_matrices.json" "${DIR}/build/certified_mrlrc_matrices.json"

echo "[5/5] Running exact Python verification suite (Groups 1-5 including independent full-H JSON audit)..."
python3 -W error "${DIR}/src/verify_rank_mds_exact.py"
