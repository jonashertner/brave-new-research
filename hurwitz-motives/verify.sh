#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/5] Compiling Pillar 1 C verifiers with ${CC} ${CFLAGS}..."
"${CC}" ${CFLAGS} "${DIR}/src/van_luijk_sk20.c" -o "${DIR}/build/van_luijk_sk20"
"${CC}" ${CFLAGS} "${DIR}/src/van_luijk_sk50.c" -o "${DIR}/build/van_luijk_sk50"
"${CC}" ${CFLAGS} "${DIR}/src/van_luijk_s221.c" -o "${DIR}/build/van_luijk_s221" -lm
"${CC}" ${CFLAGS} -pthread "${DIR}/src/d5_strata_enum.c" -o "${DIR}/build/d5_strata_enum"

echo "[2/5] Running UB-free multithreaded D=5 strata enumeration & byte-exact TSV diff..."
"${DIR}/build/d5_strata_enum" "${DIR}/build/d5_strata_s50.tsv"
diff -u "${DIR}/data/d5_strata_s50.tsv" "${DIR}/build/d5_strata_s50.tsv"

echo "[3/5] Running standalone Jacobi sum -> rigid CY3 verifier..."
python3 -W error "${DIR}/src/prove_jacobi_n2111_and_k20.py"

echo "[4/5] Running Hurwitz motives master suite (10/10 checks, S_{K20} & S_{K50} rho=19)..."
python3 -W error "${DIR}/src/verify_hurwitz_motives_master.py"

echo "[5/5] Running Ribet Q-curve K3 S_{221, 5}^- symbolic, blow-up height & van Luijk verifier..."
python3 -W error "${DIR}/src/verify_s221_ribet_k3.py"
