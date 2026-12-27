#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/6] Compiling QROM operator-norm, Poseidon2 Groebner, and hash benchmark engines with ${CC} ${CFLAGS}..."
"${CC}" ${CFLAGS} "${DIR}/src/qrom_exact_opnorm.c" -o "${DIR}/build/qrom_exact_opnorm" -lm
"${CC}" ${CFLAGS} "${DIR}/src/poseidon2_groebner_audit.c" -o "${DIR}/build/poseidon2_groebner_audit" -lm
"${CC}" ${CFLAGS} -I"${DIR}/src" "${DIR}/src/bench_poseidon2_vs_blake2b400.c" -o "${DIR}/build/bench_poseidon2_vs_blake2b400"

echo "[2/6] Running exact C compressed-oracle operator-norm & 625-dim database verification..."
"${DIR}/build/qrom_exact_opnorm"

echo "[3/6] Running exact-Fraction Front A QROM verifier (35/54 collision, 35/18 Merkle, SHA-384 vs 49 B)..."
python3 -W error "${DIR}/src/verify_front_a_qrom.py"

echo "[4/6] Running live GF(p_KoalaBear) Poseidon2 Macaulay / Groebner & subspace-trail C audit..."
"${DIR}/build/poseidon2_groebner_audit"

echo "[5/6] Running Poseidon2 vs BLAKE2b-400 / SHAKE256-400 / SHA-512/400 parity & fast throughput check..."
"${DIR}/build/bench_poseidon2_vs_blake2b400" --fast

echo "[6/6] Running exact Front B Poseidon2 algebraic-margin, t=3 infinity quirk, and recursive AIR verifier..."
python3 -W error "${DIR}/src/verify_front_b_poseidon2.py"
