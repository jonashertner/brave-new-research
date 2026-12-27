#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CC="${CC:-cc}"
CFLAGS="-O3 -Wall -Wextra -Werror"

mkdir -p "${DIR}/build"

echo "[1/4] Compiling 252-bit SQIsign2D isogeny engine (op-count & timing builds) with ${CC} ${CFLAGS}..."
"${CC}" ${CFLAGS} -DCOUNT_OPS=1 "${DIR}/src/sqisign2d_isogeny_bench.c" -o "${DIR}/build/sqisign2d_ops"
"${CC}" ${CFLAGS} -DCOUNT_OPS=0 "${DIR}/src/sqisign2d_isogeny_bench.c" -o "${DIR}/build/sqisign2d_fast"

echo "[2/4] Running 128-step Kani diamond (DMPR Theta & Richelot) + K3 vGS/Kuwata/Hermite exact op-count verification..."
"${DIR}/build/sqisign2d_ops"

echo "[3/4] Running independent Python 252-bit SQIsign2D reference cross-verifier..."
python3 -W error "${DIR}/src/verify_sqisign2d_reference.py"

echo "[4/4] Running symbolic Shioda-Inose K3 modularity verifier for S_{K20} & S_{K50} (requires sympy)..."
SYMPY_PY=""
if python3 -c "import sympy" >/dev/null 2>&1; then
    SYMPY_PY="python3"
elif [[ -x "/usr/bin/python3" ]] && /usr/bin/python3 -c "import sympy" >/dev/null 2>&1; then
    SYMPY_PY="/usr/bin/python3"
fi

if [[ -n "${SYMPY_PY}" ]]; then
    "${SYMPY_PY}" -W error "${DIR}/src/verify_objective1_modularity.py"
else
    echo "  [SKIP] sympy not installed; install sympy (pip install sympy) to run verify_objective1_modularity.py."
fi
