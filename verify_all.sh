#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [[ -n "${CC:-}" ]]; then
    COMPILER="$CC"
elif command -v gcc >/dev/null 2>&1; then
    COMPILER="gcc"
elif command -v clang >/dev/null 2>&1; then
    COMPILER="clang"
else
    echo "ERROR: Neither gcc nor clang found on PATH." >&2
    exit 1
fi

export CC="$COMPILER"

echo "================================================================================"
echo "  Brave New Research - Full Self-Contained Verification Suite (11 Pillars)"
echo "  Compiler : $($CC --version | head -n 1)"
echo "  Python   : $(python3 --version)"
echo "  Flags    : -O3 -Wall -Wextra -Werror  |  python3 -W error"
echo "================================================================================"

START_TS=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")

PILLARS=(
    "hurwitz-motives"
    "kloosterman-rigidity"
    "beyond-johnson-mca"
    "binary-cartier-and-barriers"
    "qrom-and-hashes"
    "smooth-subgroup-hasse"
    "char2-ag-mca"
    "k3-shioda-inose-and-isogenies"
    "rank-metric-and-mrlrc"
    "q128-lower-bounds"
    "constant-alphabet-tower-mca"
)

for pillar in "${PILLARS[@]}"; do
    echo ""
    echo "--------------------------------------------------------------------------------"
    echo "  PILLAR: ${pillar}"
    echo "--------------------------------------------------------------------------------"
    P_START=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")
    bash "${ROOT_DIR}/${pillar}/verify.sh"
    P_END=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")
    P_ELAPSED=$(python3 -c "print(f'{${P_END} - ${P_START}:.2f}')")
    echo "  [OK] ${pillar} passed in ${P_ELAPSED}s"
done

END_TS=$(python3 -c "import time; print(f'{time.monotonic():.6f}')")
TOTAL_ELAPSED=$(python3 -c "print(f'{${END_TS} - ${START_TS}:.2f}')")

echo ""
echo "================================================================================"
echo "  ALL 11 RESEARCH PILLARS VERIFIED WITH ZERO ERRORS AND ZERO WARNINGS (${TOTAL_ELAPSED}s)"
echo "================================================================================"
