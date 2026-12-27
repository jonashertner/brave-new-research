#!/usr/bin/env python3
"""
prove_jacobi_n2111_and_k20.py
Standalone verifier for the N_{2111, 32} Jacobi sum to rigid CY3 reduction:
1. Includes the exact +6 * 1_{p == 1 mod 3} (= +3 + 3*chi_{-3}(p)) Locus-3 order-3 character
   correction and asserts diff == 0 for ALL primes p = 5..53 (including p = 5!).
2. Asserts exact T_{CY3}(p) == -a_p(f_{4,6}) - p*chi_{-3}(p) - 2 (NOT -(p+1)*chi_{-3}(p) - 2!).
3. Runs cleanly under `python3 -W error` with 0 warnings and 0 assertion failures.
"""
import math
from fractions import Fraction
from pathlib import Path

DATA_DIR = Path(__file__).resolve().parent.parent / "data"

def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def eta_q(factors, nmax):
    shift = sum(m * e for m, e in factors) // 24
    N = nmax - shift
    poly = [0] * (N + 1); poly[0] = 1
    for m, e in factors:
        for _ in range(e):
            pent = []; k = 1
            while True:
                p1 = m * (k * (3 * k - 1) // 2)
                p2 = m * (k * (3 * k + 1) // 2)
                sgn = -1 if (k % 2 == 1) else 1
                if p1 <= N: pent.append((p1, sgn))
                if p2 <= N: pent.append((p2, sgn))
                if p1 > N and p2 > N: break
                k += 1
            nxt = [0] * (N + 1)
            for i, c in enumerate(poly):
                if c == 0: continue
                nxt[i] += c
                for off, sgn in pent:
                    if i + off <= N: nxt[i + off] += sgn * c
            poly = nxt
    res = [0] * (nmax + 1)
    for i, c in enumerate(poly):
        if i + shift <= nmax: res[i + shift] = c
    return res

def main():
    with open(DATA_DIR / "d5_jacobi_n01.tsv") as f:
        lines = [ln.strip().split("\t") for ln in f if ln.strip()]
    h1 = lines[0]
    r1 = [[int(x) for x in ln] for ln in lines[1:]]
    f4_6 = eta_q([(1, 2), (2, 2), (3, 2), (6, 2)], 260)
    col = h1.index("N_2111_32")

    checked = 0
    for r in r1:
        p = r[0]
        if p > 53: break
        f = [0] + [legendre(1 - u, p) for u in range(1, p)]
        f2 = [0] * p
        for u in range(1, p):
            for w in range(1, p): f2[(u * w) % p] += f[u] * f[w]
        f3 = [0] * p
        for u in range(1, p):
            for w in range(1, p): f3[(u * w) % p] += f2[u] * f[w]
        T_cy3 = sum(f[v] * f3[pow(v, 3, p)] for v in range(1, p))

        N3 = p * p - 6 * p + 10 + 2 * legendre(-3, p)
        num_bdy = ((p - 2)**2 - p) * (p - 2)**4 + 3 * ((p - 2)**2 - p) + 3 * (p - 3) * (1 - p)
        ord3_corr = 6 if (p % 3 == 1) else 0  # = 3 + 3 * chi_{-3}(p), 6 order-3 pairs on Locus 3!
        exact_rhs = Fraction(p * N3) + Fraction(num_bdy, (p - 1)**2) + Fraction(6, p - 1) + ord3_corr - 3 * T_cy3
        assert exact_rhs.denominator == 1
        assert exact_rhs == p**4 - 10*p**3 + 39*p**2 - 73*p + 64 + (2*p + 3)*legendre(-3, p) - 3*T_cy3
        assert r[col] == exact_rhs, f"FAIL at p={p}: {r[col]} vs {exact_rhs}"
        assert T_cy3 == -f4_6[p] - p * legendre(-3, p) - 2, f"FAIL T_CY3 at p={p}"
        checked += 1
        print(f"  p={p:2d}: actual={r[col]:7d}, exact_rhs={int(exact_rhs):7d}, diff=0, T_cy3={T_cy3:6d} == -a_p(f4_6)-p*chi_-3-2 [OK]")
    print(f"ALL {checked} PRIMES p = 5..53 PASSED WITH diff == 0 AND 0 FAILURES!")

if __name__ == "__main__":
    main()
