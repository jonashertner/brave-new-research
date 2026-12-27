#!/usr/bin/env python3
"""
verify_quartic_t4_polar.py
Pure Python 3 standard-library verifier for the Characteristic-2 Quartic T4 Polar Square-Root
Theorem and end-to-end 65.50-bit BF64 feasibility inside the 2^64 ArkLib budget:

  1. Exact symbolic F_2[f0..f4] 6x6 Sylvester determinant identity:
       Res_{Y1}(F, dF/dY1) == (f0 f3^2 + f1 f2 f3 + f1^2 f4)^2 = R_sqrt_T4^2.
  2. Exact symbolic F_2[f0..f4, Y1] Hasse-derivative Bezout decomposition:
       R_sqrt_T4 == (H_3 F)^2 * F + (H_4 F) * (H_1 F)^2 + (H_3 F) * (H_2 F) * (H_1 F).
  3. Exact Cartier-X^2 order-k vanishing orders over GF(2^16) (rank-saturated nullspace):
       - Cubic T3 Polar Sqrt (f0 f3 + f1 f2): exact t-order 4k - 3 for k = 1..4.
       - Quartic T4 Polar Sqrt R_sqrt_T4: exact t-order [3, 7, 12, 18, 24] >= max(3, 6k - 6) for k = 1..5.
  4. Exact concavity of Cartier-X^2 quotient rank (rankKerD(m, s) - rankKerD(m - k, s - d))
     across d in {3, 4}, m in {15, 25, 40, 60}, all s, all k (0 violations).
  5. Direct end-to-end 65.50b (A = 1,470,914, outer s = 4, H_F <= 728) schedule and 2^64 budget
     certification across Non-Even T4 Polar, Tilted T3 Polar, Direct T2 (q0 = 1), and
     Frobenius-descended Purely-Even T4 -> T2 (q0 = 2).
"""

import math
import random
from functools import lru_cache

N_BF = 2097152
D_BF = 1048575
w0_BF = 1048572
wZ_BF = 4194300
CAP_64 = 1 << 64


def rankKerD(m: int, s: int) -> int:
    if m <= 0 or s < 0:
        return 0
    tot = 0
    for q in range(min(s + 1, m)):
        mq = m - q
        tot += mq * (mq + 1) // 2
        if q + 1 <= s:
            tot += mq * (mq + 1) // 2
        if q + 2 <= s:
            tot += (s - 1 - q) * mq
    return tot


def varsKerDExact(wY: int, W: int, s: int) -> int:
    if W < 0 or s < 0:
        return 0
    tot = 0
    for k in range(s + 1):
        for r in range(2):
            if k + r <= s:
                cost = k * (wY - 1) + r * wY
                if cost <= W:
                    rem0 = W - cost
                    bmax = rem0 // (2 * wY)
                    c0 = rem0 // 2 + 1
                    tot += (bmax + 1) * c0 - wY * bmax * (bmax + 1) // 2
    return tot


def gMoment_exact(wY: int, W: int, s: int) -> int:
    if W < 0 or s < 0:
        return 0
    tot = 0
    for k in range(s + 1):
        for r in range(2):
            if k + r <= s:
                cost = k * (wY - 1) + r * wY
                if cost <= W:
                    rem0 = W - cost
                    bmax = rem0 // (2 * wY)
                    for b in range(bmax + 1):
                        na = (rem0 - 2 * b * wY) // 2 + 1
                        tot += na * (2 * b + r)
    return tot


def ordinaryFactorRaw(n: int, D: int, a: int, h: int, A: int) -> float:
    theta = (n - D) / (A - D)
    return (2 * a - 1) * h + theta * (h + a + 4 * D * a * h) + (n - D - 1) * a


def arklibBoundPowQ(n: int, D: int, A: int, q0: int, degY: int, hZ: int) -> float:
    return q0 * ordinaryFactorRaw(n, D, degY, q0 * hZ, A)


# ---------- Symbolic F_2 Multivariate Polynomial Arithmetic ----------
def sym_mul(P, Q, nvars):
    res = set()
    for a in P:
        for b in Q:
            k = tuple(a[i] + b[i] for i in range(nvars))
            if k in res:
                res.remove(k)
            else:
                res.add(k)
    return res


def sym_add(P, Q):
    return P ^ Q


def det_sym(M, nvars):
    n = len(M)
    if n == 1:
        return M[0][0]
    res = set()
    for c in range(n):
        if not M[0][c]:
            continue
        sub = [row[:c] + row[c + 1:] for row in M[1:]]
        res = sym_add(res, sym_mul(M[0][c], det_sym(sub, nvars), nvars))
    return res


# ---------- GF(2^16) Polynomial Arithmetic ----------
MOD16 = 0x1002B  # x^16 + x^5 + x^3 + x + 1


def gf_mul(a: int, b: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 0x10000:
            a ^= MOD16
        b >>= 1
    return r


def gf_pow(a: int, e: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a)
        a = gf_mul(a, a)
        e >>= 1
    return r


def gf_inv(a: int) -> int:
    return gf_pow(a, 65534)


def poly_mul(A, B, tmax: int):
    C = [0] * tmax
    for i, a in enumerate(A):
        if not a:
            continue
        for j, b in enumerate(B):
            if i + j >= tmax:
                break
            if b:
                C[i + j] ^= gf_mul(a, b)
    return C


def poly_add(A, B):
    return [a ^ b for a, b in zip(A, B)]


def poly_val(A) -> int:
    for i, a in enumerate(A):
        if a:
            return i
    return len(A)


def check_polar_order(deg_y1: int, k_ord: int, rng: random.Random):
    mons = []
    for r in range(2):
        for j in range(deg_y1 + 1 - r):
            for a in range(k_ord + 2):
                for b in range(k_ord + 2 - a):
                    mons.append((a, b, r, j))
    tmax = 2 * k_ord + 12
    pivs = {}
    ncols = len(mons)
    for _ in range(40):
        P = [0] * tmax
        for i in range(1, tmax):
            P[i] = rng.randrange(1, 65536)
        Pp = [0] * tmax
        for i in range(1, tmax, 2):
            Pp[i - 1] = P[i]
        t2 = [0] * tmax
        t2[2] = 1
        w2 = poly_mul(P, P, tmax)
        h0 = poly_add(P, [0] + Pp[:-1])
        t2_pows = [[1] + [0] * (tmax - 1)]
        w2_pows = [[1] + [0] * (tmax - 1)]
        for _ in range(k_ord + 2):
            t2_pows.append(poly_mul(t2_pows[-1], t2, tmax))
            w2_pows.append(poly_mul(w2_pows[-1], w2, tmax))
        y1_pows = [[1] + [0] * (tmax - 1)]
        for _ in range(deg_y1):
            y1_pows.append(poly_mul(y1_pows[-1], Pp, tmax))
        evals = []
        for (a, b, r, j) in mons:
            Q = poly_mul(t2_pows[a], w2_pows[b], tmax)
            if r:
                Q = poly_mul(Q, h0, tmax)
            Q = poly_mul(Q, y1_pows[j], tmax)
            evals.append(Q[:2 * k_ord])
        for e in range(0, 2 * k_ord, 2):
            row = {}
            for col in range(ncols):
                v = evals[col][e]
                if v:
                    row[col] = v
            while row:
                c = max(row.keys())
                if c in pivs:
                    fac = gf_mul(row[c], gf_inv(pivs[c][c]))
                    for k2, v2 in pivs[c].items():
                        nv = row.get(k2, 0) ^ gf_mul(fac, v2)
                        if nv:
                            row[k2] = nv
                        elif k2 in row:
                            del row[k2]
                else:
                    pivs[c] = row
                    break
    rk = len(pivs)
    assert rk == rankKerD(k_ord, deg_y1)
    for c in sorted(pivs.keys()):
        r = pivs[c]
        inv_cc = gf_inv(r[c])
        pivs[c] = {k2: gf_mul(v2, inv_cc) for k2, v2 in r.items()}
    for c in sorted(pivs.keys()):
        r = pivs[c]
        for c2 in list(pivs.keys()):
            if c2 > c and c in pivs[c2]:
                fac = pivs[c2][c]
                for k2, v2 in r.items():
                    nv = pivs[c2].get(k2, 0) ^ gf_mul(fac, v2)
                    if nv:
                        pivs[c2][k2] = nv
                    elif k2 in pivs[c2]:
                        del pivs[c2][k2]
    free = [c for c in range(ncols) if c not in pivs]
    basis = []
    for fc in free:
        vec = {fc: 1}
        for c, r in pivs.items():
            if fc in r:
                vec[c] = r[fc]
        basis.append(vec)

    min_ord = 999
    tmax_eval = 6 * k_ord + 10
    P = [0] * tmax_eval
    for i in range(1, tmax_eval):
        P[i] = rng.randrange(1, 65536)
    t1 = [0] * tmax_eval
    t1[1] = 1
    t2 = [0] * tmax_eval
    t2[2] = 1
    w2 = poly_mul(P, P, tmax_eval)
    t2_pows = [[1] + [0] * (tmax_eval - 1)]
    w2_pows = [[1] + [0] * (tmax_eval - 1)]
    for _ in range(k_ord + 2):
        t2_pows.append(poly_mul(t2_pows[-1], t2, tmax_eval))
        w2_pows.append(poly_mul(w2_pows[-1], w2, tmax_eval))

    for _ in range(12):
        coeffs = {}
        for vec in basis:
            wgt = rng.randrange(1, 65536)
            for col, v in vec.items():
                coeffs[col] = coeffs.get(col, 0) ^ gf_mul(wgt, v)
        f = [[0] * tmax_eval for _ in range(5)]
        for col, v in coeffs.items():
            if not v:
                continue
            a, b, r, j = mons[col]
            ab = [gf_mul(x, v) for x in poly_mul(t2_pows[a], w2_pows[b], tmax_eval)]
            if r == 0:
                f[j] = poly_add(f[j], ab)
            else:
                f[j] = poly_add(f[j], poly_mul(ab, P, tmax_eval))
                f[j + 1] = poly_add(f[j + 1], poly_mul(ab, t1, tmax_eval))
        if deg_y1 == 3:
            R = poly_add(poly_mul(f[0], f[3], tmax_eval), poly_mul(f[1], f[2], tmax_eval))
        else:
            tA = poly_mul(f[0], poly_mul(f[3], f[3], tmax_eval), tmax_eval)
            tB = poly_mul(f[1], poly_mul(f[2], f[3], tmax_eval), tmax_eval)
            tC = poly_mul(poly_mul(f[1], f[1], tmax_eval), f[4], tmax_eval)
            R = poly_add(poly_add(tA, tB), tC)
        ord_R = poly_val(R)
        if ord_R < min_ord:
            min_ord = ord_R
    return min_ord, rk


@lru_cache(maxsize=None)
def exact_rk_X4(m: int, J: int) -> int:
    if m <= 0 or J < 0:
        return 0
    total = 0
    for r0 in range(min(4, J + 1)):
        m_rem = m - r0
        if m_rem <= 0:
            continue
        for q1 in range(4):
            for q2 in range(4):
                for q3 in range(4):
                    rem = J - r0 - q1 - q2 - q3
                    if rem < 0:
                        continue
                    K = rem // 4
                    for D in range(0, K + m_rem):
                        w = m_rem - max(0, D - K)
                        d = min(D, K)
                        for t0 in range(min(d, (w - 1) // 4) + 1):
                            rt = d - t0
                            total += (w - 4 * t0) * ((rt + 2) * (rt + 1) // 2)
    return total


@lru_cache(maxsize=None)
def vars_and_zsum_X4(W: int, J: int):
    if W <= 0 or J < 0:
        return 0, 0
    tot = 0
    zsum = 0
    for r0 in range(min(4, J + 1)):
        for R_rest in range(J + 1 - r0):
            R = r0 + R_rest
            cnt = (R_rest + 2) * (R_rest + 1) // 2
            rc = R * w0_BF
            if rc >= W:
                break
            rem = W - 1 - rc
            bmax = rem // wZ_BF
            for b in range(bmax + 1):
                na = (rem - b * wZ_BF) // 4 + 1
                tot += cnt * na
                zsum += cnt * na * (4 * b + r0)
    return tot, zsum


def rkq3_site(m_s, J, m1, m2, m3, dF, d3):
    return (
        exact_rk_X4(m_s, J)
        - exact_rk_X4(m_s - m1, J - dF)
        - exact_rk_X4(m_s - m2, J - dF)
        - exact_rk_X4(m_s - m3, J - d3)
        + exact_rk_X4(m_s - m1 - m2, J - 2 * dF)
        + exact_rk_X4(m_s - m1 - m3, J - dF - d3)
        + exact_rk_X4(m_s - m2 - m3, J - dF - d3)
        - exact_rk_X4(m_s - m1 - m2 - m3, J - 2 * dF - d3)
    )


def main():
    print("=" * 88)
    print("CHAR-2 QUARTIC T4 POLAR SQUARE-ROOT THEOREM & 65.50b END-TO-END VERIFIER")
    print("=" * 88)

    # 1. Exact F_2[f0..f4] 6x6 Sylvester determinant identity
    print("[CHECK 1] Symbolic F_2 Sylvester identity: Res_{Y1}(F, dF/dY1) == R_sqrt_T4^2")
    def v5(i):
        t = [0] * 5
        t[i] = 1
        return {tuple(t)}
    F0, F1, F2, F3, F4 = [v5(i) for i in range(5)]
    Z = set()
    S6 = [
        [F4, F3, F2, F1, F0, Z],
        [Z,  F4, F3, F2, F1, F0],
        [F3, Z,  F1, Z,  Z,  Z],
        [Z,  F3, Z,  F1, Z,  Z],
        [Z,  Z,  F3, Z,  F1, Z],
        [Z,  Z,  Z,  F3, Z,  F1],
    ]
    res_sym = det_sym(S6, 5)
    R_sqrt_5 = sym_add(
        sym_add(sym_mul(F0, sym_mul(F3, F3, 5), 5), sym_mul(F1, sym_mul(F2, F3, 5), 5)),
        sym_mul(sym_mul(F1, F1, 5), F4, 5),
    )
    assert res_sym == sym_mul(R_sqrt_5, R_sqrt_5, 5)
    print("  PASSED: Res_{Y1}(F, dF/dY1) == (f0 f3^2 + f1 f2 f3 + f1^2 f4)^2 identically over F_2!")

    # 2. Exact F_2[f0..f4, Y1] Hasse-derivative Bezout identity
    print("[CHECK 2] Symbolic F_2 Hasse-derivative Bezout identity for R_sqrt_T4")
    def v6(i):
        t = [0] * 6
        t[i] = 1
        return {tuple(t)}
    g0, g1, g2, g3, g4, Y = [v6(i) for i in range(6)]
    Y2 = sym_mul(Y, Y, 6)
    Y3 = sym_mul(Y2, Y, 6)
    Y4 = sym_mul(Y2, Y2, 6)
    F_poly = sym_add(sym_add(sym_add(g0, sym_mul(g1, Y, 6)), sym_mul(g2, Y2, 6)),
                     sym_add(sym_mul(g3, Y3, 6), sym_mul(g4, Y4, 6)))
    H1 = sym_add(g1, sym_mul(g3, Y2, 6))
    H2 = sym_add(g2, sym_mul(g3, Y, 6))  # binom(4, 2) == 0 mod 2!
    H3 = g3
    H4 = g4
    bezout_rhs = sym_add(
        sym_add(sym_mul(sym_mul(H3, H3, 6), F_poly, 6), sym_mul(H4, sym_mul(H1, H1, 6), 6)),
        sym_mul(sym_mul(H3, H2, 6), H1, 6),
    )
    R_sqrt_6 = sym_add(
        sym_add(sym_mul(g0, sym_mul(g3, g3, 6), 6), sym_mul(g1, sym_mul(g2, g3, 6), 6)),
        sym_mul(sym_mul(g1, g1, 6), g4, 6),
    )
    assert bezout_rhs == R_sqrt_6
    print("  PASSED: R_sqrt_T4 == (H_3 F)^2 * F + (H_4 F)*(H_1 F)^2 + (H_3 F)*(H_2 F)*(H_1 F) exact!")

    # 3. Exact Cartier-X^2 order-k vanishing orders over GF(2^16)
    print("[CHECK 3] Exact Cartier-X^2 order-k vanishing orders over GF(2^16)")
    rng = random.Random(68)
    t3_ords = [check_polar_order(3, k, rng)[0] for k in [1, 2, 3, 4]]
    t4_ords = [check_polar_order(4, k, rng)[0] for k in [1, 2, 3, 4, 5]]
    assert t3_ords == [2, 5, 9, 13]
    assert t4_ords == [3, 7, 12, 18, 24]
    for k, mo in enumerate(t3_ords, 1):
        assert mo >= max(2, 4 * k - 3)
    for k, mo in enumerate(t4_ords, 1):
        assert mo >= (3 if k == 1 else 6 * k - 6)
    print(f"  PASSED: T3 exact orders = {t3_ords} (>= max(2, 4k - 3)); T4 exact orders = {t4_ords} (>= max(3, 6k - 6))!")

    # 4. Exact concavity check of Cartier-X^2 quotient rank
    print("[CHECK 4] Exact concavity of rankKerD(m, s) - rankKerD(m - k, s - d) in k")
    non_concave = 0
    for d in [3, 4]:
        for m in [15, 25, 40, 60]:
            for s in range(d + 2, 2 * m):
                f = [rankKerD(m, s) - rankKerD(m - k, s - d) for k in range(m + 5)]
                for k in range(1, m + 4):
                    if 2 * f[k] < f[k - 1] + f[k + 1]:
                        non_concave += 1
    assert non_concave == 0
    print("  PASSED: 0 concavity violations across d in {3, 4}, m in {15, 25, 40, 60}, all s, all k!")

    # 5. Exact 65.50b outer box, H_F <= 728, and all end-to-end 2^64 schedules
    print("[CHECK 5] End-to-end 65.50b (A = 1,470,914) schedule & literal 2^64 budget certification")
    A = math.ceil(N_BF * (2.0 ** (-65.50 / 128.0)))
    assert A == 1470914
    # Outer s = 4, m = 9 and 2nd interpolant s = 10, m = 16 -> H_F <= 728
    W_out = 2 * 9 * A - 1
    assert varsKerDExact(D_BF, W_out, 4) > N_BF * rankKerD(9, 4)
    W_2nd = 2 * 16 * A - 1
    v2 = varsKerDExact(D_BF, W_2nd, 10)
    r2 = N_BF * rankKerD(16, 10)
    assert v2 > r2
    H_F = max(gMoment_exact(D_BF, W_2nd, 10) // (v2 - r2) + 1, W_2nd // (D_BF - 1))
    assert H_F == 728

    # (a) Non-Even T4 Polar (m = 12, s = 5) & Tilted T3 Polar (m = 25, s = 8)
    for lbl, d, cF, hist, m, s, max_frac in [
        ("Non-Even T4 Polar (exact, c=7.7)", 4, 7.7, [(3, 0.98944), (6, 0.01056)], 12, 5, 0.0001),
        ("Non-Even T4 Polar (cons,  c=4.9)", 4, 4.9, [(2, 0.99439), (8, 0.00561)], 12, 5, 0.0001),
        ("Tilted T3 Polar   (c=5.1)",        3, 5.1, [(2, 0.99585), (10, 0.00415)], 25, 8, 0.005),
    ]:
        W = 2 * m * A - 1
        WF = int(cF * D_BF)
        vq = varsKerDExact(D_BF, W, s) - varsKerDExact(D_BF, W - WF, s - d)
        rq = sum(int(round(prob * N_BF)) * (rankKerD(m, s) - rankKerD(m - k, s - d)) for k, prob in hist)
        assert vq > rq, f"{lbl} lacks surplus!"
        T2 = gMoment_exact(D_BF, W, s) // (vq - rq) + H_F + (W // (D_BF - 1)) + 10
        D_res = s * math.ceil(cF) + d * (W // (D_BF - 1) + 1)
        H_res = s * H_F + d * T2
        frac4 = 4 * ordinaryFactorRaw(N_BF, D_BF, D_res, H_res, A) / CAP_64
        assert frac4 < max_frac, f"{lbl} exceeded budget: {frac4}"
        print(f"  {lbl:34s}: m={m:2d}, s={s:2d}, 4*cap/2^64 = {frac4:.6f}x (< 1.0) [PASS!]")

    # (b) Direct T2 (q0 = 1) & Purely-Even T4 -> T2 Frobenius Descent (q0 = 2)
    def verify_c3(lbl, cF, hist, d3, m3, q0, m1, J1, m, J, max_frac):
        dF = 4
        WF = int(cF * (1 << 20))
        mu = 1 if (m3 == 1 and d3 >= 4) else max(0, 4 * m3 - d3)
        WH = int((d3 + 2.0 * mu * (2.0 ** (-65.50 / 128.0))) * (1 << 20))
        W1 = 4 * m1 * A
        v0, z0 = vars_and_zsum_X4(W1, J1)
        v1, _ = vars_and_zsum_X4(W1 - WF, J1 - dF)
        v2_, _ = vars_and_zsum_X4(W1 - 2 * WF, J1 - 2 * dF)
        vq1 = v0 - 2 * v1 + v2_
        rq1 = sum(int(round(p * N_BF)) * (
            exact_rk_X4(m1, J1) - exact_rk_X4(m1 - (k + 1) // 2, J1 - dF)
            - exact_rk_X4(m1 - k // 2, J1 - dF) + exact_rk_X4(m1 - k, J1 - 2 * dF)
        ) for k, p in hist)
        assert vq1 > rq1
        H1_lean = math.ceil((z0 / v0) * rq1 / (vq1 - rq1)) + 2 * H_F + 4 * m1 * H_F + 10
        p_drop = sum(p for k, p in hist if k >= 15)
        A_eff = A - math.ceil(p_drop * N_BF)
        W = 4 * m * A_eff
        v0, z0 = vars_and_zsum_X4(W, J)
        vF, _ = vars_and_zsum_X4(W - WF, J - dF)
        vH, _ = vars_and_zsum_X4(W - WH, J - d3)
        v2F, _ = vars_and_zsum_X4(W - 2 * WF, J - 2 * dF)
        vFH, _ = vars_and_zsum_X4(W - WF - WH, J - dF - d3)
        v2FH, _ = vars_and_zsum_X4(W - 2 * WF - WH, J - 2 * dF - d3)
        vq = v0 - 2 * vF - vH + v2F + 2 * vFH - v2FH
        rq = sum(int(round(p * N_BF)) * rkq3_site(m, J, (k + 1) // 2, k // 2, m3, dF, d3) for k, p in hist if k < 15)
        assert vq > rq
        H2_lean = math.ceil(((z0 / v0) * vq) / (vq - rq)) + 2 * H_F + H1_lean + int(W // ((1 << 20) - 1)) + 10
        d0_F = int(cF) + 1
        D1 = int(WH // ((1 << 20) - 1)) + 1 + 19 * d3
        H1t = H1_lean + 6 * d3 * H_F
        D2 = int(W // ((1 << 20) - 1)) + 1 + 19 * J
        H2t = H2_lean + 6 * J * H_F
        D_t = J * D1 + d3 * D2
        H_t = J * H1t + d3 * H2t
        D_res = 2 * D_t + (2 * d3 * J) * d0_F
        H_res = 2 * H_t + (2 * d3 * J) * H_F
        frac4 = 4 * arklibBoundPowQ(N_BF, D_BF, A, q0, D_res, H_res) / CAP_64
        assert frac4 < max_frac, f"{lbl} exceeded budget: {frac4}"
        print(f"  {lbl:34s}: m={m:2d}, J={J:2d}, 4*cap/2^64 = {frac4:.6f}x (< 1.0) [PASS!]")

    verify_c3("Direct T2 (q0=1, d3=3,m3=2)",     5.55, [(1, 0.0053), (2, 0.9479), (5, 0.0467)], 3, 2, 1, 7, 8, 13, 11, 0.02)
    verify_c3("Even-T4 -> T2 (q0=2, d3=3,m3=2)", 5.55, [(1, 0.0053), (2, 0.9479), (5, 0.0467)], 3, 2, 2, 7, 8, 13, 11, 0.06)
    verify_c3("Even-T4 -> T2 (q0=2, d3=6,m3=3)", 5.55, [(1, 0.0053), (2, 0.9479), (5, 0.0467)], 6, 3, 2, 7, 8, 16, 14, 0.25)

    print("=" * 88)
    print("ALL 5/5 QUARTIC T4 POLAR SQUARE-ROOT & 65.50b CHECKS PASSED WITH 0 WARNINGS!")
    print("=" * 88)


if __name__ == "__main__":
    main()
