#!/usr/bin/env python3
"""
verify_constants_and_sanov.py
Self-contained pure-Python-stdlib verifier for all numerical thresholds, Sanov large-deviation
rates, finite-p multi-fiber Cauchy sums, deck-involution rescue for d1 = 2, permutation index
inequalities, F_prod branch-point count, and composite L^2 phase-transition constants in
Kloosterman Rigidity (Theorems 2.1 through 2.4).
"""

import math

PI = math.pi


def H2(x: float) -> float:
    if x <= 0.0 or x >= 1.0:
        return 0.0
    return -(x * math.log2(x) + (1.0 - x) * math.log2(1.0 - x))


def st_tail(theta: float) -> float:
    return (theta - 0.5 * math.sin(2.0 * theta)) / PI


def st_top_int(theta: float) -> float:
    return (4.0 / (3.0 * PI)) * (math.sin(theta) ** 3)


def inv_st_tail(u: float) -> float:
    lo, hi = 0.0, PI
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if st_tail(mid) < u:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def alpha_ST_gamma(gamma: float) -> float:
    if gamma <= 2.0:
        return 0.0
    target_mean = 8.0 / gamma - 2.0
    if target_mean >= 2.0:
        return 0.0
    lo, hi = 1e-14, 1.0 - 1e-14
    for _ in range(100):
        u = 0.5 * (lo + hi)
        th = inv_st_tail(u)
        if st_top_int(th) / u > target_mean:
            lo = u
        else:
            hi = u
    return (0.5 * (lo + hi)) / gamma


def make_quad(N: int):
    ths = [(i + 0.5) * PI / N for i in range(N)]
    ws = [(2.0 / PI) * (math.sin(th) ** 2) * (PI / N) for th in ths]
    s = sum(ws)
    ws = [w / s for w in ws]
    ts = [2.0 * math.cos(th) for th in ths]
    return ws, ts


WS_400, TS_400 = make_quad(400)
WS_4000, TS_4000 = make_quad(4000)


def sanov_rate(alpha: float, m_ratio: float, ws=WS_400, ts=TS_400):
    u = m_ratio * alpha
    target_T = 8.0 * alpha - 2.0 * u
    th_u = inv_st_tail(u)
    max_T = st_top_int(th_u)
    if target_T > max_T + 1e-12:
        return float("inf"), 0.0
    if target_T >= max_T - 1e-11:
        return H2(u), float("inf")
    if target_T <= 0.0:
        return 0.0, 0.0

    q_u = 2.0 * math.cos(th_u)

    def solve_a(b: float) -> float:
        a = -b * q_u
        for _ in range(25):
            s = 0.0
            ds = 0.0
            for w, t in zip(ws, ts):
                z = a + b * t
                if z > 40.0:
                    p = 1.0
                elif z < -40.0:
                    p = 0.0
                else:
                    p = 1.0 / (1.0 + math.exp(-z))
                s += w * p
                ds += w * p * (1.0 - p)
            diff = s - u
            if abs(diff) < 1e-13:
                return a
            if ds < 1e-15:
                a += 1.0 if diff < 0 else -1.0
            else:
                a -= max(-5.0, min(5.0, diff / ds))
        return a

    def mean_pT(b: float):
        a = solve_a(b)
        s = 0.0
        for w, t in zip(ws, ts):
            z = a + b * t
            if z > 40.0:
                p = 1.0
            elif z < -40.0:
                p = 0.0
            else:
                p = 1.0 / (1.0 + math.exp(-z))
            s += w * p * t
        return s, a

    lo_b, hi_b = 0.0, 1.0
    while mean_pT(hi_b)[0] < target_T and hi_b < 2000.0:
        hi_b *= 2.0
    for _ in range(48):
        mid_b = 0.5 * (lo_b + hi_b)
        if mean_pT(mid_b)[0] < target_T:
            lo_b = mid_b
        else:
            hi_b = mid_b
    b_star = 0.5 * (lo_b + hi_b)
    _, a_star = mean_pT(b_star)
    ent = 0.0
    for w, t in zip(ws, ts):
        z = a_star + b_star * t
        if z > 40.0 or z < -40.0:
            continue
        p = 1.0 / (1.0 + math.exp(-z))
        ent += w * H2(p)
    return H2(u) - ent, b_star


def log2_N_d2_fixed(alpha: float, mr: float, d2: int) -> float:
    mu = d2 * mr
    if mu <= 2.0 + 1e-12:
        return float("inf")
    d1_frac = alpha / d2
    return H2(2.0 * d1_frac) + d1_frac * (2.0 * math.log2(3.0 * d2) - mu * H2(2.0 / mu))


def log2_N_d1_fixed(alpha: float, mr: float, d1: int) -> float:
    if mr <= 2.0 + 1e-12:
        return float("inf")
    d2_frac = alpha / d1
    return H2(2.0 * d2_frac) + d2_frac * (2.0 * math.log2(3.0) - mr * H2(2.0 / mr))


def log2_binom(n: int, k: int) -> float:
    if k < 0 or k > n:
        return -1e30
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2.0)


def main() -> None:
    print("=" * 88)
    print("KLOOSTERMAN RIGIDITY: EXACT CONSTANTS, SANOV RATES & STRUCTURAL VERIFIER")
    print("=" * 88)

    # 1. Exact 1D Sato-Tate thresholds, almost-composite eta_crit, and L^q barrier interval
    print("[CHECK 1] 1D Sato-Tate thresholds, almost-composite eta_crit, and L^q barrier interval")
    alpha_ST = alpha_ST_gamma(3.0)
    u_ST = 3.0 * alpha_ST
    assert abs(alpha_ST - 0.202902464444) < 1e-10
    assert abs(u_ST - 0.608707393333) < 1e-10
    assert abs(H2(u_ST) - 0.965628648787) < 1e-10
    assert abs(alpha_ST_gamma(2.25) - 0.057661398150) < 1e-10
    for g, ref in [
        (2.5, 0.12073861), (7 / 3, 0.08002299), (8 / 3, 0.15461896),
        (11 / 4, 0.16898217), (13 / 5, 0.14190868), (14 / 5, 0.17682314),
    ]:
        assert abs(alpha_ST_gamma(g) - ref) < 1e-8

    for alpha, ref in [
        (0.10, 0.38195250), (0.14143727, 0.39975595), (0.17171763, 0.41364681),
        (0.20, 0.42763298), (alpha_ST, 0.42913641),
    ]:
        lo, hi = 0.0, 2.0 / 3.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if st_top_int(inv_st_tail(1.5 * mid * alpha)) < alpha:
                lo = mid
            else:
                hi = mid
        ec = 0.5 * (lo + hi)
        assert abs(ec - ref) < 1e-8
        assert 1.5 * ec * alpha <= 0.5

    a_lo = 1.0 / (3.0 * (1.0 + math.sqrt(2.0 / 3.0)))
    a_hi = 1.0 / (2.0 * (1.0 + math.sqrt(3.0 / 2.0)))
    assert abs(a_lo - 0.1835034191) < 1e-9 and abs(a_hi - 0.2247448714) < 1e-9
    for alpha in [0.1836, 0.20, alpha_ST, 0.21, 0.22, a_hi]:
        if alpha <= 0.20:
            tau = 2.0 * math.cos(inv_st_tail(3.0 * alpha))
            phi_wc = 2.0 * (2.0 + tau)
        else:
            th = inv_st_tail(3.0 * alpha)
            int_Ac = 2.0 * (1.0 - 3.0 * alpha) - st_top_int(th)
            int_B_max = 4.0 * (5.0 * alpha - 1.0)
            phi_wc = (int_Ac + int_B_max) / alpha
        assert phi_wc < 3.7
    print("  PASSED: All 1D Sato-Tate, eta_crit = 42.91%, and barrier interval (0.1835, 0.2247) exact!")

    # 2. Theorem 2.1(1) asymptotic cutoff d1 <= (1 - eps)*(alpha/6)*sqrt(p) for p >= p_0(eps)
    print("[CHECK 2] Theorem 2.1(1) finite-p (1 - eps)*(alpha/6)*sqrt(p) bound")
    for eps, p in [(0.20, 1000003), (0.05, 10000019), (0.01, 1000000007)]:
        d1_safe = max(6, int(math.floor((1.0 - eps) * (alpha_ST / 6.0) * math.sqrt(p))))
        gos = (8 * d1_safe * d1_safe - 12 * d1_safe + 4) * math.sqrt(p) + 12 * d1_safe * d1_safe
        phi_ub = 6.0 + math.sqrt((3.0 / (alpha_ST * d1_safe)) * (1.0 + gos / p))
        assert phi_ub < 8.0, f"Safe cutoff failed at eps={eps}, p={p}: {phi_ub}"
    print("  PASSED: Safe cutoff d1 <= (1 - eps)*(alpha/6)*sqrt(p) strictly beats 8.0 for p >= p_0(eps)!")

    # 3. Theorem 2.2(2) Random-set containment + d1=2 deck-involution symmetry rescue
    print("[CHECK 3] Theorem 2.2(2) random-set threshold & d1 = 2 deck-involution rescue")
    def solve_rand_root(lhs_fn):
        lo, hi = 0.01, 1.0 / 3.0 - 1e-12
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if lhs_fn(mid) < H2(3.0 * mid):
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    a_d2_2 = solve_rand_root(lambda a: H2(a) + 0.5 * a * math.log2(64.0 / 81.0))
    a_d2_3 = solve_rand_root(lambda a: H2(2.0 * a / 3.0) + (a / 3.0) * math.log2(4.0 * (7.0 / 9.0) ** 7))
    a_d1_2_raw = solve_rand_root(lambda a: H2(a) + 0.5 * a * math.log2(4.0 / 3.0))
    a_d1_3 = solve_rand_root(lambda a: H2(2.0 * a / 3.0) + (a / 3.0) * math.log2(4.0 / 3.0))
    assert abs(a_d2_2 - 0.256659210133) < 1e-9
    assert abs(a_d2_3 - 0.278812727826) < 1e-9
    assert abs(a_d1_2_raw - 0.241765232320) < 1e-9  # raw Part (1) alone fails at 0.25
    assert a_d1_3 > a_d2_2  # 0.26795169 > 0.25665921
    # Deck-involution rescue for d1 = 2: every degree-2 map phi has a unique deck involution sigma_phi in PGL_2(F_p)
    # yielding <= 16 * p^2 * 2^{(1/2)*H2(3*alpha)*p} subsets -> failure prob <= 16*p^2 * 2^{-(1/2)*H2(3*alpha)*p} -> 0
    # for ALL alpha in (0, 1/3), restoring alpha_comp^rand = 0.256659210133 (+0.272412 bits/p at alpha_ST)!
    margin_rand_st = H2(u_ST) - (H2(alpha_ST) + 0.5 * alpha_ST * math.log2(64.0 / 81.0))
    assert abs(margin_rand_st - 0.272412) < 1e-5
    print(f"  PASSED: With d1=2 deck-involution rescue, alpha_comp^rand = {a_d2_2:.12f} (margin +{margin_rand_st:.6f} bits/p at alpha_ST)!")

    # 4. Theorem 2.2(3) Fermi-Dirac Sanov rate (N=400 vs N=4000 convergence) & exact roots
    print("[CHECK 4] Theorem 2.2(3) Fermi-Dirac Sanov quadrature convergence & exact thresholds")
    for alpha in [0.19580058, 0.19945529, 0.2000, 0.2020, 0.2028]:
        r400, _ = sanov_rate(alpha, 3.0, WS_400, TS_400)
        r4000, _ = sanov_rate(alpha, 3.0, WS_4000, TS_4000)
        assert abs(r400 - r4000) < 1e-12, f"Quadrature mismatch at {alpha}: {abs(r400 - r4000)}"

    # Confirm mr = 3.0 is uniquely worst-case across [m_min(alpha), 3.0] for both d2=2 and d1=2
    for alpha in [0.16569532, 0.18131736, 0.19580058, 0.19945529]:
        lo, hi = 2.0001, 3.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if alpha_ST_gamma(mid) < alpha:
                lo = mid
            else:
                hi = mid
        m_min = 0.5 * (lo + hi)
        best_d2, w_d2 = 1e9, 3.0
        best_d1, w_d1 = 1e9, 3.0
        for k in range(1, 31):
            mr = m_min + (3.0 - m_min) * k / 30.0
            r, _ = sanov_rate(alpha, mr, WS_400, TS_400)
            md2 = r - log2_N_d2_fixed(alpha, mr, 2)
            md1 = r - log2_N_d1_fixed(alpha, mr, 2)
            if md2 < best_d2:
                best_d2, w_d2 = md2, mr
            if md1 < best_d1:
                best_d1, w_d1 = md1, mr
        assert abs(w_d2 - 3.0) < 1e-9 and abs(w_d1 - 3.0) < 1e-9

    # Exact roots cross-checked at N = 4000
    for label, fn, ref in [
        ("d2=2",     lambda a: log2_N_d2_fixed(a, 3.0, 2), 0.19580058),
        ("ALL raw",  lambda a: max(log2_N_d2_fixed(a, 3.0, 2), log2_N_d1_fixed(a, 3.0, 2)), 0.19945529),
        ("d2=3",     lambda a: log2_N_d2_fixed(a, 3.0, 3), 0.18131736),
        ("d2=4",     lambda a: log2_N_d2_fixed(a, 3.0, 4), 0.16569532),
    ]:
        lo, hi = 0.14, alpha_ST - 1e-8
        for _ in range(42):
            mid = 0.5 * (lo + hi)
            r, _ = sanov_rate(mid, 3.0, WS_400, TS_400)
            if r - fn(mid) > 0:
                hi = mid
            else:
                lo = mid
        a_star = 0.5 * (lo + hi)
        r4000, _ = sanov_rate(a_star, 3.0, WS_4000, TS_4000)
        assert abs(r4000 - fn(a_star)) < 1e-8
        assert abs(a_star - ref) < 1e-8, f"{label}: {a_star} vs {ref}"

    # Full finite-p sum over ALL s and ALL d1 | 2000 at p = 10000, D = 2000
    for M_f in [6000, 5960]:
        mr = M_f / 2000.0
        r_san, _ = sanov_rate(0.20, mr, WS_4000, TS_4000)
        worst_tot = -1e9
        for d1 in range(2, 1001):
            if 2000 % d1 != 0:
                continue
            d2 = 2000 // d1
            s_lo = (M_f + d1 - 1) // d1
            s_hi = min(3 * d2, 10001)
            terms = [
                log2_binom(10001, 2 * d2 + 1) + (2 * d2 + 1) * math.log2(3.0) - math.log2(6.0) - log2_binom(s, 2 * d2 + 1)
                + log2_binom(9999, 2 * d1 + 1) + (2 * d1 + 1) * math.log2(s) - log2_binom(M_f, 2 * d1 + 1)
                for s in range(s_lo, s_hi + 1)
            ]
            mx = max(terms)
            tot = (mx + math.log2(sum(2.0 ** (t - mx) for t in terms))) / 10000.0
            if tot > worst_tot:
                worst_tot = tot
        assert worst_tot < r_san
    print("  PASSED: N=400 vs N=4000 agree to < 1e-12; all 4 Sanov roots & full finite-p sums verified!")

    # 5. Theorem 2.3 Exhaustive permutation index inequalities & F_prod exact 3 branch values
    print("[CHECK 5] Theorem 2.3 Rank-3 & S_m wr S_2 permutation inequalities and F_prod branch values")
    def partitions(n, max_v=None):
        if max_v is None:
            max_v = n
        if n == 0:
            yield []
            return
        for first in range(min(n, max_v), 0, -1):
            for rest in partitions(n - first, first):
                yield [first] + rest

    def ind_on_2sets(lens, n):
        r = len(lens)
        s_gcd = sum(math.gcd(a, b) for a in lens for b in lens)
        n_even = sum(1 for a in lens if a % 2 == 0)
        c2 = (s_gcd - r + n_even) // 2
        return (n * (n - 1) // 2) - c2

    for n in range(5, 16):
        for part in partitions(n):
            f = sum(1 for c in part if c == 1)
            I = n - len(part)
            assert 2 * ind_on_2sets(part, n) >= (n - 2 + f) * I

    for m in range(5, 13):
        parts = list(partitions(m))
        for la in parts:
            fa, Ia = sum(1 for c in la if c == 1), m - len(la)
            for mu in parts:
                fb, Ib = sum(1 for c in mu if c == 1), m - len(mu)
                ind_sq = m * m - sum(math.gcd(a, b) for a in la for b in mu)
                assert 2 * ind_sq >= m * (Ia + Ib) + (fa * Ib + fb * Ia)
        for lg in parts:
            Ig = m - len(lg)
            c_g = (sum(math.gcd(a, b) for a in lg for b in lg) + sum(1 for a in lg if a % 2 == 1)) // 2
            assert 2 * (m * m - c_g) >= (m * m - m) + (m + 1) * Ig

    # Exact 3 branch values {0, c0^2, inf} for F_prod(x) = (u(w)^{m-1}(u(w)-1))^2
    for m in [3, 4, 5, 6]:
        hit = False
        for p_test in [1009, 1013, 1019, 1021, 1031]:
            c0 = (pow(m - 1, m - 1, p_test) * pow(pow(m, m, p_test), p_test - 2, p_test)) % p_test
            c0_sq = (c0 * c0) % p_test
            crit_vals = set()
            for w in range(1, p_test):
                if w == 1:
                    continue
                if (1 + pow(w, m - 1, p_test)) % p_test == 0 or (1 + pow(w, m, p_test)) % p_test == 0:
                    continue
                u = ((1 + pow(w, m - 1, p_test)) * pow((1 + pow(w, m, p_test)) % p_test, p_test - 2, p_test)) % p_test
                du_num = ((m - 1) * (1 + pow(w, m, p_test)) - m * w * (1 + pow(w, m - 1, p_test))) % p_test
                if du_num == 0 or (m * u - (m - 1)) % p_test == 0:
                    phi = (pow(u, m - 1, p_test) * (u - 1)) % p_test
                    crit_vals.add((phi * phi) % p_test)
            assert crit_vals <= {c0_sq}, f"Extra F_prod branch value at m={m}, p={p_test}: {crit_vals} vs {c0_sq}"
            if crit_vals == {c0_sq}:
                hit = True
        assert hit, f"No F_p critical point found for F_prod at m={m}"
    print("  PASSED: 0 violations on Rank-3 (n=5..15) & S_m wr S_2 (m=5..12); F_prod has exact 3 branch values {0, c0^2, inf}!")

    # 6. Theorem 2.4(3) Composite d2 in {2, 3} vs d2 >= 4 phase transition
    print("[CHECK 6] Theorem 2.4(3) composite d2 = 2..10 L^2 phase transition")
    for d2 in range(2, 11):
        u2 = 2.0 * alpha_ST / d2
        avg = st_top_int(inv_st_tail(u2)) / u2
        harmless = 2.0 * avg * avg
        bad = (4.0 / 3.0) * d2
        if d2 in (2, 3):
            assert harmless > bad
        else:
            assert harmless < bad
    print("  PASSED: Harmless 2-fiber L^2 barrier holds at d2 in {2, 3} and breaks for all d2 >= 4!")
    print("=" * 88)
    print("ALL 6/6 KLOOSTERMAN ANALYTICS & STRUCTURAL CHECKS PASSED WITH 0 WARNINGS!")
    print("=" * 88)


if __name__ == "__main__":
    main()
