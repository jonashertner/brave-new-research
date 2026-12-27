#!/usr/bin/env python3
r"""
Exact KoalaBear Characteristic-p Range Audit for Hasse-Derivative Quotient-Jet Interpolation (python3 -W error):
  Exact KoalaBear 72.00b Quotient-Jet Interpolation Parameter Audit comparing:
    - Prior char-p ordinary-derivative wall: S * A < p = 2,130,706,433 (restricts S <= 12,003)
    - Lifted Hasse-F_{p^6} constraints:
        (C1) Smooth Hasse prolongation:  S + d <= p   (allows S up to 2.131e9 - 4!)
        (C2) Non-degenerate Y-resultant: deg_Y(Res_{Y_d}(H_1, H_2)) <= e_d*D_2 + floor(w_2/d)*(b - e_d) < p
             (prevents inseparable Y_{d-1}^p collapse during downstream order-(d-1) prolongation)
        (C3) Extension-field base point: deg_X(disc_X(Res)) << p^6 = 9.357e55
        (C4) Codeword prolongation:      K + d - 2 <= 146,164 < p (holds universally!)
  Uses exact Python Fraction integer arithmetic (eliminating float64 cancellation in D^{d+1}-(D-b)^{d+1})
  and the exact quotient-shell integral of (S*A - deg(e)*K) over Box_d(D_2, tau*D_2) \ Box_d(D_2-b, tau*(D_2-b)),
  whose asymptotic shell mean degree is alpha_bar_shell(d, tau) = ((d + 2)/(d + 1)) * alpha_bar_d(tau).
  Also verifies Frobenius A(X^p) exclusion (S*A < p*N).
"""
import math
from fractions import Fraction

N = 262144
K_MAX = 146162
P_KB = 2130706433
A72 = 177505
P6 = P_KB ** 6


def exact_V_d(d, tau_f):
    """Exact polytope volume V_d(tau) = tau^d/(d!)^2 - H_d * tau^{d+1}/(d!(d+1)!)."""
    H_d = sum(Fraction(1, k) for k in range(1, d + 1))
    fd = math.factorial(d)
    fd1 = math.factorial(d + 1)
    return (tau_f ** d) / (fd * fd) - H_d * (tau_f ** (d + 1)) / (fd * fd1)


def exact_alpha_bar(d, tau_f):
    """Exact bulk mean normalized degree E[sum x_k] over Box_d(1, tau) (tau <= 1)."""
    H_d = sum(Fraction(1, k) for k in range(1, d + 1))
    H_d2 = sum(Fraction(1, k * k) for k in range(1, d + 1))
    fd = math.factorial(d)
    fd2 = math.factorial(d + 2)
    int_1 = (tau_f ** d) / (fd * fd)
    int_s2 = (tau_f ** (d + 2)) * (H_d * H_d + H_d2) / (fd * fd2)
    return Fraction(1, 2) * (int_1 - int_s2) / exact_V_d(d, tau_f)


def solve_min_D2_exact_shell(d, b, e_d, kappa_eff, tau_f=Fraction(1, 2), sigma_f=Fraction(92, 100)):
    """Exact Fraction binary search for minimal D_2 using exact quotient-shell integral."""
    V_d = exact_V_d(d, tau_f)
    M_d = V_d * exact_alpha_bar(d, tau_f)
    fd = math.factorial(d)

    def ok(D):
        S = max(1, round(sigma_f * D))
        w2 = max(1, round(tau_f * D))
        vol_full = V_d * (D ** (d + 1))
        deg_full = M_d * (D ** (d + 2))
        if D < b:
            vol_q, deg_q = vol_full, deg_full
        else:
            vol_q = vol_full - V_d * ((D - b) ** (d + 1))
            deg_q = deg_full - M_d * ((D - b) ** (d + 2))
        unk = vol_q * (S * A72) - deg_q * K_MAX
        rk_ub = Fraction(e_d * (kappa_eff ** (d - 1)) * ((S + w2) ** d - w2 ** d), fd)
        return unk > N * rk_ub

    hi = 2
    while hi < 10**14 and not ok(hi):
        hi *= 2
    assert hi < 10**14, f"Exceeded search cap for d={d}, b={b}"
    lo = hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid + 1
    S_fin = max(1, round(sigma_f * lo))
    return lo, S_fin


cases = [
    ("Row 10: d'=2 lin-Y'' (b=2000, e2=1)",       2, 2000, 1, 2 * 2000),
    ("Row 11: d'=2 NL e2=2 (b=2000, e2=2)",       2, 2000, 2, 2 * 2000),
    ("Row 12: d'=3 u=3,4 b-indep (b=2000, e3=1)", 3, 2000, 1, 2),
    ("Row 12: d'=3 u=5 lin (b=20, e3=1)",         3,   20, 1, 2 * 20),
    ("Row 12: d'=3 u=5 lin (b=200, e3=1)",        3,  200, 1, 2 * 200),
    ("Row 12: d'=3 u=5 lin (b=2000, e3=1)",       3, 2000, 1, 2 * 2000),
    ("Row 12: d'=3 NL e3=2 (b=100, e3=2)",        3,  100, 2, 2 * 100),
    ("Row 12: d'=3 NL e3=2 (b=2000, e3=2)",       3, 2000, 2, 2 * 2000),
    ("Row 13: d=4 v=4,5 b-indep (b=2000, e4=1)",  4, 2000, 1, 2),
    ("Row 13: d=4 NL e4=2 (b=10, e4=2)",          4,   10, 2, 2 * 10),
    ("Row 13: d=4 NL e4=2 (b=50, e4=2)",          4,   50, 2, 2 * 50),
    ("Row 13: d=4 NL e4=2 (b=200, e4=2)",         4,  200, 2, 2 * 200),
    ("Row 13: d=4 NL e4=2 (b=2000, e4=2)",        4, 2000, 2, 2 * 2000),
]

tau = Fraction(1, 2)
print("=" * 150)
print("KOALABEAR 72.00b QUOTIENT-JET RANGE AUDIT (EXACT FRACTION QUOTIENT-SHELL INTEGRAL & EXACT SYLVESTER BOUND)")
print(f"  p = {P_KB:,d} | p^6 = {P6:.3e} | N = {N:,d} | A72 = {A72:,d} | K_MAX = {K_MAX:,d} | p*N = {P_KB*N:.3e}")
for d in [1, 2, 3, 4]:
    vd = exact_V_d(d, tau)
    ab = exact_alpha_bar(d, tau)
    sh = ab * Fraction(d + 2, d + 1)
    print(f"  d={d}: V_d(1/2) = {vd} | bulk alpha_bar = {float(ab):.5f} ({ab}) | shell alpha_bar = {float(sh):.5f} ({sh})")
print("=" * 150)
print(f"{'Stratum':44s} | {'min D2':>15s} | {'S':>15s} | {'S*A<p?':>6s} | {'S+d<=p?':>7s} | {'deg_Y(R)':>18s} | {'<p?':>4s} | {'S*A<pN?':>7s}")
print("-" * 150)
for lbl, d, b, ed, kap in cases:
    D2, S = solve_min_D2_exact_shell(d, b, ed, kap)
    w2 = max(1, round(tau * D2))
    old_ok = (S * A72 < P_KB)
    c1_ok = (S + d <= P_KB)
    # Exact weighted-homogeneous Sylvester resultant total Y-degree: e_d * D_2 + floor(w_2 / d) * (b - e_d)
    degY_R = ed * D2 + (w2 // d) * (b - ed)
    c2_ok = (degY_R < P_KB)
    frob_ok = (S * A72 < P_KB * N)
    print(f"{lbl:44s} | {D2:15,d} | {S:15,d} | {('YES' if old_ok else 'NO'):>6s} | {('YES' if c1_ok else 'NO'):>7s} | {degY_R:18,d} | {('YES' if c2_ok else 'NO'):>4s} | {('YES' if frob_ok else 'NO'):>7s}")
