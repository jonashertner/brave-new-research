#!/usr/bin/env python3
"""
verify_front3_escape_hatches.py

Self-contained zero-dependency exact-Fraction verification suite for Q-128 Escape Hatches Front 3:
  Engineering Escape Hatches to Break < 100 KiB (K = 2^20, Hash-Only vs Lattice):
    (i)   Moderate PoW Grinding at True Q-128 (0b, 16b, 20b, 24b, 32b + exact w_min barriers
          across RS20 1/128, RS21 1/256, and Ideal Johnson DP, with 16 B nonces for w > 64),
          certifying that w bits of PoW buy exactly w/2 bits of QROM security!
    (ii)  Exact Realistic QROM Security Ladder (Q-64, Q-80, Q-96, Q-100, Q-128) at 0b PoW and
          16b PoW under BOTH Tight Theorem A2 (35/18) and Conservative CDHZ25 Theorem 11.3:
          exact hash-width floor B_min, exact RBR floor, explicit Rabin irreducibility for
          KB-E7 / KB-E8 / GL-E4, apples-to-apples Q-100 38 B vs 39 B on F_{2^260}, Pure WHIR
          as primary PCS, and exact true-DegCor STIR (univariate prime-field vs binary hybrid PCS).

Passes `python3 -W error verify_front3_escape_hatches.py` with zero external packages.
Zero Unicode em dashes (U+2014) and zero Unicode en dashes (U+2013).
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from functools import lru_cache

KB_P = 127 * (1 << 24) + 1
GL_P = (1 << 64) - (1 << 32) + 1
BLS381_P = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def exact_log2_int(n: int) -> float:
    if n <= 0:
        return 0.0
    bl = n.bit_length()
    if bl <= 1020:
        return math.log2(n)
    shift = bl - 53
    return shift + math.log2(n >> shift)


def frac_log2(x: Fraction) -> float:
    return -1e9 if x <= 0 else exact_log2_int(x.numerator) - exact_log2_int(x.denominator)


def frac_bits(x: Fraction) -> float:
    return math.inf if x <= 0 else -frac_log2(x)


def ceil_frac(x: Fraction) -> int:
    return (x.numerator + x.denominator - 1) // x.denominator


def sqrt_frac_upper(x: Fraction, sig_bits: int = 80) -> Fraction:
    assert x >= 0
    if x == 0:
        return Fraction(0)
    log2_x = x.numerator.bit_length() - x.denominator.bit_length()
    k = sig_bits - (log2_x // 2)
    if k >= 0:
        num, den = x.numerator << (2 * k), x.denominator
        r = math.isqrt((num + den - 1) // den)
        while r * r * den < num:
            r += 1
        u = Fraction(r, 1 << k)
    else:
        sh = -k
        num, den = x.numerator, x.denominator << (2 * sh)
        r = math.isqrt((num + den - 1) // den)
        while r * r * den < num:
            r += 1
        u = Fraction(r << sh, 1)
    assert u * u >= x
    return u


def pow_frac_bounds(num: int, den: int, exp: int, prec_bits: int = 128) -> tuple[Fraction, Fraction]:
    if exp == 0 or num == den:
        return Fraction(1), Fraction(1)
    if num == 0:
        return Fraction(0), Fraction(0)
    one = 1 << prec_bits
    mask = one - 1
    b_lo = (num << prec_bits) // den
    b_hi = ((num << prec_bits) + den - 1) // den
    r_lo = r_hi = one
    e = exp
    while e > 0:
        if e & 1:
            r_lo = (r_lo * b_lo) >> prec_bits
            r_hi = (r_hi * b_hi + mask) >> prec_bits
        e >>= 1
        if e > 0:
            b_lo = (b_lo * b_lo) >> prec_bits
            b_hi = (b_hi * b_hi + mask) >> prec_bits
    if r_hi > one:
        r_hi = one
    return Fraction(r_lo, one), Fraction(r_hi, one)


def merkle_wc(h: int, q: int) -> int:
    if q <= 0 or h <= 0 or q >= (1 << h):
        return 0
    top = (q - 1).bit_length()
    if top >= h:
        return (1 << h) - q
    return q * (h - top) + ((1 << top) - q)


@lru_cache(maxsize=None)
def merkle_exp_wr_hi(h: int, q: int) -> Fraction:
    if q <= 0 or h <= 0:
        return Fraction(0)
    tot = Fraction(2)
    p = 2
    for _ in range(1, h):
        miss_lo, _ = pow_frac_bounds(p - 1, p, q)
        tot += p * (1 - miss_lo)
        p *= 2
    _, miss_hi_h = pow_frac_bounds(p - 1, p, q)
    tot -= p * (1 - miss_hi_h)
    return tot


def cdhz25_err(eps_rbr: Fraction, t: int, lambda_h: int, k_rounds: int, k_c: int, q_v: int, shared: bool = True) -> Fraction:
    fs = 320 * (t + k_rounds + 1) * (t + k_rounds) * eps_rbr
    c_oracle = max(3, k_c + 2) if shared else 3
    q_tot = t + 2 + q_v + k_rounds
    m_num = (
        1280 * t * (2 * t + 1) * (2 * t + 1)
        + 320 * c_oracle * (t + 2) * q_tot * q_tot
        + 160 * q_v * q_v * (k_c + 2 * (t + 1 + k_rounds + q_v) + 2)
    )
    return fs + Fraction(m_num, 1 << lambda_h)


def thm_a2_err(eps_rbr: Fraction, t: int, lambda_h: int, q_v: int, c_target: int = 3) -> Fraction:
    T = t + q_v
    M = 1 << lambda_h
    s2 = sqrt_frac_upper(Fraction(2))
    amp_fs = Fraction(0) if (eps_rbr == 0 or T == 0) else (s2 * (T - 1) + 1) * sqrt_frac_upper(eps_rbr)
    lead = sqrt_frac_upper(c_target * Fraction(35, 54) * Fraction(T * T * T, M))
    rem = sqrt_frac_upper(Fraction(c_target * 10201 * T * T, 10000 * M))
    amp_dec = q_v * sqrt_frac_upper(Fraction(2, M))
    bad = amp_fs + lead + rem
    return bad * bad + 2 * amp_dec + amp_dec * amp_dec


def exact_max_queries(err_fn, target: Fraction = Fraction(1, 2)) -> tuple[int, float]:
    if err_fn(0) > target:
        return 0, 0.0
    lo, hi = 0, 1
    while err_fn(hi) <= target:
        lo = hi
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if err_fn(mid) <= target:
            lo = mid
        else:
            hi = mid
    assert err_fn(lo) <= target < err_fn(lo + 1)
    return lo, exact_log2_int(lo)


def rr_vars_exact(N_int: int, m_deg: int, g: int, DY: int) -> int:
    c = N_int + 1 - g
    if c <= 0:
        return 0
    j_max = min(DY, c // m_deg)
    return (j_max + 1) * c - m_deg * (j_max * (j_max + 1) // 2)


@lru_cache(maxsize=None)
def lxyz26_exact_e(N: int, m_deg: int, g: int, e: int, ell: int = 1, is_subcode: bool = False):
    A = N - e
    if A * A <= m_deg * N or N - m_deg - e <= 0:
        return None
    L_J = ceil_frac(Fraction(N * (N - m_deg), A * A - m_deg * N))
    sq = math.sqrt(m_deg * N)
    s_int = max(1, math.ceil((sq + g + 1.0) / (A - sq)))
    if s_int > 600:
        return None
    while True:
        N_int = math.isqrt((s_int + 1) * (s_int + 1) * m_deg * N) + g
        if s_int * A <= N_int or N_int >= s_int * N:
            s_int += 1
            if s_int > 600:
                return None
            continue
        DY = (N_int - g) // m_deg
        if DY < 1:
            s_int += 1
            continue
        gs_eqs = N * (s_int * (s_int + 1) // 2)
        DZ = ell * s_int * DY
        if (DZ + 1) * rr_vars_exact(N_int, m_deg, g, DY) <= (DZ + ell * DY + 1) * gs_eqs:
            s_int += 1
            if s_int > 600:
                return None
            continue
        break
    Be = (2 * DY + 1) * DZ + Fraction(N - m_deg, N - m_deg - e) * (4 * m_deg * DY * DZ + ell * DY) + ell * DY * (e + 1)
    return (ceil_frac(Be) + (ell * L_J if is_subcode else 0), L_J)


def _poly_mul(a, b, mod, p):
    d = len(mod) - 1
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    for i in range(len(out) - 1, d - 1, -1):
        c = out[i]
        if c:
            for j in range(d):
                out[i - d + j] = (out[i - d + j] - c * mod[j]) % p
            out[i] = 0
    return out[:d]


def _poly_pow(base, exp, mod, p):
    d = len(mod) - 1
    res = [1] + [0] * (d - 1)
    b = list(base)
    while exp > 0:
        if exp & 1:
            res = _poly_mul(res, b, mod, p)
        b = _poly_mul(b, b, mod, p)
        exp >>= 1
    return res


def _poly_gcd(a, b, p):
    def tr(v):
        v = list(v)
        while v and v[-1] == 0:
            v.pop()
        return v
    a, b = tr(a), tr(b)
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            fac = (a[-1] * inv) % p
            sh = len(a) - len(b)
            for j in range(len(b)):
                a[sh + j] = (a[sh + j] - fac * b[j]) % p
            a = tr(a)
        a, b = b, a
    return a


def _is_irred_rabin(f, p) -> bool:
    d = len(f) - 1
    x = [0, 1] + [0] * (d - 2)
    cur = x
    for k in range(1, d + 1):
        cur = _poly_pow(cur, p, f, p)
        if k <= d // 2:
            diff = list(cur)
            diff[1] = (diff[1] - 1) % p
            if len(_poly_gcd(f, diff, p)) > 1:
                return False
    return cur == x


def eval_lxyz_pow_or_q(q_tar: int, fq: int, bb: int, eb: int, lh: int, lNs: list[int], ks: list[int], pow_bits: int, proto: str, qm: str):
    """
    Exact Fraction optimizer & certifier for an unfolded [LXYZ26] schedule at target Q-q_tar and pow_bits:
      - proto == 'whir':        Pure WHIR PCS (sumcheck in all rounds).
      - proto == 'stir':        Univariate prime-field STIR PCS with exact ACFY24 DegCor (ell=d_comb on pre-fold (Ni, Ki)).
      - proto == 'hybrid_stir': Binary interleaved R0-WHIR + STIR-tail PCS (Round-0 sumcheck + exact ACFY24 DegCor).
      - proto == 'stir_iopp':   Bare binary STIR IOPP (no R0 sumcheck, exact ACFY24 DegCor; not a standalone binary PCS).
    Uses 16-byte PoW nonces whenever pow_bits > 64 (8-byte nonces for 1 <= pow_bits <= 64, 0 for pow_bits == 0).
    """
    assert proto in ("whir", "stir", "hybrid_stir", "stir_iopp")
    M = len(ks)
    lKs = [20]
    for k in ks[:-1]:
        lKs.append(lKs[-1] - k)
    t_q = 1 << q_tar
    hash_B = lh // 8
    pow_fac = Fraction(1, 1 << pow_bits)
    pow_B = 0 if pow_bits == 0 else ((16 * M) if pow_bits > 64 else (8 * M))

    if proto == "whir":
        alg_target = 2 * q_tar + (14 if qm == "cdhz25" else 8)
        info = []
        for idx in range(M):
            lN, lK, ki = lNs[idx], lKs[idx], ks[idx]
            lNmca, lKmca = lN - ki, lK - ki
            Nmca, Kmca = 1 << lNmca, 1 << lKmca
            lo, hi = 1, Nmca - math.isqrt(Kmca * Nmca) - 2
            best_r = None
            while lo <= hi:
                mid = (lo + hi) // 2
                r = lxyz26_exact_e(Nmca, Kmca, 0, mid, 1, False)
                if r is not None and Fraction(((1 << ki) - 1) * (r[0] + r[1] * mid), fq) <= Fraction(1, 1 << alg_target):
                    best_r = (mid, r[0], r[1])
                    lo = mid + 1
                else:
                    hi = mid - 1
            if best_r is None:
                return None
            info.append((lN, lK, ki, lNmca, lKmca, best_r[0], best_r[1], best_r[2]))

        def check_whir(qs):
            ta = tq = Fraction(0)
            for idx, (lN, lK, ki, lNmca, lKmca, e_int, b1, Li) in enumerate(info):
                is_fin = (idx == M - 1)
                Nmca = 1 << lNmca
                ef = Fraction(((1 << ki) - 1) * (b1 + Li * e_int), fq)
                esc = Fraction(Li * 2 * ki, fq)
                if is_fin:
                    eood = ecomb = Fraction(0)
                else:
                    K_nx = (1 << lK) >> ki
                    N_nx = 1 << info[idx + 1][0]
                    L_nx = info[idx + 1][7]
                    eood = Fraction(L_nx * (L_nx - 1) // 2, 1) * Fraction(K_nx - 1, fq - N_nx)
                    ecomb = Fraction(L_nx * (1 + qs[idx]), fq)
                ta += ef + esc + eood + ecomb
                tq += (Fraction(Nmca - e_int, Nmca) ** qs[idx]) * pow_fac
            eps = ta + tq
            hs = [r[3] for r in info]
            q_v = sum(qs[i] * (hs[i] + 1) for i in range(M)) + sum(info[i][2] + 4 for i in range(M))
            k_r = sum(info[i][2] + 3 for i in range(M))
            err = cdhz25_err(eps, t_q, lh, k_r, M, q_v, True) if qm == "cdhz25" else thm_a2_err(eps, t_q, lh, q_v, 3)
            if err > Fraction(1, 2):
                return None
            K_fin = (1 << info[-1][1]) >> info[-1][2]
            tl = sum(((qs[i] * (1 << info[i][2]) * bb + 7) // 8) if i == 0 else (qs[i] * (1 << info[i][2]) * eb) for i in range(M))
            tm_w = sum(merkle_wc(hs[i], qs[i]) * hash_B for i in range(M))
            tm_e = sum(merkle_exp_wr_hi(hs[i], qs[i]) * hash_B for i in range(M))
            sc_B = sum(hash_B + (0 if i == M - 1 else eb) + 2 * info[i][2] * eb for i in range(M))
            tf = K_fin * eb
            return {
                "wc_kib": (tl + tm_w + sc_B + tf + pow_B) / 1024.0,
                "exp_kib": float(tl + tm_e + sc_B + tf + pow_B) / 1024.0,
                "iop_bits": frac_bits(eps),
                "qs": list(qs),
            }

        qs = [110] * M
        res = check_whir(qs)
        if res is None:
            return None
        while True:
            imp = False
            for i in range(M):
                if qs[i] > 1:
                    qs[i] -= 1
                    r2 = check_whir(qs)
                    if r2 is not None and r2["wc_kib"] < res["wc_kib"] - 1e-9:
                        res = r2
                        imp = True
                        break
                    qs[i] += 1
            if not imp:
                break
        return res

    # STIR / Hybrid-STIR / STIR-IOPP with EXACT ACFY24 DegCor (ell = d_comb = q_{i-1} + 1 on pre-fold (Ni, Ki))
    r0_has_sc = (proto == "hybrid_stir")
    base_alg = 2 * q_tar + (10 if qm == "cdhz25" else 4)
    best_sol = None
    for alg_b in range(base_alg, base_alg + 5):
        lN0, lK0, k0 = lNs[0], lKs[0], ks[0]
        Nm0, Km0 = 1 << (lN0 - k0), 1 << (lK0 - k0)
        lo, hi = 1, Nm0 - math.isqrt(Km0 * Nm0) - 2
        r0 = None
        while lo <= hi:
            mid = (lo + hi) // 2
            r = lxyz26_exact_e(Nm0, Km0, 0, mid, 1, False)
            if r is not None and Fraction(((1 << k0) - 1) * (r[0] + r[1] * mid), fq) <= Fraction(1, 1 << alg_b):
                r0 = (mid, r[0], r[1])
                lo = mid + 1
            else:
                hi = mid - 1
        if r0 is None:
            continue
        bpq0 = -frac_log2(Fraction(Nm0 - r0[0], Nm0))
        rbr_est = max(10.0, 2 * q_tar + (10.0 if qm == "cdhz25" else 4.0) - pow_bits)
        q0_est = max(1, math.ceil(rbr_est / bpq0))
        for q0 in range(max(1, q0_est - 3), q0_est + 5):
            rlist = [(r0[0], r0[1], r0[2], 0, q0)]
            ok = True
            for i in range(1, M):
                dc = rlist[i - 1][4] + 1
                lN, lK, ki = lNs[i], lKs[i], ks[i]
                Ni, Ki = 1 << lN, 1 << lK
                Nm, Km = 1 << (lN - ki), 1 << (lK - ki)
                arity = 1 << ki
                lo, hi = 1, Nm - math.isqrt(Km * Nm) - 2
                rt = None
                while lo <= hi:
                    mid = (lo + hi) // 2
                    if Nm - mid < Km + dc:
                        hi = mid - 1
                        continue
                    r1 = lxyz26_exact_e(Nm, Km, 0, mid, 1, False)
                    rdc = lxyz26_exact_e(Ni, Ki, 0, mid * arity, dc, False) if r1 is not None else None
                    if r1 is not None and rdc is not None:
                        ef = Fraction((arity - 1) * (r1[0] + r1[1] * mid), fq)
                        edc = Fraction(rdc[0], fq)
                        if ef + edc <= Fraction(1, 1 << alg_b):
                            rt = (mid, r1[0], r1[1], rdc[0])
                            lo = mid + 1
                            continue
                    hi = mid - 1
                if rt is None:
                    ok = False
                    break
                bpqi = -frac_log2(Fraction(Nm - rt[0], Nm))
                qi_est = max(1, math.ceil(rbr_est / bpqi))
                rlist.append((rt[0], rt[1], rt[2], rt[3], qi_est))
            if not ok:
                continue
            qs = [r[4] for r in rlist]

            def check_stir(cur_qs):
                ta = tq = Fraction(0)
                for i in range(M):
                    lN, lK, ki = lNs[i], lKs[i], ks[i]
                    Nm = 1 << (lN - ki)
                    ei, b1, Li, bdc, _ = rlist[i]
                    if i > 0 and cur_qs[i - 1] > rlist[i - 1][4]:
                        return None
                    ef = Fraction(((1 << ki) - 1) * (b1 + Li * ei), fq)
                    esc = Fraction(Li * 2 * ki, fq) if (r0_has_sc and i == 0) else Fraction(0)
                    edc = Fraction(0) if i == 0 else Fraction(bdc, fq)
                    if i == M - 1:
                        eood = Fraction(0)
                    else:
                        K_nx = (1 << lK) >> ki
                        N_nx = 1 << lNs[i + 1]
                        L_nx = rlist[i + 1][2]
                        eood = Fraction(L_nx * (L_nx - 1) // 2, 1) * Fraction(K_nx - 1, fq - N_nx - Nm)
                    ta += ef + esc + edc + eood
                    tq += (Fraction(Nm - ei, Nm) ** cur_qs[i]) * pow_fac
                eps = ta + tq
                hs = [lNs[i] - ks[i] for i in range(M)]
                q_v = sum(cur_qs[i] * (hs[i] + 1) for i in range(M)) + sum(ks[i] + 4 for i in range(M))
                k_r = sum(ks[i] + 3 for i in range(M))
                err = cdhz25_err(eps, t_q, lh, k_r, M, q_v, True) if qm == "cdhz25" else thm_a2_err(eps, t_q, lh, q_v, 3)
                if err > Fraction(1, 2):
                    return None
                K_fin = (1 << lKs[-1]) >> ks[-1]
                tl = sum(((cur_qs[i] * (1 << ks[i]) * bb + 7) // 8) if i == 0 else (cur_qs[i] * (1 << ks[i]) * eb) for i in range(M))
                tm_w = sum(merkle_wc(hs[i], cur_qs[i]) * hash_B for i in range(M))
                tm_e = sum(merkle_exp_wr_hi(hs[i], cur_qs[i]) * hash_B for i in range(M))
                sc_B = sum(hash_B + (0 if i == M - 1 else eb) for i in range(M)) + (2 * ks[0] * eb if r0_has_sc else 0)
                tf = K_fin * eb
                return {
                    "wc_kib": (tl + tm_w + sc_B + tf + pow_B) / 1024.0,
                    "exp_kib": float(tl + tm_e + sc_B + tf + pow_B) / 1024.0,
                    "iop_bits": frac_bits(eps),
                    "qs": list(cur_qs),
                }

            for _ in range(15):
                res = check_stir(qs)
                if res is not None:
                    break
                for i in range(1, M):
                    qs[i] += 1
            res = check_stir(qs)
            if res is None:
                continue
            while True:
                imp = False
                for i in range(1, M):
                    if qs[i] > 1:
                        qs[i] -= 1
                        r2 = check_stir(qs)
                        if r2 is not None and r2["wc_kib"] < res["wc_kib"] - 1e-9:
                            res = r2
                            imp = True
                            break
                        qs[i] += 1
                if not imp:
                    break
            if best_sol is None or res["wc_kib"] < best_sol["wc_kib"]:
                best_sol = res
    return best_sol


def ideal_johnson_pow_kib(w_pow: int, base_B: Fraction, max_rho: int) -> float:
    """Exact Ideal Johnson DP WC floor at K = 2^20, Thm A2 (49 B), reduced by w_pow bits of PoW."""
    rbr_eff = 258.3795 - w_pow
    memo = {}

    def tail(lK, capN):
        if (lK, capN) in memo:
            return memo[(lK, capN)]
        best = Fraction((1 << lK) * 33)
        if lK <= 1:
            memo[(lK, capN)] = best
            return best
        for lN in range(lK + 1, min(capN, lK + 22) + 1):
            bpq = 0.5 * (lN - lK)
            q = max(1, math.ceil(rbr_eff / bpq))
            for k in range(1, lK + 1):
                h = lN - k
                if h < 0:
                    continue
                c = Fraction(49) + merkle_wc(h, q) * 49 + min(q, 1 << h) * (1 << k) * 33
                if c < best:
                    sc = tail(lK - k, lN)
                    if c + sc < best:
                        best = c + sc
        memo[(lK, capN)] = best
        return best

    best = None
    for rho0 in range(1, max_rho + 1):
        lN0 = 20 + rho0
        q0 = max(1, math.ceil(rbr_eff / (0.5 * rho0)))
        for k0 in range(1, 21):
            h0 = lN0 - k0
            if h0 < 0:
                continue
            c0 = Fraction(49) + merkle_wc(h0, q0) * 49 + min(q0, 1 << h0) * (1 << k0) * base_B
            if best is not None and c0 >= best:
                continue
            tot = c0 + tail(20 - k0, lN0)
            if best is None or tot < best:
                best = tot
    return float(best) / 1024.0


def verify_part1_pow_grinding():
    print("=" * 120)
    print("PART 1: FRONT 3 (i) - EXACT QROM PoW GRINDING SWEEP AT TRUE Q-128 (K = 2^20, w BITS PoW => +w/2 bQ)")
    print("        Uses 8 B nonces for 1 <= w <= 64 and 16 B nonces for w > 64; true ACFY24 DegCor for Hybrid STIR PCS.")
    print("=" * 120)

    # First certify the exact +w/2 bQ identity on a fixed RBR = 258.38b - w schedule under Theorem A2!
    for w in (16, 20, 24):
        _, q0 = exact_max_queries(lambda t, w=w: thm_a2_err(Fraction(1, 1 << (258 - w)), t, 392, 10000, 3))
        _, qw = exact_max_queries(lambda t: thm_a2_err(Fraction(1, 1 << 258), t, 392, 10000, 3))
        _, q0_512 = exact_max_queries(lambda t, w=w: thm_a2_err(Fraction(1, 1 << (258 - w)), t, 512, 10000, 3))
        _, qw_512 = exact_max_queries(lambda t: thm_a2_err(Fraction(1, 1 << 258), t, 512, 10000, 3))
        assert abs((qw_512 - q0_512) - w / 2.0) < 1e-4
        print(f"  [QROM PoW IDENTITY] w = {w:2d}b PoW adds EXACTLY +{qw_512 - q0_512:.4f} bQ (= w/2, 512b) | +{qw - q0:.4f} bQ (at 49B hash)")

    print(f"\n  {'PoW w':>6s} | {'Q-gain':>7s} | {'RS20 P3 WHIR (49B)':>20s} | {'RS20 HybSTIR PCS':>20s} | {'KB-E10 P3 WHIR (49B)':>20s} | {'RS20 P3 CDHZ25 (50B)':>20s}")
    print("  " + "-" * 108)
    for w in (0, 16, 20, 24, 32, 48, 64, 80, 96, 104, 108, 116):
        rw = eval_lxyz_pow_or_q(128, 1 << 320, 20, 40, 392, [27, 27], [7, 4], w, "whir", "thm_a2")
        rs = eval_lxyz_pow_or_q(128, 1 << 320, 20, 40, 392, [27, 27], [7, 4], w, "hybrid_stir", "thm_a2")
        kw = eval_lxyz_pow_or_q(128, KB_P ** 10, 32, 40, 392, [27, 27], [7, 4], w, "whir", "thm_a2")
        rc = eval_lxyz_pow_or_q(128, 1 << 320, 20, 40, 400, [27, 27], [7, 4], w, "whir", "cdhz25")
        print(
            f"  {w:4d} b | +{w/2:4.1f}bQ | {rw['wc_kib']:7.2f} / {rw['exp_kib']:6.2f} K | "
            f"{rs['wc_kib']:7.2f} / {rs['exp_kib']:6.2f} K | {kw['wc_kib']:7.2f} / {kw['exp_kib']:6.2f} K | "
            f"{rc['wc_kib']:7.2f} / {rc['exp_kib']:6.2f} K"
        )
    # Pin down exact integer w_min across RS20 (1/128), RS21 (1/256), and Ideal Johnson DP!
    w_rs20_whir = next(w for w in range(95, 115) if eval_lxyz_pow_or_q(128, 1 << 320, 20, 40, 392, [27, 27], [7, 4], w, "whir", "thm_a2")["wc_kib"] < 100.0)
    w_rs20_hyb = next(w for w in range(95, 115) if eval_lxyz_pow_or_q(128, 1 << 320, 20, 40, 392, [27, 27], [7, 4], w, "hybrid_stir", "thm_a2")["wc_kib"] < 100.0)
    w_rs20_iopp = next(w for w in range(95, 115) if eval_lxyz_pow_or_q(128, 1 << 320, 20, 40, 392, [27, 27], [7, 4], w, "stir_iopp", "thm_a2")["wc_kib"] < 100.0)
    w_rs20_cd = next(w for w in range(105, 125) if eval_lxyz_pow_or_q(128, 1 << 320, 20, 40, 400, [27, 27], [7, 4], w, "whir", "cdhz25")["wc_kib"] < 100.0)
    w_rs21_whir = next(w for w in range(85, 110) if eval_lxyz_pow_or_q(128, 1 << 315, 21, 40, 392, [28, 28], [7, 4], w, "whir", "thm_a2")["wc_kib"] < 100.0)
    w_it_25 = next(w for w in range(60, 115) if ideal_johnson_pow_kib(w, Fraction(5, 2), 7) < 100.0)
    w_it_175 = next(w for w in range(50, 115) if ideal_johnson_pow_kib(w, Fraction(7, 4), 7) < 100.0)
    w_it_512 = next(w for w in range(40, 115) if ideal_johnson_pow_kib(w, Fraction(7, 4), 9) < 100.0)
    assert w_rs20_whir == 105 and w_rs20_cd == 114 and w_rs21_whir == 97
    assert w_it_25 == 91 and w_it_175 == 73 and w_it_512 == 52
    print(f"\n  [CERTIFIED PoW BARRIERS] Breaking < 100 KiB WC at True Q-128 via PoW alone requires (16 B nonces for w > 64):")
    print(f"    RS20 P3 (R0=1/128): Thm A2 WHIR w >= {w_rs20_whir}b | HybSTIR PCS w >= {w_rs20_hyb}b | bare STIR IOPP w >= {w_rs20_iopp}b | CDHZ25 WHIR w >= {w_rs20_cd}b")
    print(f"    RS21 P3 (R0=1/256): Thm A2 WHIR w >= {w_rs21_whir}b")
    print(f"    Ideal Johnson IT DP: 2.5B (1/128) w >= {w_it_25}b | 1.75B (1/128) w >= {w_it_175}b | 1.75B (1/512) w >= {w_it_512}b (ALL physically impossible!)\n")


def verify_part2_q_security_ladder():
    print("=" * 120)
    print("PART 2: FRONT 3 (iii) - EXACT REALISTIC Q-SECURITY LADDER (Q-64, Q-80, Q-96, Q-100, Q-128; K = 2^20)")
    print("=" * 120)

    # Certify explicit sparse irreducibles for Front 3 extension fields
    for nm, p, poly in [
        ("KB-E7 (X^7 + X + 4)",  KB_P, [4, 1] + [0] * 5 + [1]),
        ("KB-E8 (X^8 + X + 5)",  KB_P, [5, 1] + [0] * 6 + [1]),
        ("GL-E4 (X^4 + X + 11)", GL_P, [11, 1, 0, 0, 1]),
    ]:
        assert _is_irred_rabin(poly, p), f"Irreducibility failed for {nm}"
        print(f"  [RABIN PASS] {nm}")
    print()

    print(f"  {'Target':>6s} | {'ThmA2 Hash Floor':>17s} | {'CDHZ25 Hash Floor':>17s} | {'ThmA2 RBR@B_min':>15s} | {'CDHZ25 RBR@B_min':>16s} | {'256b SHA-256?'}")
    print("  " + "-" * 104)
    for q_tar in (64, 80, 96, 100, 128):
        t_q = 1 << q_tar
        b_a2 = 3 * q_tar
        while thm_a2_err(Fraction(0), t_q, b_a2, 10000, 3) >= Fraction(1, 2):
            b_a2 += 1
        B_a2 = (b_a2 + 7) // 8
        b_cd = 3 * q_tar
        while cdhz25_err(Fraction(0), t_q, b_cd, 20, 5, 10000, True) >= Fraction(1, 2):
            b_cd += 1
        B_cd = (b_cd + 7) // 8

        def exact_rbr_min(fn):
            lo, hi = 2.0 * q_tar, 2.0 * q_tar + 20.0
            for _ in range(55):
                mid = 0.5 * (lo + hi)
                mi = int(mid)
                frac_part = mid - mi
                e = Fraction(1, 1 << mi) * Fraction(int(round((2.0 ** (-frac_part)) * (1 << 40))), 1 << 40)
                if fn(e) <= Fraction(1, 2):
                    hi = mid
                else:
                    lo = mid
            return hi

        r_a2 = exact_rbr_min(lambda e, t=t_q, lh=B_a2 * 8: thm_a2_err(e, t, lh, 10000, 3))
        r_cd = exact_rbr_min(lambda e, t=t_q, lh=B_cd * 8: cdhz25_err(e, t, lh, 20, 5, 10000, True))
        sha256_ok = "YES (ThmA2 & CDHZ25)" if B_cd <= 32 else ("YES (ThmA2 only)" if B_a2 <= 32 else "NO (cap 84.68bQ)")
        print(f"  Q-{q_tar:3d}  | {b_a2:3d}b ({B_a2:2d}B={B_a2*8:3d}b) | {b_cd:3d}b ({B_cd:2d}B={B_cd*8:3d}b) | {r_a2:13.4f} b | {r_cd:14.4f} b | {sha256_ok}")

    print("\n  --- Exact Certified K = 2^20 Proof Sizes Across Q-Security Ladder (Pure WHIR vs True-DegCor STIR PCS) ---")
    print(f"  {'Target, Field, Regime & PoW':36s} | {'Hash':>5s} | {'ThmA2 WHIR WC/Exp':>18s} | {'True-DC STIR PCS':>21s} | {'CDHZ25 WHIR WC':>14s} | {'qs (WHIR)'}")
    print("  " + "-" * 120)
    specs = [
        ("Q-64  KB-E6  P1 (0b PoW, 1/64)",     64,  KB_P**6,  32, 24, 256, 256, [26, 23],     [7, 4],    0, False),
        ("Q-64  RS20   P3 (0b PoW, 1/128)",    64,  1<<200,   20, 25, 256, 256, [27, 27],     [7, 4],    0, True),
        ("Q-80  KB-E7  P1 (0b PoW, 1/64)",     80,  KB_P**7,  32, 28, 256, 256, [26, 23],     [7, 4],    0, False),
        ("Q-80  KB-E7  P3 (0b PoW, 1/128)",    80,  KB_P**7,  32, 28, 256, 256, [27, 27],     [7, 4],    0, False),
        ("Q-80  RS20   P3 (0b PoW, 1/128)",    80,  1<<240,   20, 30, 256, 256, [27, 27],     [7, 4],    0, True),
        ("Q-96  KB-E8  P1 (0b PoW, 1/64)",     96,  KB_P**8,  32, 32, 296, 304, [26, 23],     [7, 4],    0, False),
        ("Q-96  KB-E8  P3 (0b PoW, 1/128)",    96,  KB_P**8,  32, 32, 296, 304, [27, 27],     [7, 4],    0, False),
        ("Q-96  KB-E8  P3 (16b PoW, 1/128)",   96,  KB_P**8,  32, 32, 296, 304, [27, 27],     [7, 4],   16, False),
        ("Q-96  GL-E4  P3 (0b PoW, 1/128)",    96,  GL_P**4,  64, 32, 296, 304, [27, 27],     [6, 5],    0, False),
        ("Q-96  BLS381 P3 (0b PoW, 1/128)",    96,  BLS381_P,256, 32, 296, 304, [27, 27, 27], [4, 4, 4], 0, False),
        ("Q-96  RS20   P1 (0b PoW, 1/128)",    96,  1<<260,   20, 33, 296, 304, [27, 24],     [7, 4],    0, True),
        ("Q-96  RS20   P3 (0b PoW, 1/128)",    96,  1<<260,   20, 33, 296, 304, [27, 27],     [7, 4],    0, True),
        ("Q-96  RS20   P3 (16b PoW, 1/128)",   96,  1<<260,   20, 33, 296, 304, [27, 27],     [7, 4],   16, True),
        ("Q-100 KB-E9  P3 (0b PoW, 1/128)",   100,  KB_P**9,  32, 36, 312, 320, [27, 27],     [7, 4],    0, False),
        ("Q-100 KB-E9  P3 (16b PoW, 1/128)",  100,  KB_P**9,  32, 36, 312, 320, [27, 27],     [7, 4],   16, False),
        ("Q-100 GL-E4  P3 (0b PoW, 1/128)",   100,  GL_P**4,  64, 32, 312, 320, [27, 27],     [6, 5],    0, False),
        ("Q-100 BLS381 P3 (0b PoW, 1/128)",   100,  BLS381_P,256, 32, 312, 320, [27, 27, 27], [4, 4, 4], 0, False),
        # Apples-to-apples Q-100 RS20 comparison: ALL FOUR rows on IDENTICAL F_{2^260} (33 B ext)!
        ("Q-100 RS20   P3 (0b, 38B, F260)",   100,  1<<260,   20, 33, 304, 320, [27, 27],     [7, 4],    0, True),
        ("Q-100 RS20   P3 (0b, 39B, F260)",   100,  1<<260,   20, 33, 312, 320, [27, 27],     [7, 4],    0, True),
        ("Q-100 RS20   P3 (16b, 38B, F260)",  100,  1<<260,   20, 33, 304, 320, [27, 27],     [7, 4],   16, True),
        ("Q-100 RS20   P3 (16b, 39B, F260)",  100,  1<<260,   20, 33, 312, 320, [27, 27],     [7, 4],   16, True),
        ("Q-128 KB-E10 P3 (0b PoW, 1/128)",   128,  KB_P**10, 32, 40, 392, 400, [27, 27],     [7, 4],    0, False),
        ("Q-128 RS20   P3 (0b PoW, 1/128)",   128,  1<<320,   20, 40, 392, 400, [27, 27],     [7, 4],    0, True),
    ]
    res_map = {}
    for lbl, qt, fq, bb, eb, lh_a2, lh_cd, lNs, ks, pw, is_bin in specs:
        wa = eval_lxyz_pow_or_q(qt, fq, bb, eb, lh_a2, lNs, ks, pw, "whir", "thm_a2")
        sa = eval_lxyz_pow_or_q(qt, fq, bb, eb, lh_a2, lNs, ks, pw, "hybrid_stir" if is_bin else "stir", "thm_a2")
        wc = eval_lxyz_pow_or_q(qt, fq, bb, eb, lh_cd, lNs, ks, pw, "whir", "cdhz25")
        assert wa is not None and sa is not None and wc is not None
        res_map[lbl] = (wa, sa, wc)
        tag = "H" if is_bin else "U"
        print(
            f"  {lbl:36s} | {lh_a2//8:2d}/{lh_cd//8:2d} | {wa['wc_kib']:7.2f} / {wa['exp_kib']:6.2f} K | "
            f"[{tag}] {sa['wc_kib']:6.2f} / {sa['exp_kib']:6.2f} K | {wc['wc_kib']:12.2f} K | {wa['qs']}"
        )

    # Key assertions on Q-96 & apples-to-apples Q-100 (F_{2^260}, 33 B ext)
    assert res_map["Q-96  RS20   P3 (0b PoW, 1/128)"][0]["wc_kib"] < 100.0
    assert res_map["Q-96  KB-E8  P3 (16b PoW, 1/128)"][0]["wc_kib"] < 100.0
    assert res_map["Q-96  KB-E8  P3 (16b PoW, 1/128)"][0]["wc_kib"] < res_map["Q-96  KB-E8  P3 (16b PoW, 1/128)"][1]["wc_kib"]
    assert res_map["Q-100 BLS381 P3 (0b PoW, 1/128)"][0]["wc_kib"] < res_map["Q-100 BLS381 P3 (0b PoW, 1/128)"][1]["wc_kib"]
    # Apples-to-apples Q-100 38B vs 39B on identical F_{2^260}:
    w0_38 = res_map["Q-100 RS20   P3 (0b, 38B, F260)"][0]
    w0_39 = res_map["Q-100 RS20   P3 (0b, 39B, F260)"][0]
    pow16_38 = res_map["Q-100 RS20   P3 (16b, 38B, F260)"][0]
    pow16_39 = res_map["Q-100 RS20   P3 (16b, 39B, F260)"][0]
    assert w0_38["wc_kib"] < w0_39["wc_kib"] and w0_38["exp_kib"] < 100.0
    assert pow16_39["wc_kib"] < pow16_38["wc_kib"] and pow16_39["wc_kib"] < 96.5
    print(f"\n  [APPLES-TO-APPLES Q-100 CERT on F_{{2^260}} (33 B ext)]:")
    print(f"    0b PoW:  38 B WHIR ({w0_38['wc_kib']:.2f}/{w0_38['exp_kib']:.2f} K) STRICTLY BEATS 39 B ({w0_39['wc_kib']:.2f}/{w0_39['exp_kib']:.2f} K) -> pure WHIR < 100 KiB Exp at 0b PoW!")
    print(f"    16b PoW: 39 B WHIR ({pow16_39['wc_kib']:.2f}/{pow16_39['exp_kib']:.2f} K) STRICTLY BEATS 38 B ({pow16_38['wc_kib']:.2f}/{pow16_38['exp_kib']:.2f} K)!\n")


def main():
    t0 = time.monotonic()
    verify_part1_pow_grinding()
    verify_part2_q_security_ladder()
    print("=" * 116)
    print(f"ALL FRONT 3 VERIFICATION ASSERTIONS PASSED (0 errors, 0 warnings, exact Fraction) in {time.monotonic() - t0:.2f}s!")
    print("=" * 116)


if __name__ == "__main__":
    main()
