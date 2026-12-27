#!/usr/bin/env python3
"""
verify_front2_global_min.py

Self-contained zero-dependency exact-Fraction verification suite for Q-128 Global Minimum Front 2:
  Global Minimum Proof-Size Frontier at True Q-128 (0b PoW, zero unproven conjectures)
  across K in {2^20, 2^24, 2^28}, ALL honest PCS architectures:
    - Primary Unified Frontier: Pure Unfolded [LXYZ26] WHIR, Beyond-Johnson Prime-Field
      WHIR (d=1..4), and AG-Curve WHIR (H_128, T_28)
    - Repaired STIR Benchmarks under EXACT ACFY24 DegCor (curve degree ell = d_comb on
      pre-fold code (Ni, Ki)), strictly separating:
        (a) True Univariate Prime-Field STIR PCS (N_0 < p, valid on KB-E12/E10, GL-E5, p521_NTT)
        (b) Binary Interleaved Hybrid R0-WHIR + STIR-Tail PCS (N_0 > |F_base|, requiring
            Round-0 sumcheck to open evaluations on RS20/21/24/32)
    - Cramer-Folded WHIR vs Repaired True-DegCor STIR (Kernel-Separation leaf wall)
  under BOTH Conservative CDHZ25 (50 B) and Certified Tight Theorem A2 (49 B & 50 B),
  reporting BOTH exact Worst-Case Cap-Layer Merkle and exact Expected Deduplicated Merkle.

Passes `python3 -W error verify_front2_global_min.py` with zero external packages.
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
P384_NTT = (1 << 384) - 369 * (1 << 32) + 1
P521_NTT = (1 << 521) - 245 * (1 << 32) + 1


# ==============================================================================
# Exact Arithmetic, Primality, Rabin Irreducibility, Merkle, & QROM Engines
# ==============================================================================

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


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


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


# ==============================================================================
# Exact MCA Engines: [LXYZ26], All-Order Pole-Order 2D-DP (d=1..4), Cramer H=H_min
# ==============================================================================

def rr_vars_exact(N_int: int, m_deg: int, g: int, DY: int) -> int:
    c = N_int + 1 - g
    if c <= 0:
        return 0
    j_max = min(DY, c // m_deg)
    return (j_max + 1) * c - m_deg * (j_max * (j_max + 1) // 2)


@lru_cache(maxsize=None)
def lxyz26_exact_e(N: int, m_deg: int, g: int, e: int, ell: int = 1, is_subcode: bool = False):
    A = N - e
    assert A * A > m_deg * N and N - m_deg - e > 0
    L_J = ceil_frac(Fraction(N * (N - m_deg), A * A - m_deg * N))
    sq = math.sqrt(m_deg * N)
    s_int = max(1, math.ceil((sq + g + 1.0) / (A - sq)))
    while True:
        N_int = math.isqrt((s_int + 1) * (s_int + 1) * m_deg * N) + g
        if s_int * A <= N_int or N_int >= s_int * N:
            s_int += 1
            continue
        DY = (N_int - g) // m_deg
        if DY < 1:
            s_int += 1
            continue
        gs_eqs = N * (s_int * (s_int + 1) // 2)
        DZ = ell * s_int * DY
        if (DZ + 1) * rr_vars_exact(N_int, m_deg, g, DY) <= (DZ + ell * DY + 1) * gs_eqs:
            s_int += 1
            continue
        break
    assert s_int * A > N_int and N_int < s_int * N
    assert (DZ + 1) * rr_vars_exact(N_int, m_deg, g, DY) > (DZ + ell * DY + 1) * gs_eqs
    Be = (2 * DY + 1) * DZ + Fraction(N - m_deg, N - m_deg - e) * (4 * m_deg * DY * DZ + ell * DY) + ell * DY * (e + 1)
    return (ceil_frac(Be) + (ell * L_J if is_subcode else 0), L_J)


@lru_cache(maxsize=None)
def _affine_simplex_core_dp(d: int, m: int, aw: int, bw: int, cap: int):
    max_sb = cap // aw
    max_wb = ((d - 1) * cap) // (aw + bw * (d - 1)) if d > 1 else 0
    Ws = max_wb + 1
    G = (max_sb + 1) * Ws
    INF = 10 ** 9
    dp = [0] * G
    mb_arr = [[INF] * G for _ in range(d)]
    dp[0] = 1
    for j in range(d):
        mb_arr[j][0] = 0
    for j in range(d):
        mb_j = mb_arr[j]
        for sb in range(max_sb + 1):
            base = sb * Ws
            rem_cap = cap - aw * sb
            if rem_cap < 0:
                break
            wb_lim = max_wb if bw == 0 else min(max_wb, rem_cap // bw)
            for wb in range(wb_lim + 1):
                cur = base + wb
                if dp[cur] > 0:
                    mb_j[cur] = 0
                if sb >= 1 and wb >= j:
                    prv = (sb - 1) * Ws + (wb - j)
                    pv = dp[prv]
                    if pv > 0:
                        dp[cur] += pv
                        for k in range(j):
                            mk = mb_arr[k]
                            if mk[prv] < mk[cur]:
                                mk[cur] = mk[prv]
                        if mb_j[prv] + 1 < mb_j[cur]:
                            mb_j[cur] = mb_j[prv] + 1
    active_states = []
    by_sb = [[] for _ in range(max_sb + 1)]
    n_b_tot = 0
    for sb in range(max_sb + 1):
        base = sb * Ws
        rem_cap = cap - aw * sb
        if rem_cap < 0:
            break
        wb_lim = max_wb if bw == 0 else min(max_wb, rem_cap // bw)
        row_list = by_sb[sb]
        for wb in range(wb_lim + 1):
            cur = base + wb
            gc = dp[cur]
            if gc:
                n_b_tot += gc
                active_states.append((sb, wb, gc))
                row_list.append((wb, gc, tuple(mb_arr[j][cur] for j in range(d))))
    S_blk = max_sb + m
    Om_off = max_wb
    Om_blk = max_wb + m
    max_sc = S_blk
    max_wc = Om_blk
    ways = [[0] * (max_sc + 1) for _ in range(max_wc + 1)]
    ways[0][0] = 1
    for k in range(1, d):
        for wc in range(k, max_wc + 1):
            dst = ways[wc]
            src = ways[wc - k]
            for sc in range(1, max_sc + 1):
                dst[sc] += src[sc - 1]
    P0, P1 = [], []
    for wc in range(max_wc + 1):
        r0 = [0] * (max_sc + 1)
        r1 = [0] * (max_sc + 1)
        a0 = a1 = 0
        for sc, val in enumerate(ways[wc]):
            a0 += val
            a1 += sc * val
            r0[sc] = a0
            r1[sc] = a1
        P0.append(r0)
        P1.append(r1)
    rbm_tot = 0
    for S_i in range(S_blk):
        sb_lo = max(0, S_i - (m - 1))
        sb_hi = min(max_sb, S_i)
        diff = [0] * (Om_blk + 1)
        add_ev = [[] for _ in range(Om_blk)]
        rem_ev = [[] for _ in range(Om_blk + 1)]
        for sb in range(sb_lo, sb_hi + 1):
            r = S_i - sb
            for wb, gc, mb in by_sb[sb]:
                L = r - wb + Om_off
                R = (m - 1) - wb + Om_off
                diff[L] += gc
                diff[R + 1] -= gc
                add_ev[L].append((r, wb, mb))
                rem_ev[R + 1].append((r, wb, mb))
        cval = 0
        r_act: dict[int, int] = {}
        wb_act: dict[int, int] = {}
        mb_act: list[dict[int, int]] = [{} for _ in range(d)]
        for Om_i in range(Om_blk):
            cval += diff[Om_i]
            for r, wb, mb in add_ev[Om_i]:
                r_act[r] = r_act.get(r, 0) + 1
                wb_act[wb] = wb_act.get(wb, 0) + 1
                for j in range(d):
                    v = mb[j]
                    mb_act[j][v] = mb_act[j].get(v, 0) + 1
            for r, wb, mb in rem_ev[Om_i]:
                nv = r_act[r] - 1
                if nv:
                    r_act[r] = nv
                else:
                    del r_act[r]
                nv = wb_act[wb] - 1
                if nv:
                    wb_act[wb] = nv
                else:
                    del wb_act[wb]
                for j in range(d):
                    v = mb[j]
                    nv = mb_act[j][v] - 1
                    if nv:
                        mb_act[j][v] = nv
                    else:
                        del mb_act[j][v]
            if cval == 0:
                continue
            Om_v = Om_i - Om_off
            max_r = max(r_act)
            min_rho = Om_v + min(wb_act)
            S_min = W_min = 0
            for j in range(d):
                mj = min(mb_act[j])
                S_min += mj
                W_min += j * mj
            R_cap = S_i - S_min
            if R_cap < 0:
                continue
            wc_lo = max(0, min_rho - Om_v - W_min)
            wc_hi = min(max_wc, (m - 1) - Om_v - W_min)
            if wc_lo > wc_hi:
                continue
            R_lim = min(R_cap, max_sc)
            nc = 0
            for wc in range(wc_lo, wc_hi + 1):
                e_m = ((m - 1) - Om_v - W_min - wc) // d
                E_cap = min(max_r, e_m)
                if E_cap < 0:
                    continue
                row0, row1 = P0[wc], P1[wc]
                sp = R_cap - E_cap
                if sp >= R_lim:
                    nc += (E_cap + 1) * row0[R_lim]
                elif sp < 0:
                    nc += (R_cap + 1) * row0[R_lim] - row1[R_lim]
                else:
                    nc += (E_cap + 1) * row0[sp] + (R_cap + 1) * (row0[R_lim] - row0[sp]) - (row1[R_lim] - row1[sp])
                if nc >= cval:
                    nc = cval
                    break
            rbm_tot += nc if nc < cval else cval
    return rbm_tot, tuple(active_states), n_b_tot


def _pole_order_step(s: int, DZ: int, b: int, eK: int, N: int, K: int, A: int, ell: int = 1) -> Fraction:
    rg = Fraction(N, A - K + 1)
    M1 = max(Fraction(N - A + 1), rg)
    AZ_K = eK * DZ + ell
    Aa_K = 1 + eK * (b - 1)
    AZ_c = (b * eK + 1) * DZ
    Aa_c = b * Aa_K
    if s == 0:
        return min(
            DZ * max(rg, rg * Aa_K) + b * max(ell * M1, rg * AZ_K),
            DZ * max(rg, Fraction(Aa_c)) + b * max(ell * M1, Fraction(AZ_c)),
        )
    tau = [(Fraction(1), Fraction(0)), (rg, ell * M1)]
    for r in range(2, s + 2):
        tau.append(((rg ** r) * (Aa_K ** (r - 1)), (rg ** (r - 1)) * ((r - 1) * rg * AZ_K + ell * M1) * (Aa_K ** (r - 2))))
    eta = [(Fraction(1), Fraction(0)), (rg * Aa_K, max(ell * M1, rg * AZ_K))]
    for r in range(2, s + 1):
        eta.append(((rg ** r) * (Aa_K ** r), (rg ** (r - 1)) * ((r - 1) * rg * AZ_K + max(ell * M1, rg * AZ_K)) * (Aa_K ** (r - 1))))
    best = None
    for k in range(1, s + 2):
        r0 = s + 1 - k
        wa, wb = eta[r0]
        for r in range(r0, s + 1):
            wa, wb = max(tau[r + 1][0], wa * Aa_c), max(tau[r + 1][1], wa * AZ_c + wb * Aa_c)
        c = DZ * wa + b * wb
        if best is None or c < best:
            best = c
    return best


def _pole_order_static_L(s: int, b: int, eK: int, N: int, K: int, A: int) -> Fraction:
    if s == 0:
        return Fraction(b)
    rg = Fraction(N, A - K + 1)
    Aa_K = 1 + eK * (b - 1)
    best = None
    for k in range(s + 1):
        mx = (Fraction(b) ** k) * (rg ** (s - k)) * (Aa_K ** s)
        for r in range(s - k + 1, s + 1):
            val = (Fraction(b) ** (s - r)) * (rg ** r) * (Aa_K ** (s - 1))
            if val > mx:
                mx = val
        c = b * mx
        if best is None or c < best:
            best = c
    return best


def pole_order_mca_exact(N: int, K: int, e: int, witness: tuple[int, int, int, int, int], char_p: int, ell: int = 1):
    d, m, aw, bw, cap = witness
    A = N - e
    assert 1 <= K < A < N and d >= 1 and K >= d + 2
    W_lim = m * A - 1
    rbm, states, _ = _affine_simplex_core_dp(d, m, aw, bw, cap)
    k1 = K - 1
    v_acc = s_acc = B_tot = B0 = 0
    for sb, wb, gc in states:
        rem = W_lim - ((K - 2) * sb - wb)
        if rem >= 0:
            qm = rem // k1
            if qm + sb > B_tot:
                B_tot = qm + sb
            if qm > B0:
                B0 = qm
            q1 = qm + 1
            t0 = qm * q1 // 2
            t2 = qm * q1 * (2 * qm + 1) // 6
            v_acc += gc * (q1 * (rem + 1) - k1 * t0)
            s_acc += gc * ((rem + 1) * t0 - k1 * t2)
    u = N * rbm
    assert v_acc > u
    assert max(K - 1, B_tot) + 1 <= char_p
    surp = v_acc - u
    DZ = min(max(ell * B0, (ell * s_acc) // surp), (u * ell * B0) // surp)
    Bj = [min(cap // (aw + bw * j), (W_lim // (K - 2 - j)) if (K - 2 - j > 0) else (cap // (aw + bw * j))) for j in range(d)]
    bad = Fraction(DZ)
    L_t = Fraction(0)
    for s in range(d, 0, -1):
        for idx in range(Bj[s - 1]):
            bc = B_tot if idx == 0 else max(1, B_tot - (idx - 1))
            eK = (K - 1 - s) if idx == 0 else (2 * (K - 1 - s) - 1)
            bad += _pole_order_step(s, DZ, bc, eK, N, K, A, ell)
            L_t += _pole_order_static_L(s, bc, eK, N, K, A)
    for idx in range(B0):
        bc = B0 if idx == 0 else max(1, B0 - (idx - 1))
        eK0 = (K - 1) if idx == 0 else (2 * (K - 1) - 1)
        bad += _pole_order_step(0, DZ, bc, eK0, N, K, A, ell)
        L_t += Fraction(bc)
    return bad, ceil_frac(L_t)


@lru_cache(maxsize=None)
def frs_cramer_h0_exact(n_leaf: int, d_coset: int, s: int, k: int, e_leaf: int, ell: int = 1):
    t_min = n_leaf - e_leaf
    pts_per_leaf = d_coset * s
    b_det = (k + pts_per_leaf - 1) // pts_per_leaf
    if t_min <= b_det or t_min > n_leaf or s < 2:
        return None
    best = None
    for m in range(1, s):
        M_eq = n_leaf * d_coset * (s - m + 1)
        D = t_min * d_coset * (s - m + 1) - (k - 1)
        if D < 1:
            continue
        M_var = (m + 1) * D + k - 1
        Delta = M_var - M_eq
        if Delta <= 0:
            continue
        if m >= 2:
            tau_max = Fraction(k - 1, n_leaf * d_coset * (s - m + 2))
            if Fraction(t_min, n_leaf) <= tau_max:
                continue
        H = max(0, (ell * m * D) // Delta - ell)
        assert (D + k - 1) * (H + ell + 1) + m * D * (H + 1) > M_eq * (H + ell + 1)
        worst_bad = H + ell
        for r in range(m):
            deg_D = (k - r) * H
            deg_N = (k - r) * H + ell
            stepA = ((n_leaf - b_det + 1) * deg_N) // (t_min - b_det + 1)
            stepB = (n_leaf - b_det) * ell
            Bp = max(stepA, stepB)
            if r == 0:
                bad_r = deg_D + Bp
            else:
                tau_r = Fraction(k - 1, n_leaf * d_coset * (s - r + 1))
                theta_eff = Fraction(t_min, n_leaf)
                eta_r = theta_eff - tau_r
                delta_0 = 1 - theta_eff
                Phi_r = (delta_0 * r + eta_r) / eta_r
                bad_r = int(Phi_r * (deg_D + Bp))
            if bad_r > worst_bad:
                worst_bad = bad_r
        if best is None or worst_bad < best[0]:
            best = (worst_bad, m, H)
    return best


# ==============================================================================
# Unified Schedule Certifier (Unfolded WHIR/STIR + Beyond-Johnson + AG + Cramer)
# ==============================================================================

def find_max_e_lxyz_for_sched(lNmca, lKmca, g, ki, q_ext, alg_bits, is_subcode):
    Nmca, Kmca = 1 << lNmca, 1 << lKmca
    m_deg = (Kmca + 2 * g - 1) if g > 0 else Kmca
    lo, hi = 1, Nmca - math.isqrt(m_deg * Nmca) - 2
    best = None
    while lo <= hi:
        mid = (lo + hi) // 2
        try:
            b1, Li = lxyz26_exact_e(Nmca, m_deg, g, mid, 1, is_subcode)
        except AssertionError:
            hi = mid - 1
            continue
        f_bad = ((1 << ki) - 1) * (b1 + Li * mid)
        if Fraction(f_bad, q_ext) <= Fraction(1, 1 << alg_bits) and q_ext > (Li * (Li + 1) // 2) * ((1 << ki) - 1):
            best = (mid, b1, Li)
            lo = mid + 1
        else:
            hi = mid - 1
    assert best is not None
    return best


def find_max_e_lxyz_stir_tail(lN, lK, g, ki, d_comb, q_ext, alg_bits, is_subcode):
    """Find max e_int for STIR tail round (idx > 0) under BOTH folding error and true ACFY24 DegCor (ell=d_comb on pre-fold (Ni, Ki))."""
    Ni, Ki = 1 << lN, 1 << lK
    Nmca, Kmca = 1 << (lN - ki), 1 << (lK - ki)
    arity = 1 << ki
    m_deg = (Kmca + 2 * g - 1) if g > 0 else Kmca
    m_deg_full = (Ki + 2 * g - 1) if g > 0 else Ki
    lo, hi = 1, Nmca - math.isqrt(m_deg * Nmca) - 2
    best = None
    while lo <= hi:
        mid = (lo + hi) // 2
        if (Nmca - mid) < Kmca + d_comb:
            hi = mid - 1
            continue
        try:
            b1, Li = lxyz26_exact_e(Nmca, m_deg, g, mid, 1, is_subcode)
            b_dc, _ = lxyz26_exact_e(Ni, m_deg_full, g, mid * arity, d_comb, is_subcode)
        except AssertionError:
            hi = mid - 1
            continue
        ef = Fraction((arity - 1) * (b1 + Li * mid), q_ext)
        edc = Fraction(b_dc, q_ext)
        if ef + edc <= Fraction(1, 1 << alg_bits) and q_ext > (Li * (Li + 1) // 2) * (arity - 1):
            best = (mid, b1, Li, b_dc)
            lo = mid + 1
        else:
            hi = mid - 1
    assert best is not None
    return best


def certify_unfolded(
    label: str, q_ext: int, base_bits: int, ext_B: int, char_p: int,
    lambda_h: int, proto: str, qrom_mode: str, s_ood: int, rbr_max: bool,
    rounds_spec: list,  # (lN, lK, ki, gi, lNmca, lKmca, e_int_or_None, qi, wit_or_None)
    alg_bits_auto: int = 263,
    assert_pass: bool = True,
):
    """
    Certifies an unfolded PCS schedule in exact Fraction arithmetic:
      - proto == 'whir':        Pure WHIR PCS (sumcheck in all rounds; interleaved R0 or prime R0).
      - proto == 'stir':        True univariate prime-field STIR PCS (asserts N_0 < p and multi-coset
                                availability in F_p*, exact ACFY24 DegCor ell=d_comb on pre-fold (Ni, Ki)).
      - proto == 'hybrid_stir': Binary interleaved R0-WHIR + STIR-tail PCS (Round-0 sumcheck for
                                interleaved binary commitment where N_0 > |F_base|, plus exact ACFY24
                                DegCor ell=d_comb on pre-fold (Ni, Ki) for all tail rounds).
    """
    assert proto in ("whir", "stir", "hybrid_stir")
    M = len(rounds_spec)
    hash_B = lambda_h // 8
    sqrt_q = math.isqrt(q_ext)
    v2_base = v2(char_p - 1) if char_p > 2 else base_bits
    v2_ext = v2(q_ext - 1) if char_p > 2 else q_ext.bit_length() - 1

    rinfo = []
    for idx, (lN, lK, ki, gi, lNmca, lKmca, e_spec, qi, wit) in enumerate(rounds_spec):
        Ni, Ki = 1 << lN, 1 << lK
        Nmca, Kmca = 1 << lNmca, 1 << lKmca
        arity = 1 << ki
        assert Ni < q_ext and Nmca <= Ni
        if char_p > 2:
            assert gi == 0 and lNmca == lN - ki
            if idx == 0:
                assert lNmca <= v2_base, f"{label}: R0 2-adicity violated"
                if proto == "stir":
                    assert Ni < char_p, f"{label}: univariate STIR R0 N_0 >= p"
                    assert (char_p - 1) // (1 << v2_base) >= max(1, Ni >> v2_base), f"{label}: insufficient F_p^* cosets"
            else:
                assert lNmca <= v2_ext, f"{label}: R{idx} 2-adicity violated"
        elif gi == 0:
            assert lNmca == lN - ki
            if idx == 0:
                assert lNmca <= base_bits, f"{label}: R0 binary domain cap violated"
                if proto == "stir":
                    assert Ni <= (1 << base_bits), f"{label}: binary univariate STIR impossible (N_0 > |F_base|)"
                elif proto == "hybrid_stir":
                    assert Ni > (1 << base_bits), f"{label}: use pure univariate stir when N_0 <= |F_base|"
        if idx < M - 1:
            assert rounds_spec[idx + 1][1] == lK - ki

        b_dc_pre = None
        if wit is not None:
            e_int = e_spec
            b1, Li = pole_order_mca_exact(Nmca, Kmca, e_int, wit, char_p, ell=1)
            b1 = ceil_frac(b1)
        elif e_spec is not None:
            e_int = e_spec
            m_deg = (Kmca + 2 * gi - 1) if gi > 0 else Kmca
            b1, Li = lxyz26_exact_e(Nmca, m_deg, gi, e_int, 1, is_subcode=(gi > 0))
        elif proto in ("stir", "hybrid_stir") and idx > 0:
            d_comb = rinfo[idx - 1][7] + s_ood
            e_int, b1, Li, b_dc_pre = find_max_e_lxyz_stir_tail(lN, lK, gi, ki, d_comb, q_ext, alg_bits_auto, is_subcode=(gi > 0))
        else:
            e_int, b1, Li = find_max_e_lxyz_for_sched(lNmca, lKmca, gi, ki, q_ext, alg_bits_auto, is_subcode=(gi > 0))
        assert q_ext > (Li * (Li + 1) // 2) * (arity - 1), f"{label}: list-size field check failed"
        rinfo.append((lN, lK, ki, gi, lNmca, lKmca, e_int, qi, b1, Li, wit, b_dc_pre))

    tot_alg = Fraction(0)
    tot_qry = Fraction(0)
    worst_r = Fraction(0)
    edc_bits = []
    for idx, (lN, lK, ki, gi, lNmca, lKmca, e_int, qi, b1, Li, wit, b_dc_pre) in enumerate(rinfo):
        is_fin = (idx == M - 1)
        Ni, Ki = 1 << lN, 1 << lK
        Nmca, Kmca = 1 << lNmca, 1 << lKmca
        arity = 1 << ki
        K_nx = Ki >> ki
        ef = Fraction((arity - 1) * (b1 + Li * e_int), q_ext)
        if proto == "whir":
            esc = Fraction(Li * 2 * ki, q_ext)
            edc = Fraction(0)
        else:
            esc = Fraction(Li * 2 * ki, q_ext) if (proto == "hybrid_stir" and idx == 0) else Fraction(0)
            if idx == 0:
                edc = Fraction(0)
            else:
                d_comb = rinfo[idx - 1][7] + s_ood
                assert (Nmca - e_int) >= Kmca + d_comb, f"{label}: STIR DC bound violated"
                e_full = e_int * arity
                if b_dc_pre is not None:
                    b_dc = b_dc_pre
                elif wit is not None:
                    b_dc_f, _ = pole_order_mca_exact(Ni, Ki, e_full, wit, char_p, ell=d_comb)
                    b_dc = ceil_frac(b_dc_f)
                else:
                    m_deg_full = (Ki + 2 * gi - 1) if gi > 0 else Ki
                    b_dc, _ = lxyz26_exact_e(Ni, m_deg_full, gi, e_full, ell=d_comb, is_subcode=(gi > 0))
                edc = Fraction(b_dc, q_ext)
                edc_bits.append(frac_bits(edc))
        if is_fin:
            eood = ecomb = Fraction(0)
        else:
            g_nx = rinfo[idx + 1][3]
            N_nx = 1 << rinfo[idx + 1][0]
            L_nx = rinfo[idx + 1][9]
            deg_nx = (K_nx + 2 * g_nx - 1) if g_nx > 0 else (K_nx - 1)
            curve_pts = (q_ext - 2 * g_nx * sqrt_q - N_nx if g_nx > 0 else q_ext - N_nx) - (0 if proto == "whir" else (Ni >> ki))
            assert curve_pts > 0
            eood = Fraction(L_nx * (L_nx - 1) // 2, 1) * (Fraction(deg_nx, curve_pts) ** s_ood)
            ecomb = Fraction(L_nx * (s_ood + qi), q_ext) if proto == "whir" else Fraction(0)
        omd = Fraction(Nmca - e_int, Nmca)
        eq_i = omd ** qi
        worst_r = max(worst_r, ef + esc + edc, eood, eq_i + ecomb)
        tot_alg += ef + esc + edc + eood + ecomb
        tot_qry += eq_i

    eps_check = worst_r if rbr_max else (tot_alg + tot_qry)
    hs = [r[0] - r[2] for r in rinfo]
    q_v = sum(r[7] * (hs[i] + 1) for i, r in enumerate(rinfo)) + sum(r[2] + 4 for r in rinfo)
    k_rounds = sum(r[2] + 3 for r in rinfo)
    t128 = 1 << 128

    if qrom_mode == "cdhz25_shared":
        err128 = cdhz25_err(eps_check, t128, lambda_h, k_rounds, M, q_v, True)
        _, qb = exact_max_queries(lambda t: cdhz25_err(eps_check, t, lambda_h, k_rounds, M, q_v, True))
    elif qrom_mode == "cdhz25_domsep":
        err128 = cdhz25_err(eps_check, t128, lambda_h, k_rounds, M, q_v, False)
        _, qb = exact_max_queries(lambda t: cdhz25_err(eps_check, t, lambda_h, k_rounds, M, q_v, False))
    else:
        err128 = thm_a2_err(eps_check, t128, lambda_h, q_v, 3)
        _, qb = exact_max_queries(lambda t: thm_a2_err(eps_check, t, lambda_h, q_v, 3))
    passed = (err128 <= Fraction(1, 2) and qb >= 128.0)
    if assert_pass:
        assert passed, f"{label}: FAILED Q-128! qb={qb:.3f}b, IOP={frac_bits(eps_check):.2f}b, edc={edc_bits}"

    K_fin = (1 << rinfo[-1][1]) >> rinfo[-1][2]
    tl_wc = sum(((r[7] * (1 << r[2]) * base_bits + 7) // 8) if i == 0 else (r[7] * (1 << r[2]) * ext_B) for i, r in enumerate(rinfo))
    tm_wc = sum(merkle_wc(hs[i], r[7]) * hash_B for i, r in enumerate(rinfo))
    tm_exp = sum(merkle_exp_wr_hi(hs[i], r[7]) * hash_B for i, r in enumerate(rinfo))
    sc_B = sum(
        hash_B
        + (0 if i == M - 1 else s_ood * ext_B)
        + (2 * r[2] * ext_B if (proto == "whir" or (proto == "hybrid_stir" and i == 0)) else 0)
        for i, r in enumerate(rinfo)
    )
    tf = K_fin * ext_B
    return {
        "label": label,
        "wc_kib": (tl_wc + tm_wc + sc_B + tf) / 1024.0,
        "exp_kib": float(tl_wc + tm_exp + sc_B + tf) / 1024.0,
        "iop_bits": frac_bits(eps_check),
        "qrom_bits": qb,
        "tot_q": sum(r[7] for r in rinfo),
        "qs": [r[7] for r in rinfo],
        "passed": passed,
        "edc_bits": edc_bits,
    }


def certify_cramer_folded(label, q_ext, base_B, ext_B, lambda_h, logK0, logK_fin, rounds, proto="whir", qrom_mode="thm_a2"):
    """
    Certifies Cramer-Folded WHIR or STIR (with exact ACFY24 DegCor curve degree ell = d_comb
    on pre-fold code and Round-0 sumcheck when proto == 'hybrid_stir' for interleaved Round 0).
    """
    assert proto in ("whir", "stir", "hybrid_stir")
    if proto == "stir":
        assert not rounds[0][6], f"{label}: interleaved R0 requires proto='hybrid_stir' for a PCS"
    elif proto == "hybrid_stir":
        assert rounds[0][6], f"{label}: non-interleaved R0 should use proto='stir'"
    M = len(rounds)
    hash_B = lambda_h // 8
    logK = logK0
    tot_alg = tot_qry = Fraction(0)
    tl_wc = tm_wc = sc_B = 0
    tm_exp = Fraction(0)
    hs, qs = [], []
    s_ood = 2
    prev_ood_cnt = 0
    for idx, (lrinv, ld, s, en, ed, q, inter) in enumerate(rounds):
        K, d = 1 << logK, 1 << ld
        eb = base_B if idx == 0 else ext_B
        is_last = (idx == M - 1)
        if inter:
            k_row = K >> ld
            N_row = k_row << lrinv
            n_leaf = N_row // s
            e_lf = (en * n_leaf) // ed
            if s >= 2:
                bad1, L_list, _ = frs_cramer_h0_exact(n_leaf, 1, s, k_row, e_lf, 1)
            else:
                bad1, L_list = lxyz26_exact_e(N_row, k_row, 0, e_lf, 1, False)
            fold_bad = (d - 1) * bad1 + max(0, d - 2) * L_list * e_lf
            ood_cnt = s_ood * d
            eood = Fraction(d * L_list * (L_list - 1) // 2, 1) * (Fraction(k_row - 1, q_ext) ** s_ood) if not is_last else Fraction(0)
        else:
            N_tot = K << lrinv
            n_leaf = N_tot // (d * s)
            e_lf = (en * n_leaf) // ed
            fold_bad = 0
            L_list = 1
            for step in range(1, ld + 1):
                d_t, k_t = d >> step, K >> step
                if s >= 2:
                    b_s, L_s, _ = frs_cramer_h0_exact(n_leaf, d_t, s, k_t, e_lf, 1)
                else:
                    b_s, L_s = lxyz26_exact_e(N_tot >> step, k_t, 0, (en * (N_tot >> step)) // ed, 1, False)
                fold_bad += b_s
                if step == 1:
                    L_list = L_s
            ood_cnt = s_ood
            eood = Fraction(L_list * (L_list - 1) // 2, 1) * (Fraction((K >> ld) - 1, q_ext - (N_tot >> ld)) ** s_ood) if not is_last else Fraction(0)
        h = n_leaf.bit_length() - 1
        assert (1 << h) == n_leaf
        hs.append(h)
        qs.append(q)
        if proto == "whir":
            esc = Fraction(2 * ld * L_list, q_ext)
            ecomb = Fraction(L_list * ((s - 1) + ood_cnt + q), q_ext) if not is_last else Fraction(0)
            edc = Fraction(0)
            sc_B += hash_B + (0 if is_last else ood_cnt * ext_B) + 2 * ld * ext_B
        else:
            esc = Fraction(2 * ld * L_list, q_ext) if (proto == "hybrid_stir" and idx == 0) else Fraction(0)
            ecomb = Fraction(0)
            if idx == 0:
                edc = Fraction(0)
            else:
                d_comb = rounds[idx - 1][5] * rounds[idx - 1][2] + prev_ood_cnt
                assert s * (n_leaf - e_lf) >= K + d_comb
                if s >= 2:
                    dc_res = frs_cramer_h0_exact(n_leaf, d, s, K, e_lf, d_comb)
                    assert dc_res is not None
                    edc = Fraction(dc_res[0], q_ext)
                else:
                    edc = Fraction(lxyz26_exact_e(n_leaf * d, K, 0, (en * n_leaf * d) // ed, d_comb, False)[0], q_ext)
            sc_B += hash_B + (0 if is_last else ood_cnt * ext_B) + (2 * ld * ext_B if (proto == "hybrid_stir" and idx == 0) else 0)
        tot_alg += Fraction(fold_bad, q_ext) + esc + ecomb + eood + edc
        tot_qry += Fraction(n_leaf - e_lf, n_leaf) ** q
        tl_wc += q * d * s * eb
        tm_wc += merkle_wc(h, q) * hash_B
        tm_exp += merkle_exp_wr_hi(h, q) * hash_B
        prev_ood_cnt = ood_cnt
        logK -= ld
    assert logK == logK_fin
    tf = (1 << logK_fin) * ext_B
    eps_tot = tot_alg + tot_qry
    q_v = sum(qs[i] * (hs[i] + 1) for i in range(M)) + sum(rounds[i][1] + 4 for i in range(M))
    k_r = sum(rounds[i][1] + 3 for i in range(M))
    t128 = 1 << 128
    if qrom_mode == "cdhz25":
        err = cdhz25_err(eps_tot, t128, lambda_h, k_r, M, q_v, True)
        _, qb = exact_max_queries(lambda t: cdhz25_err(eps_tot, t, lambda_h, k_r, M, q_v, True))
    else:
        err = thm_a2_err(eps_tot, t128, lambda_h, q_v, 3)
        _, qb = exact_max_queries(lambda t: thm_a2_err(eps_tot, t, lambda_h, q_v, 3))
    assert err <= Fraction(1, 2) and qb >= 128.0
    return {
        "label": label,
        "wc_kib": (tl_wc + tm_wc + sc_B + tf) / 1024.0,
        "exp_kib": float(tl_wc + tm_exp + sc_B + tf) / 1024.0,
        "iop_bits": frac_bits(eps_tot),
        "qrom_bits": qb,
        "tot_q": sum(qs),
    }


def main():
    t0 = time.monotonic()

    # Regression guard for repaired max_wb in Pole-Order 2D-DP
    rbm_reg, _, nb_reg = _affine_simplex_core_dp(3, 8, 1, 1, 5)
    assert nb_reg == 16 and rbm_reg == 376

    print("=" * 122)
    print("PART 1: FIELD CERTIFICATION (RABIN IRREDUCIBILITY) & IMPOSSIBLE-FIELD TRUE Q-128 CEILINGS")
    print("=" * 122)
    for tag, p, deg, poly in [
        ("KB-E9",  KB_P, 9,  [8, 1] + [0]*7 + [1]),
        ("KB-E10", KB_P, 10, [6, 1] + [0]*8 + [1]),
        ("KB-E11", KB_P, 11, [6, 1] + [0]*9 + [1]),
        ("KB-E12", KB_P, 12, [3, 1] + [0]*10 + [1]),
        ("GL-E5",  GL_P, 5,  [(-3) % GL_P, 0, 0, 0, 0, 1]),
        ("GL-E6",  GL_P, 6,  [(-7) % GL_P, 0, 0, 0, 0, 0, 1]),
    ]:
        assert _is_irred_rabin(poly, p)
        print(f"  [RABIN PASS] {tag:7s}: {deg * math.log2(p):6.2f}b | ext_B = {((p.bit_length()+7)//8)*deg:2d} B | v_2(|F*|) = {v2(p**deg - 1)}")

    print("\n  --- Provably IMPOSSIBLE Fields at True Q-128 (0b PoW, Tight Thm A2 49 B) ---")
    for nm, q_ext, bits in [
        ("Binary-F_{2^128}", 1 << 128, 128.0),
        ("KoalaBear-E6",     KB_P ** 6, 6 * math.log2(KB_P)),
        ("BLS12-381",        BLS381_P, exact_log2_int(BLS381_P)),
        ("Binary-F_{2^256}", 1 << 256, 256.0),
    ]:
        _, q_sz = exact_max_queries(lambda t, q=q_ext: thm_a2_err(Fraction(1, q), t, 392, 10000, 3))
        b_j, L_j = lxyz26_exact_e(1 << 18, 1 << 14, 0, int(0.70 * (1 << 18)))
        _, q_j = exact_max_queries(lambda t, e=Fraction(63 * (b_j + L_j * int(0.70 * (1 << 18))), q_ext): thm_a2_err(e, t, 392, 10000, 3))
        res_c = frs_cramer_h0_exact(1 << 14, 1, 32, 1 << 17, int(0.55 * (1 << 14)))
        _, q_c = exact_max_queries(lambda t, e=Fraction(7 * res_c[0] + 6 * res_c[1] * int(0.55 * (1 << 14)), q_ext): thm_a2_err(e, t, 392, 10000, 3))
        assert q_sz < 128.0 and q_c < 128.0 and q_j < 128.0
        print(f"  [IMPOSSIBLE] {nm:17s} ({bits:6.2f}b) | SZ-only={q_sz:6.2f}bQ | Cramer H=0={q_c:6.2f}bQ | Johnson={q_j:6.2f}bQ")

    print("\n" + "=" * 124)
    print("PART 2: CERTIFIED GLOBAL MINIMUM PCS FRONTIER AT TRUE Q-128 (0b PoW, K = 2^20, 2^24, 2^28)")
    print("        PRIMARY UNIFIED FRONTIER: PURE WHIR PCS | PAIRED WITH TRUE-DEGCOR UNIV-STIR (PRIME) & HYBRID-STIR (BINARY)")
    print("=" * 124)
    print(f"  {'Architecture & Field (0b PoW)':44s} | {'QROM':7s} | {'WC KiB':>8s} | {'Exp KiB':>8s} | {'IOP b':>7s} | {'QROM b':>7s} | {'Q':>4s}")
    print("  " + "-" * 104)

    # Certified headline champions across K=2^20, 2^24, 2^28:
    # Primary unified PCS frontier = 100%-verified Pure WHIR, paired with exact true-DegCor STIR benchmarks.
    unfolded_champions = [
        # --- K = 2^20 ---
        # RS21-315 (R0=1/256, Pure WHIR Global Minimum PCS!)
        ("K20 P3 RS21-315 WHIR (R0=1/256, MAX)",       1<<315, 21, 40, 2, 392, "whir", "thm_a2", 1, True,
         [(28,20,7,0,21,13,None,65,None), (28,13,4,0,24,9,None,35,None)], 263),
        ("K20 P3 RS21-315 WHIR (R0=1/256, SUM)",       1<<315, 21, 40, 2, 392, "whir", "thm_a2", 1, False,
         [(28,20,7,0,21,13,None,66,None), (28,13,4,0,24,9,None,35,None)], 263),
        ("K20 P3 RS21-315 HybSTIR PCS (1/256, SUM)",   1<<315, 21, 40, 2, 392, "hybrid_stir", "thm_a2", 1, False,
         [(28,20,7,0,21,13,None,65,None), (28,13,4,0,24,9,None,36,None)], 261),
        ("K20 P3 RS21-315 WHIR (CDHZ25, 50B)",         1<<315, 21, 40, 2, 400, "whir", "cdhz25_shared", 1, False,
         [(28,20,7,0,21,13,None,69,None), (28,13,4,0,24,9,None,39,None)], 270),
        # RS20-320 (R0=1/128, Practical Rate!)
        ("K20 P3 RS20-320 WHIR (R0=1/128, MAX)",       1<<320, 20, 40, 2, 392, "whir", "thm_a2", 1, True,
         [(27,20,7,0,20,13,None,74,None), (27,13,4,0,23,9,None,37,None)], 263),
        ("K20 P3 RS20-320 WHIR (R0=1/128, SUM)",       1<<320, 20, 40, 2, 392, "whir", "thm_a2", 1, False,
         [(27,20,7,0,20,13,None,74,None), (27,13,4,0,23,9,None,38,None)], 263),
        ("K20 P3 RS20-320 HybSTIR PCS (1/128, SUM)",   1<<320, 20, 40, 2, 392, "hybrid_stir", "thm_a2", 1, False,
         [(27,20,7,0,20,13,None,74,None), (27,13,4,0,23,9,None,38,None)], 262),
        ("K20 P3 RS20-320 WHIR (50B Dual-Safe)",       1<<320, 20, 40, 2, 400, "whir", "thm_a2", 1, False,
         [(27,20,7,0,20,13,None,74,None), (27,13,4,0,23,9,None,38,None)], 263),
        ("K20 P3 RS20-320 WHIR (CDHZ25, 50B)",         1<<320, 20, 40, 2, 400, "whir", "cdhz25_shared", 1, False,
         [(27,20,7,0,20,13,None,77,None), (27,13,4,0,23,9,None,39,None)], 270),
        ("K20 P1 RS20-320 WHIR (R0=1/128, SUM)",       1<<320, 20, 40, 2, 392, "whir", "thm_a2", 1, False,
         [(27,20,7,0,20,13,None,74,None), (24,13,4,0,20,9,None,48,None)], 263),
        ("K20 P1 RS20-320 HybSTIR PCS (1/128, SUM)",   1<<320, 20, 40, 2, 392, "hybrid_stir", "thm_a2", 1, False,
         [(27,20,7,0,20,13,None,74,None), (24,13,4,0,20,9,None,48,None)], 262),
        # AG Curve H_128 (R0=1/64)
        ("K20 P3 H_128 AG-WHIR (R0=1/64, SUM)",        1<<336, 14, 42, 2, 392, "whir", "thm_a2", 1, False,
         [(26,20,8,8128,21,15,(13877*(1<<21))//16384,96,None), (26,12,4,960,26,12,(16228*(1<<26))//16384,39,None)], 263),
        ("K20 P1 H_128 AG-WHIR (R0=1/64, SUM)",        1<<336, 14, 42, 2, 392, "whir", "thm_a2", 1, False,
         [(26,20,8,8128,21,15,(13877*(1<<21))//16384,96,None), (22,12,4,960,22,12,(15763*(1<<22))//16384,55,None)], 263),
        # Native KoalaBear Champions (KB-E12 Beyond-Johnson d<=2 & KB-E10 Johnson!)
        ("K20 P3 KB-E12 d<=2 WHIR (R0=1/128)",         KB_P**12, 32, 48, KB_P, 392, "whir", "thm_a2", 2, False,
         [(27,20,7,0,20,13,(7590*(1<<20))//8192,69,(2,22,2,3,55)), (27,13,4,0,23,9,(8135*(1<<23))//8192,37,(1,28,1,0,22))], 263),
        ("K20 P3 KB-E12 d<=2 UnivSTIR (R0=1/128)",     KB_P**12, 32, 48, KB_P, 392, "stir", "thm_a2", 2, False,
         [(27,20,7,0,20,13,(7590*(1<<20))//8192,69,(2,22,2,3,55)), (27,13,4,0,23,9,(8135*(1<<23))//8192,37,(1,28,1,0,22))], 263),
        ("K20 P3 KB-E12 d<=2 WHIR (CDHZ25 50B)",       KB_P**12, 32, 48, KB_P, 400, "whir", "cdhz25_shared", 2, False,
         [(27,20,7,0,20,13,(7590*(1<<20))//8192,71,(2,22,2,3,55)), (27,13,4,0,23,9,(8135*(1<<23))//8192,38,(1,28,1,0,22))], 270),
        ("K20 P1 KB-E12 d<=2 WHIR (R0=1/128)",         KB_P**12, 32, 48, KB_P, 392, "whir", "thm_a2", 2, False,
         [(27,20,7,0,20,13,(7590*(1<<20))//8192,69,(2,22,2,3,55)), (24,13,4,0,20,9,(8030*(1<<20))//8192,46,(2,30,2,3,75))], 263),
        ("K20 P1 KB-E12 d<=2 WHIR (R0=1/64)",          KB_P**12, 32, 48, KB_P, 392, "whir", "thm_a2", 2, False,
         [(26,20,7,0,19,13,(7374*(1<<19))//8192,78,(2,22,2,3,55)), (23,13,4,0,19,9,(7980*(1<<19))//8192,50,(2,30,2,3,75))], 263),
        ("K20 P3 KB-E10 J-WHIR (R0=1/128, MAX)",       KB_P**10, 32, 40, KB_P, 392, "whir", "thm_a2", 1, True,
         [(27,20,7,0,20,13,None,75,None), (27,13,4,0,23,9,None,38,None)], 263),
        ("K20 P3 KB-E10 J-WHIR (R0=1/128, SUM)",       KB_P**10, 32, 40, KB_P, 392, "whir", "thm_a2", 1, False,
         [(27,20,7,0,20,13,None,76,None), (27,13,4,0,23,9,None,38,None)], 263),
        ("K20 P3 KB-E10 UnivSTIR (R0=1/128, SUM)",     KB_P**10, 32, 40, KB_P, 392, "stir", "thm_a2", 1, False,
         [(27,20,7,0,20,13,None,75,None), (27,13,4,0,23,9,None,39,None)], 260),
        ("K20 P1 KB-E10 J-WHIR (R0=1/64, SUM)",        KB_P**10, 32, 40, KB_P, 392, "whir", "thm_a2", 1, False,
         [(26,20,7,0,19,13,None,88,None), (23,13,4,0,19,9,None,53,None)], 263),
        # Native Goldilocks & p384_NTT & p521_NTT (WHIR primary; UnivSTIR where valid)
        ("K20 P3 GL-E5 J-WHIR  (R0=1/128, SUM)",       GL_P**5, 64, 40, GL_P, 392, "whir", "thm_a2", 1, False,
         [(27,20,6,0,21,14,None,75,None), (27,14,3,0,24,11,None,40,None), (27,11,3,0,24,8,None,33,None)], 263),
        ("K20 P3 GL-E5 UnivSTIR (R0=1/128, SUM)",      GL_P**5, 64, 40, GL_P, 392, "stir", "thm_a2", 1, False,
         [(27,20,6,0,21,14,None,75,None), (27,14,3,0,24,11,None,41,None), (27,11,3,0,24,8,None,33,None)], 261),
        ("K20 P3 GL-E6 d<=2 WHIR (R0=1/64)",           GL_P**6, 64, 48, GL_P, 392, "whir", "thm_a2", 2, False,
         [(26,20,6,0,20,14,(7401*(1<<20))//8192,77,(2,42,2,3,105)), (26,14,3,0,23,11,(8099*(1<<23))//8192,41,(2,30,2,3,75)), (26,11,3,0,23,8,(8159*(1<<23))//8192,33,(2,22,3,4,82))], 263),
        ("K20 P3 p384_NTT d<=2 WHIR (R0=1/128)",       P384_NTT, 384, 48, P384_NTT, 392, "whir", "thm_a2", 2, False,
         [(27,20,4,0,23,16,7827063,67,(2,42,2,3,105)), (27,16,4,0,23,12,8252413,44,(2,42,3,4,158)), (27,12,4,0,23,8,8355131,33,(2,30,2,3,75))], 263),
        ("K20 P3 p384_NTT d<=2 WHIR (CDHZ25)",         P384_NTT, 384, 48, P384_NTT, 400, "whir", "cdhz25_shared", 2, False,
         [(27,20,4,0,23,16,7827063,69,(2,42,2,3,105)), (27,16,4,0,23,12,8252413,45,(2,42,3,4,158)), (27,12,4,0,23,8,8355131,34,(2,30,2,3,75))], 270),
        ("K20 P3 p521_NTT d<=4 WHIR (R0=1/64)",        P521_NTT, 528, 66, P521_NTT, 392, "whir", "thm_a2", 1, False,
         [(26,20,4,0,22,16,(7476*(1<<22))//8192,74,(4,120,1,1,180)), (26,16,3,0,23,13,(8019*(1<<23))//8192,47,(3,64,2,3,186)), (26,13,4,0,22,9,(8132*(1<<22))//8192,37,(3,64,2,3,186))], 263),
        ("K20 P3 p521_NTT d<=4 UnivSTIR (R0=1/64)",    P521_NTT, 528, 66, P521_NTT, 392, "stir", "thm_a2", 1, False,
         [(26,20,4,0,22,16,(7476*(1<<22))//8192,74,(4,120,1,1,180)), (26,16,3,0,23,13,(8019*(1<<23))//8192,47,(3,64,2,3,186)), (26,13,4,0,22,9,(8132*(1<<22))//8192,37,(3,64,2,3,186))], 263),
        # --- K = 2^24 ---
        ("K24 P3 RS24-336 WHIR (R0=1/256, SUM)",       1<<336, 24, 42, 2, 392, "whir", "thm_a2", 1, False,
         [(32,24,8,0,24,16,None,65,None), (32,16,4,0,28,12,None,33,None), (32,12,4,0,28,8,None,26,None)], 263),
        ("K24 P3 RS24-336 HybSTIR PCS (1/256, SUM)",   1<<336, 24, 42, 2, 392, "hybrid_stir", "thm_a2", 1, False,
         [(32,24,8,0,24,16,None,65,None), (32,16,4,0,28,12,None,33,None), (32,12,4,0,28,8,None,26,None)], 262),
        ("K24 P3 RS24-336 WHIR (CDHZ25, 50B)",         1<<336, 24, 42, 2, 400, "whir", "cdhz25_shared", 1, False,
         [(32,24,8,0,24,16,None,67,None), (32,16,4,0,28,12,None,34,None), (32,12,4,0,28,8,None,27,None)], 270),
        ("K24 P3 RS24-336 WHIR (R0=1/128, SUM)",       1<<336, 24, 42, 2, 392, "whir", "thm_a2", 1, False,
         [(31,24,7,0,24,17,None,75,None), (31,17,4,0,27,13,None,38,None), (31,13,4,0,27,9,None,29,None)], 263),
        ("K24 P1 RS24-312 WHIR (R0=1/128, SUM)",       1<<312, 24, 39, 2, 392, "whir", "thm_a2", 1, False,
         [(31,24,7,0,24,17,None,76,None), (28,17,4,0,24,13,None,48,None), (27,13,4,0,23,9,None,38,None)], 263),
        ("K24 P3 GL-E5 J-WHIR  (R0=1/128, SUM)",       GL_P**5, 64, 40, GL_P, 392, "whir", "thm_a2", 1, False,
         [(31,24,6,0,25,18,None,75,None), (31,18,4,0,27,14,None,40,None), (31,14,5,0,26,9,None,31,None)], 263),
        ("K24 P1 KB-E10 J-WHIR (R0=1/64, SUM)",        KB_P**10, 32, 40, KB_P, 392, "whir", "thm_a2", 1, False,
         [(30,24,7,0,23,17,None,90,None), (27,17,4,0,23,13,None,53,None), (26,13,4,0,22,9,None,41,None)], 263),
        ("K24 P3 GL-E6 d<=2 WHIR (R0=1/128)",          GL_P**6, 64, 48, GL_P, 392, "whir", "thm_a2", 2, False,
         [(31,24,6,0,25,18,(7605*(1<<25))//8192,69,(2,42,2,3,105)), (31,18,5,0,26,13,(8105*(1<<26))//8192,40,(2,30,2,3,75)), (31,13,4,0,27,9,(8176*(1<<27))//8192,29,(2,22,2,3,55))], 263),
        ("K24 P3 p384_NTT J-WHIR (R0=1/128)",          P384_NTT, 384, 48, P384_NTT, 392, "whir", "thm_a2", 1, False,
         [(31,24,4,0,27,20,None,74,None), (31,20,5,0,26,15,None,48,None), (31,15,5,0,26,10,None,33,None)], 263),
        # --- K = 2^28 ---
        ("K28 P3 RS32-352 WHIR (R0=1/256, SUM)",       1<<352, 32, 44, 2, 392, "whir", "thm_a2", 1, False,
         [(36,28,7,0,29,21,None,65,None), (36,21,4,0,32,17,None,35,None), (36,17,4,0,32,13,None,28,None), (36,13,4,0,32,9,None,23,None)], 263),
        ("K28 P3 RS32-352 HybSTIR PCS (1/256, SUM)",   1<<352, 32, 44, 2, 392, "hybrid_stir", "thm_a2", 1, False,
         [(36,28,7,0,29,21,None,65,None), (36,21,4,0,32,17,None,35,None), (36,17,4,0,32,13,None,28,None), (36,13,4,0,32,9,None,23,None)], 262),
        ("K28 P3 RS32-352 WHIR (CDHZ25, 50B)",         1<<352, 32, 44, 2, 400, "whir", "cdhz25_shared", 1, False,
         [(36,28,7,0,29,21,None,67,None), (36,21,4,0,32,17,None,36,None), (36,17,4,0,32,13,None,29,None), (36,13,4,0,32,9,None,24,None)], 270),
        ("K28 P3 RS32-320 WHIR (R0=1/128, SUM)",       1<<320, 32, 40, 2, 392, "whir", "thm_a2", 1, False,
         [(35,28,7,0,28,21,None,75,None), (35,21,4,0,31,17,None,38,None), (35,17,4,0,31,13,None,30,None), (35,13,4,0,31,9,None,25,None)], 263),
        ("K28 P1 RS32-320 WHIR (R0=1/128, SUM)",       1<<320, 32, 40, 2, 392, "whir", "thm_a2", 1, False,
         [(35,28,7,0,28,21,None,75,None), (32,21,4,0,28,17,None,48,None), (31,17,4,0,27,13,None,38,None), (30,13,4,0,26,9,None,31,None)], 263),
        ("K28 P3 T_28 AG-WHIR  (R0=1/64, SUM)",        1<<352, 16, 44, 2, 392, "whir", "thm_a2", 1, False,
         [(34,28,8,1017600,28,22,(13887*(1<<28))//16384,96,None), (34,20,5,229632,34,20,(16230*(1<<34))//16384,39,None),
          (34,15,5,3968,34,15,(16358*(1<<34))//16384,28,None), (34,10,3,0,31,7,(16379*(1<<31))//16384,23,None)], 263),
        ("K28 P3 GL-E5 J-WHIR  (R0=1/64, SUM)",        GL_P**5, 64, 40, GL_P, 392, "whir", "thm_a2", 1, False,
         [(34,28,6,0,28,22,None,88,None), (34,22,4,0,30,18,None,44,None), (34,18,4,0,30,14,None,33,None), (34,14,5,0,29,9,None,27,None)], 263),
        ("K28 P3 p384_NTT J-WHIR (R0=1/64)",           P384_NTT, 384, 48, P384_NTT, 392, "whir", "thm_a2", 1, False,
         [(34,28,4,0,30,24,None,87,None), (34,24,4,0,30,20,None,53,None), (34,20,5,0,29,15,None,37,None), (34,15,5,0,29,10,None,28,None)], 263),
    ]
    results_by_label = {}
    for item in unfolded_champions:
        res = certify_unfolded(*item)
        results_by_label[res["label"]] = res
        qt = "CDHZ25" if item[7].startswith("cdhz") else ("A2-50B" if item[5] == 400 else "A2-49B")
        print(
            f"  {res['label']:44s} | {qt:7s} | {res['wc_kib']:6.2f} K | {res['exp_kib']:6.2f} K | "
            f"{res['iop_bits']:6.2f}b | {res['qrom_bits']:6.2f}b | {res['tot_q']:4d}"
        )

    # Key assertions verifying WHIR vs True-DegCor STIR inversions and Beyond-Johnson d<=2 STIR DegCor failures
    assert results_by_label["K20 P3 RS21-315 WHIR (R0=1/256, SUM)"]["wc_kib"] < results_by_label["K20 P3 RS21-315 HybSTIR PCS (1/256, SUM)"]["wc_kib"]
    assert results_by_label["K20 P3 GL-E5 J-WHIR  (R0=1/128, SUM)"]["wc_kib"] < results_by_label["K20 P3 GL-E5 UnivSTIR (R0=1/128, SUM)"]["wc_kib"]
    assert results_by_label["K28 P3 RS32-352 WHIR (R0=1/256, SUM)"]["wc_kib"] < 300.0
    gl6_stir_fail = certify_unfolded(
        "K20 P3 GL-E6 d<=2 UnivSTIR (DegCor FAIL)", GL_P**6, 64, 48, GL_P, 392, "stir", "thm_a2", 2, False,
        [(26,20,6,0,20,14,(7401*(1<<20))//8192,77,(2,42,2,3,105)), (26,14,3,0,23,11,(8099*(1<<23))//8192,41,(2,30,2,3,75)), (26,11,3,0,23,8,(8159*(1<<23))//8192,33,(2,22,3,4,82))],
        263, assert_pass=False,
    )
    p384_stir_fail = certify_unfolded(
        "K20 P3 p384_NTT d<=2 UnivSTIR (DegCor FAIL)", P384_NTT, 384, 48, P384_NTT, 392, "stir", "thm_a2", 2, False,
        [(27,20,4,0,23,16,7827063,67,(2,42,2,3,105)), (27,16,4,0,23,12,8252413,44,(2,42,3,4,158)), (27,12,4,0,23,8,8355131,33,(2,30,2,3,75))],
        263, assert_pass=False,
    )
    assert (not gl6_stir_fail["passed"]) and (not p384_stir_fail["passed"])
    print(f"\n  [TRUE DEGCOR AUDIT] Pure d<=2 STIR FAILS Q-128 on GL-E6 ({gl6_stir_fail['qrom_bits']:.2f}bQ, min edc={min(gl6_stir_fail['edc_bits']):.1f}b) "
          f"and p384_NTT ({p384_stir_fail['qrom_bits']:.2f}bQ, min edc={min(p384_stir_fail['edc_bits']):.1f}b); Pure WHIR passes cleanly!")

    print("\n" + "=" * 124)
    print("PART 3: CERTIFIED CRAMER-FOLDED WHIR vs TRUE-DEGCOR STIR AT TRUE Q-128 (KERNEL-SEPARATION LEAF WALL)")
    print("=" * 124)
    cramer_cases = [
        ("K20 KB-E9 Cramer-WHIR (279b, NON-SUCC!)",    KB_P**9,  4, 36, 392, 20, 8,
         [(2, 2, 128, 56, 100, 224, False), (2, 1, 64, 58, 100, 212, False), (3, 2, 32, 68, 100, 162, False), (4, 3, 32, 76, 100, 129, False), (5, 4, 16, 76, 100, 129, False)], "whir", "thm_a2"),
        ("K20 KB-E10 ICF-WHIR (s0=16, R0=1/64)",       KB_P**10, 4, 40, 392, 20, 8,
         [(6, 2, 16, 860, 1000, 92, True), (10, 5, 1, 965, 1000, 54, False), (14, 5, 1, 991, 1000, 39, False)], "whir", "thm_a2"),
        ("K20 KB-E10 ICF-WHIR (s0=32, R0=1/64)",       KB_P**10, 4, 40, 392, 20, 8,
         [(6, 2, 32, 905, 1000, 77, True), (10, 5, 1, 965, 1000, 54, False), (14, 5, 1, 991, 1000, 39, False)], "whir", "thm_a2"),
        ("K20 KB-E10 ICF-HybSTIR (s0=16, true DC)",    KB_P**10, 4, 40, 392, 20, 8,
         [(6, 2, 16, 860, 1000, 92, True), (10, 5, 1, 923, 1000, 71, False), (14, 5, 1, 991, 1000, 39, False)], "hybrid_stir", "thm_a2"),
        ("K20 GL-E5 CP-CF-WHIR (s0=32, R0=1/64)",      GL_P**5,  8, 40, 392, 20, 8,
         [(6, 2, 32, 905, 1000, 77, False), (10, 5, 1, 965, 1000, 54, False), (14, 5, 1, 991, 1000, 39, False)], "whir", "thm_a2"),
        ("K20 GL-E5 CP-CF-UnivSTIR (s0=32, true DC)",  GL_P**5,  8, 40, 392, 20, 8,
         [(6, 2, 32, 905, 1000, 77, False), (10, 5, 1, 921, 1000, 71, False), (14, 5, 1, 991, 1000, 39, False)], "stir", "thm_a2"),
        ("K24 KB-E10 ICF-WHIR (s0=32, R0=1/64)",       KB_P**10, 4, 40, 392, 24, 8,
         [(6, 2, 32, 905, 1000, 77, True), (10, 5, 1, 965, 1000, 54, False), (13, 5, 1, 987, 1000, 42, False), (15, 4, 1, 993, 1000, 37, False)], "whir", "thm_a2"),
        ("K24 KB-E10 ICF-HybSTIR (s0=32, true DC)",    KB_P**10, 4, 40, 392, 24, 8,
         [(6, 2, 32, 905, 1000, 77, True), (10, 5, 1, 880, 1000, 86, False), (13, 5, 1, 975, 1000, 50, False), (15, 4, 1, 990, 1000, 40, False)], "hybrid_stir", "thm_a2"),
    ]
    cramer_res = {}
    for item in cramer_cases:
        res = certify_cramer_folded(*item)
        cramer_res[res["label"]] = res
        print(
            f"  {res['label']:44s} | A2-49B  | {res['wc_kib']:6.2f} K | {res['exp_kib']:6.2f} K | "
            f"{res['iop_bits']:6.2f}b | {res['qrom_bits']:6.2f}b | {res['tot_q']:4d}"
        )
    assert cramer_res["K20 KB-E10 ICF-WHIR (s0=16, R0=1/64)"]["wc_kib"] < cramer_res["K20 KB-E10 ICF-HybSTIR (s0=16, true DC)"]["wc_kib"] - 30.0
    assert cramer_res["K20 GL-E5 CP-CF-WHIR (s0=32, R0=1/64)"]["wc_kib"] < cramer_res["K20 GL-E5 CP-CF-UnivSTIR (s0=32, true DC)"]["wc_kib"] - 30.0
    assert cramer_res["K24 KB-E10 ICF-WHIR (s0=32, R0=1/64)"]["wc_kib"] < cramer_res["K24 KB-E10 ICF-HybSTIR (s0=32, true DC)"]["wc_kib"] - 85.0

    print("\n" + "=" * 124)
    print(f"ALL FRONT 2 GLOBAL MINIMUM SCHEDULES ({len(unfolded_champions) + len(cramer_cases)}/{len(unfolded_champions) + len(cramer_cases)}) CERTIFIED IN {time.monotonic() - t0:.2f}s (0 errors, 0 warnings)!")
    print("=" * 124)


if __name__ == "__main__":
    main()
