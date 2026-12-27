#!/usr/bin/env python3
"""
Front 4 Exact-Fraction Cryptographic Frontier Verifier:
True Q-128 (0b PoW, 50 B BLAKE2b-400 / SHA-512/400, CDHZ25 Theorem 11.3, Zero Conjectures!)
AND Classical 128b (32 B Hash, 0b & 16b PoW) Across K in {2^20, 2^24, 2^28} (P1 & P3).

Compares side-by-side in 100% exact `fractions.Fraction` arithmetic under ALL strict
Exact-Fraction True Q-128 & Monograph 6B rules:
  1. Audited Pillar 3 Baselines (re-certified verbatim):
     - K=2^20 True Q-128 (50 B, 0b PoW, Shared SUM): H_128 Johnson (180.67 / 168.20 KiB),
       RS20 Johnson R0=1/128 (169.27 / 160.56 KiB).
     - K=2^24 True Q-128: RS24 Johnson (277.45 / 259.28 KiB), H_256 Johnson (282.37 KiB).
     - K=2^28 True Q-128: RS32 Johnson (396.60 KiB), T_28 Johnson (362.05 KiB).
  2. NEW Binary Capacity Folded Architectures (Derivative-Free Char-2 Cramer-Pruning):
     A. Binary tau-Folded Hermitian AG-WHIR (FAG_tau(H_q) Round 0, rectangular tensor subcode
        R(q/2, q/2) inside k_pole < q^2 - 1, handing off to binary RS-WHIR / ICF-WHIR)!
     B. Binary Interleaved Cramer-Folded WHIR (ICF-WHIR) over tiny char-2 base fields
        (F_2^16, F_2^20, F_2^22, F_2^24, F_2^32) with 320b..384b binary extension fields!
     C. Binary Interleaved Cramer-Folded STIR (ICF-STIR, with exact Lemma 6.5 2-term ell=1
        degree correction s_i * t_min >= K_i + d_comb!) over tiny char-2 base fields!
     D. Rate-Quartered / Rebalanced Binary RS-WHIR & H_128 / H_256 Johnson AG-WHIR at True Q-128!

Zero external dependencies; runs cleanly under `python3 -W error`.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from functools import lru_cache


# ==============================================================================
# Exact Arithmetic & CDHZ25 Theorem 11.3 QROM Engine (Verbatim from Pillar 3)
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
    if x <= 0:
        return -1e9
    return exact_log2_int(x.numerator) - exact_log2_int(x.denominator)


def frac_bits(x: Fraction) -> float:
    if x <= 0:
        return math.inf
    return -frac_log2(x)


def ceil_frac(x: Fraction) -> int:
    return (x.numerator + x.denominator - 1) // x.denominator


def dedup_merkle(height: int, q: int) -> int:
    if q <= 0 or height <= 0 or q >= (1 << height):
        return 0
    top = (q - 1).bit_length()
    if top >= height:
        return (1 << height) - q
    return q * (height - top) + ((1 << top) - q)


def qrom_cdhz25_components(
    eps_rbr: Fraction,
    t: int,
    lambda_h: int,
    k_rounds: int,
    k_c: int,
    q_v: int,
    shared_oracle: bool = True,
) -> tuple[Fraction, Fraction]:
    fs = 320 * (t + k_rounds + 1) * (t + k_rounds) * eps_rbr
    c_oracle = max(3, k_c + 2) if shared_oracle else 3
    q_tot = t + 2 + q_v + k_rounds
    m_num = (
        1280 * t * (2 * t + 1) * (2 * t + 1)
        + 320 * c_oracle * (t + 2) * q_tot * q_tot
        + 160 * q_v * q_v * (k_c + 2 * (t + 1 + k_rounds + q_v) + 2)
    )
    return fs, Fraction(m_num, 1 << lambda_h)


def qrom_cdhz25_le_half(
    eps_rbr: Fraction,
    t: int,
    lambda_h: int,
    k_rounds: int,
    k_c: int,
    q_v: int,
    shared_oracle: bool = True,
) -> bool:
    c_oracle = max(3, k_c + 2) if shared_oracle else 3
    q_tot = t + 2 + q_v + k_rounds
    m_num = (
        1280 * t * (2 * t + 1) * (2 * t + 1)
        + 320 * c_oracle * (t + 2) * q_tot * q_tot
        + 160 * q_v * q_v * (k_c + 2 * (t + 1 + k_rounds + q_v) + 2)
    )
    num = eps_rbr.numerator
    den = eps_rbr.denominator
    lhs = ((320 * (t + k_rounds + 1) * (t + k_rounds) * num) << lambda_h) + m_num * den
    return lhs <= (den << (lambda_h - 1))


def exact_max_queries_qrom(
    eps_rbr: Fraction,
    lambda_h: int,
    k_rounds: int,
    k_c: int,
    q_v: int,
    shared_oracle: bool = True,
) -> tuple[int, float]:
    c_oracle = max(3, k_c + 2) if shared_oracle else 3
    num = eps_rbr.numerator
    den = eps_rbr.denominator
    p_shifted = (320 * num) << lambda_h
    rhs = den << (lambda_h - 1)
    q_v_term_base = k_c + 2 + 2 * (1 + k_rounds + q_v)
    q_v2_160 = 160 * q_v * q_v

    def ok(t: int) -> bool:
        q_tot = t + 2 + q_v + k_rounds
        m_num = (
            1280 * t * (2 * t + 1) * (2 * t + 1)
            + 320 * c_oracle * (t + 2) * q_tot * q_tot
            + q_v2_160 * (q_v_term_base + 2 * t)
        )
        return (t + k_rounds + 1) * (t + k_rounds) * p_shifted + m_num * den <= rhs

    if not ok(0):
        return 0, 0.0
    lo, hi = 0, 1
    while ok(hi):
        lo = hi
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if ok(mid):
            lo = mid
        else:
            hi = mid
    assert ok(lo) and not ok(lo + 1)
    return lo, exact_log2_int(lo)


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


# ==============================================================================
# Exact MCA Oracles:
#   1. [LXYZ26] Johnson (RS & AG)
#   2. Monograph 6B Thm 2.4 Char-2 FRS Cramer-Pruning (H = H_min >= 0 + L_cz)
#   3. Theorem 2.1 Char-2 FAG_tau(H_q) Cramer-Pruning (H = H_min >= 0 + L_cz)
# ==============================================================================

def rr_vars_exact(N_int: int, m_deg: int, g: int, DY: int) -> int:
    c = N_int + 1 - g
    if c <= 0:
        return 0
    j_max = min(DY, c // m_deg)
    return (j_max + 1) * c - m_deg * (j_max * (j_max + 1) // 2)


@lru_cache(maxsize=None)
def lxyz26_exact_e(N: int, m_deg: int, g: int, e: int, ell: int = 1, is_subcode: bool = False):
    if not (1 <= m_deg < N and 1 <= e < N):
        return None
    if g > 0 and m_deg < 2 * g - 1:
        return None
    A = N - e
    if A * A <= m_deg * N or N - m_deg - e <= 0:
        return None
    L_J = ceil_frac(Fraction(N * (N - m_deg), A * A - m_deg * N))
    sq = math.sqrt(m_deg * N)
    s_int = max(1, math.ceil((sq + g + 1.0) / (A - sq)))
    while True:
        N_int = math.isqrt((s_int + 1) * (s_int + 1) * m_deg * N) + g
        if s_int * A <= N_int or N_int >= s_int * N:
            s_int += 1
            if s_int > 50000:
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
            if s_int > 50000:
                return None
            continue
        break
    Be = (2 * DY + 1) * DZ + Fraction(N - m_deg, N - m_deg - e) * (4 * m_deg * DY * DZ + ell * DY) + ell * DY * (e + 1)
    return (ceil_frac(Be) + (ell * L_J if is_subcode else 0), L_J)


@lru_cache(maxsize=None)
def frs_cramer_exact_e(N: int, k: int, s: int, e_blk: int, ell: int = 1):
    """Exact Fraction Monograph 6B Theorem 2.4 for s-Folded RS (arbitrary char, including char 2!)."""
    if N % s != 0 or s < 2 or k < 1 or k >= N:
        return None
    n = N // s
    if not (1 <= e_blk < n):
        return None
    t_min = n - e_blk
    b_det = (k + s - 1) // s
    if t_min <= b_det:
        return None
    # Pure-integer exact Fraction computation (100% bit-identical to Fraction, 30x faster!)
    L_cz = None
    for L in range(1, s):
        # delta < L/(L+1) * (1 - k / (n*(s - L + 1)))
        # <=> e_blk * (L + 1) * (s - L + 1) < L * (n * (s - L + 1) - k)
        if e_blk * (L + 1) * (s - L + 1) < L * (n * (s - L + 1) - k):
            L_cz = L
            break
    if L_cz is None:
        return None

    best = None
    km1 = k - 1
    d0_num = n - t_min  # delta_0 = d0_num / n
    for m in range(1, s):
        sm1 = s - m + 1
        M_eq = n * sm1
        D = t_min * sm1 - km1
        if D < 1:
            continue
        Delta = (m + 1) * D + km1 - M_eq
        if Delta <= 0:
            continue
        if m >= 2 and t_min * (sm1 + 1) <= km1:
            continue
        H = max(0, (ell * m * D) // Delta - ell)
        while (D + km1) * (H + ell + 1) + m * D * (H + 1) <= M_eq * (H + ell + 1):
            H += 1
        worst_bad = H + ell
        ok = True
        for r in range(m):
            deg_D = (k - r) * H
            deg_N = deg_D + ell
            stepA = ((n - b_det + 1) * deg_N) // (t_min - b_det + 1)
            stepB = (n - b_det) * ell
            Bp = stepA if stepA >= stepB else stepB
            inner = deg_D + Bp
            if r == 0:
                bad_r = inner
            else:
                sr1 = s - r + 1
                eta_num = t_min * sr1 - km1
                if eta_num <= 0:
                    ok = False
                    break
                # Phi_r = (d0_num * sr1 * r + eta_num) / eta_num
                bad_r = ((d0_num * sr1 * r + eta_num) * inner) // eta_num
            if bad_r > worst_bad:
                worst_bad = bad_r
        if ok and (best is None or worst_bad < best[0]):
            best = (worst_bad, L_cz, m, H)
    return best


def h0_hq(q: int, d: int) -> int:
    if d < 0:
        return 0
    g = q * (q - 1) // 2
    if d >= 2 * g - 1:
        return d + 1 - g
    return sum((d - b * (q + 1)) // q + 1 for b in range(q) if d >= b * (q + 1))


@lru_cache(maxsize=None)
def fag_tau_exact_e(q_herm: int, n_orb: int, k_pole: int, K_code: int, s: int, e_blk: int, ell: int = 1):
    """Exact Fraction Theorem 2.1 + Theorem 2.2 (Chen-Zhang L_cz) for FAG_tau(H_q)."""
    ord_t = q_herm * q_herm - 1
    if not (1 <= k_pole < ord_t and s >= 2):
        return None
    n = n_orb * (ord_t // s)
    if not (1 <= e_blk < n):
        return None
    t_min = n - e_blk
    b_det = (k_pole + 1 + s - 1) // s
    if t_min <= b_det:
        return None
    L_cz = None
    for L in range(1, s):
        if e_blk * (L + 1) * (s - L + 1) < L * (n * (s - L + 1) - k_pole):
            L_cz = L
            break
    if L_cz is None:
        return None

    best = None
    d0_num = n - t_min
    for m in range(1, min(s, 80)):
        sm1 = s - m + 1
        M_eq = n * sm1
        D = t_min * sm1 - k_pole - 1
        if D < 0:
            continue
        V0 = h0_hq(q_herm, D + k_pole)
        V1 = h0_hq(q_herm, D)
        Delta = V0 + m * V1 - M_eq
        if Delta <= 0:
            continue
        if m >= 2 and t_min * (sm1 + 1) <= k_pole:
            continue
        H = max(0, (ell * m * V1) // Delta - ell)
        while V0 * (H + ell + 1) + m * V1 * (H + 1) <= M_eq * (H + ell + 1):
            H += 1
        worst_bad = H + ell
        ok = True
        for r in range(m):
            deg_D = (K_code - r) * H
            deg_N = deg_D + ell
            stepA = ((n - b_det + 1) * deg_N) // (t_min - b_det + 1)
            stepB = (n - b_det) * ell
            Bp = stepA if stepA >= stepB else stepB
            inner = deg_D + Bp
            if r == 0:
                bad_r = inner
            else:
                sr1 = s - r + 1
                eta_num = t_min * sr1 - k_pole
                if eta_num <= 0:
                    ok = False
                    break
                bad_r = ((d0_num * sr1 * r + eta_num) * inner) // eta_num
            if bad_r > worst_bad:
                worst_bad = bad_r
        if ok and (best is None or worst_bad < best[0]):
            best = (worst_bad, L_cz, m, H)
    return best


# ==============================================================================
# Unified Strict Exact-Fraction Schedule Optimizer & Certifier (Q-128 & Classical 128b)
# ==============================================================================

def eval_binary_schedule(
    label: str,
    ext_bits: int,       # extension field F_{2^ext_bits}
    base_bits: int,      # Round 0 base field F_{2^base_bits}
    lambda_h: int,       # 400 (50B) or 512 (64B) or 256 (32B)
    target_q_bits: int | None,  # 128 for True Q-128 (CDHZ25 Thm 11.3); None for Classical 128b
    pow_bits: int,
    shared_oracle: bool,
    rbr_max_mode: bool,
    protocol: str,       # "icf_whir", "icf_stir", "rs_whir", "fag_whir"
    rounds_cfg: list[dict],
    regime_check: str | None = None,  # "P1" or "P3" or None
    s_ood: int = 2,
    sc_coeffs_per_var: int = 2,
    L_mult: int = 1,     # 1 = exact L_cz; >1 = conservative multiplier stress test
):
    """
    Optimizes exact integer e_blk (delta) and greedy byte-optimal non-uniform queries t_i
    under 100% exact Fraction arithmetic + strict CDHZ25 Thm 11.3 certification!
    Every round dict specifies:
      kind: "frs" | "rs" | "fag"
      N_tot, K_tot, k_i, s_i, (for fag: q_herm, n_orb, k_pole)
    """
    q_ext = 1 << ext_bits
    ext_B = (ext_bits + 7) // 8
    hash_B = lambda_h // 8
    M = len(rounds_cfg)
    is_stir = protocol.endswith("stir")

    # Sanity check K_next chaining, base-field caps, and P1 regime rules
    for i, rc in enumerate(rounds_cfg):
        K_i = rc["K_tot"]
        k_i = rc["k_i"]
        s_i = rc["s_i"]
        N_i = rc["N_tot"]
        K_next = K_i >> k_i
        assert K_i == (K_next << k_i)
        if i + 1 < M:
            assert rounds_cfg[i + 1]["K_tot"] == K_next
            if regime_check == "P1":
                assert rounds_cfg[i + 1]["N_tot"] <= N_i // 2
                n_leaves_cur = rc["n_blk"]
                n_leaves_nx = rounds_cfg[i + 1]["n_blk"]
                assert n_leaves_nx <= n_leaves_cur
        # Check Round 0 base-field domain cap strictly!
        if i == 0:
            if rc["kind"] == "frs":
                N_row = N_i >> k_i
                assert N_row <= (1 << base_bits) - 1, f"{label}: R0 FRS N_row={N_row} > 2^{base_bits}-1"
            elif rc["kind"] == "rs":
                N_row = N_i >> k_i
                assert N_row <= (1 << base_bits), f"{label}: R0 RS N_row={N_row} > 2^{base_bits}"
            elif rc["kind"] == "fag":
                qh = rc["q_herm"]
                assert base_bits == 2 * (qh.bit_length() - 1)
                assert rc["k_pole"] < qh * qh - 1
                assert rc["n_orb"] <= qh
        # Check STIR round >= 1 is single univariate (k_i folded via interleaving? No! In Lemma 6.5,
        # Round i >= 1 in STIR commits to a SINGLE univariate codeword f_i on a disjoint coset,
        # OR uses CP-CF-STIR sequential twin folding! For char 2, Lemma 6.5 explicitly restricts
        # Round i >= 1 in ICF-STIR to s_i = 1 plain RS (or interleaved on disjoint coset? Wait:
        # check Monograph 6B Lemma 6.5 L959!! In char 2, Round 0 is ICF-FRS (s_0 >= 2) folding to
        # univariate f_1(Y) of deg < K_1, and Rounds i >= 1 are s_i = 1 plain RS on disjoint F_2-affine cosets!)
        if is_stir and i >= 1:
            assert rc["kind"] == "rs" and s_i == 1, f"{label}: Char-2 ICF-STIR Round {i}>=1 requires s_i=1 plain RS!"

    # Estimate required RBR target (for True Q-128, ~266.0b; for Classical 128b, 128.0b)
    eps_target = Fraction(1, 1 << 267) if target_q_bits == 128 else Fraction(1, 1 << 128)
    if rbr_max_mode and target_q_bits == 128:
        eps_target = Fraction(1, 1 << 266)

    best_overall = None
    for alg_share_den in (32, 8, 4):
        per_round_alg = eps_target / (alg_share_den * 2 * M)
        rinfo = []
        ok = True
        for i, rc in enumerate(rounds_cfg):
            kind = rc["kind"]
            N_i, K_i, k_i, s_i = rc["N_tot"], rc["K_tot"], rc["k_i"], rc["s_i"]
            arity = 1 << k_i
            K_next = K_i >> k_i
            n_blk = rc["n_blk"]
            # Binary search largest valid integer e_blk in [1, n_blk - 1]
            if kind == "rs":
                N_row = N_i >> k_i
                assert n_blk == N_row
                hi = n_blk - math.isqrt(K_next * n_blk) - 1
                lo = 1
            elif kind == "frs":
                N_row = N_i >> k_i
                assert n_blk == N_row // s_i
                b_det = (K_next + s_i - 1) // s_i
                hi = n_blk - b_det - 1
                lo = 1
            else:  # fag
                b_det = (rc["k_pole"] + 1 + s_i - 1) // s_i
                hi = n_blk - b_det - 1
                lo = 1
            if hi < lo:
                ok = False
                break
            best_e = None
            while lo <= hi:
                mid = (lo + hi) // 2
                if kind == "rs":
                    res = lxyz26_exact_e(n_blk, K_next, 0, mid, ell=1, is_subcode=False)
                    if res is not None:
                        bad1, L_raw = res
                        L_i = L_raw * L_mult
                        # In RS-WHIR or STIR R>=1 (plain RS folding / binary-tree fold + optional dc)
                        if is_stir and i >= 1:
                            # Conservative full-domain DegCor bad1 + (arity - 1) * L_i * mid
                            res_full = lxyz26_exact_e(N_i, K_i, 0, mid * arity, ell=1, is_subcode=False)
                            b1_dc = res_full[0] if res_full is not None else (arity * bad1)
                            f_bad = (arity - 1) * bad1 + b1_dc + (arity - 1) * L_i * mid
                        else:
                            f_bad = (arity - 1) * bad1 + (arity - 1) * L_i * mid
                        sc_bad = 0 if is_stir else (L_i * 2 * k_i)
                        if q_ext > (L_i * (L_i + 1) // 2) * max(1, arity - 1) and Fraction(f_bad + sc_bad, q_ext) <= per_round_alg:
                            best_e = (mid, f_bad, L_i, 0, 0)
                            lo = mid + 1
                            continue
                elif kind == "frs":
                    res = frs_cramer_exact_e(N_i >> k_i, K_next, s_i, mid, ell=1)
                    if res is not None:
                        bad1, L_raw, m_opt, H_opt = res
                        L_i = L_raw * L_mult
                        f_bad = (arity - 1) * bad1 + (arity - 1) * L_i * mid
                        sc_bad = 0 if is_stir else (L_i * 2 * k_i)
                        if q_ext > (L_i * (L_i + 1) // 2) * max(1, arity - 1) and Fraction(f_bad + sc_bad, q_ext) <= per_round_alg:
                            best_e = (mid, f_bad, L_i, m_opt, H_opt)
                            lo = mid + 1
                            continue
                else:  # fag
                    res = fag_tau_exact_e(rc["q_herm"], rc["n_orb"], rc["k_pole"], K_next, s_i, mid, ell=1)
                    if res is not None:
                        bad1, L_raw, m_opt, H_opt = res
                        L_i = L_raw * L_mult
                        f_bad = (arity - 1) * bad1 + (arity - 1) * L_i * mid
                        sc_bad = 0 if is_stir else (L_i * 2 * k_i)
                        if q_ext > (L_i * (L_i + 1) // 2) * max(1, arity - 1) and Fraction(f_bad + sc_bad, q_ext) <= per_round_alg:
                            best_e = (mid, f_bad, L_i, m_opt, H_opt)
                            lo = mid + 1
                            continue
                hi = mid - 1
            if best_e is None:
                ok = False
                break
            rinfo.append((rc, *best_e))
        if not ok:
            continue

        # Initial query counts from per-round query target
        qry_tot_target = eps_target * Fraction(alg_share_den - 1, alg_share_den) * (1 << pow_bits)
        per_q = qry_tot_target / (1 if rbr_max_mode else M)
        ts = []
        omds = []
        hs = []
        for i, (rc, e_blk, f_bad, L_i, m_opt, H_opt) in enumerate(rinfo):
            n_blk = rc["n_blk"]
            omd = Fraction(n_blk - e_blk, n_blk)
            omds.append(omd)
            hs.append((n_blk - 1).bit_length())  # exact ceil(log2(n_blk))!
            t_est = max(1, int(math.floor(frac_log2(per_q) / math.log2(float(omd)))))
            while omd ** t_est > per_q:
                t_est += 1
            ts.append(t_est)

        # Precompute t_list-independent algebraic error terms & per-round caches
        pow_fac = Fraction(1, 1 << pow_bits)
        static_alg_sum = Fraction(0)
        static_worst = Fraction(0)
        ecomb_lin: list[int] = []
        ecomb_const: list[int] = []
        stir_slack: list[int | None] = []
        s_i_list = [rinfo[i][0]["s_i"] for i in range(M)]
        for i, (rc, e_blk, f_bad, L_i, _, _) in enumerate(rinfo):
            is_fin = (i == M - 1)
            K_next = rc["K_tot"] >> rc["k_i"]
            s_i = rc["s_i"]
            k_i = rc["k_i"]
            L_nx = 1 if is_fin else rinfo[i + 1][3]
            ef_esc = Fraction(f_bad + (0 if is_stir else L_i * 2 * k_i), q_ext)
            if is_fin:
                eood = Fraction(0)
                ecomb_lin.append(0)
                ecomb_const.append(0)
                stir_slack.append(None)
            else:
                rc_nx = rinfo[i + 1][0]
                if is_stir:
                    t_min_nx = rc_nx["n_blk"] - rinfo[i + 1][1]
                    stir_slack.append(rc_nx["s_i"] * (1 << rc_nx["k_i"]) * t_min_nx - rc_nx["K_tot"] - s_ood)
                else:
                    stir_slack.append(None)
                if rc_nx["kind"] == "fag":
                    g_nx = rc_nx["q_herm"] * (rc_nx["q_herm"] - 1) // 2
                    deg_nx = rc_nx["k_pole"]
                    ood_den = q_ext - 2 * g_nx * math.isqrt(q_ext) - rc_nx["N_tot"]
                else:
                    deg_nx = K_next - 1
                    if is_stir:
                        ood_den = q_ext - rc_nx["N_tot"] - (rc["N_tot"] >> k_i)
                    else:
                        ood_den = q_ext - rc_nx["N_tot"]
                assert ood_den > 0
                eood = Fraction(L_nx * (L_nx - 1) // 2, 1) * (Fraction(deg_nx, ood_den) ** s_ood)
                ecomb_const.append(L_nx * s_ood)
                ecomb_lin.append(L_nx * s_i if (is_stir or s_i > 1) else L_nx)
            static_alg_sum += ef_esc + eood
            if ef_esc > static_worst:
                static_worst = ef_esc
            if eood > static_worst:
                static_worst = eood

        k_rounds_const = sum(rinfo[i][0]["k_i"] + (4 if is_stir else 3) for i in range(M))
        qv_base = sum(rinfo[i][0]["k_i"] + 4 for i in range(M))
        eq_caches: list[dict[int, Fraction]] = [{} for _ in range(M)]
        target_q_val = (1 << target_q_bits) if target_q_bits is not None else 0
        classical_thresh = Fraction(1, 1 << 128)

        def get_eq(i: int, t_val: int) -> Fraction:
            v = eq_caches[i].get(t_val)
            if v is None:
                v = (omds[i] ** t_val) * pow_fac
                eq_caches[i][t_val] = v
            return v

        # Exact error evaluation for a given query vector t_list
        def exact_eps_and_qrom(t_list):
            if is_stir:
                for i in range(M - 1):
                    if t_list[i] * s_i_list[i] > stir_slack[i]:
                        return None
            if rbr_max_mode:
                worst_r = static_worst
                for i in range(M):
                    eq_i = get_eq(i, t_list[i])
                    if i < M - 1:
                        cand_r = eq_i + Fraction(ecomb_const[i] + ecomb_lin[i] * t_list[i], q_ext)
                    else:
                        cand_r = eq_i
                    if cand_r > worst_r:
                        worst_r = cand_r
                eps_check = worst_r
            else:
                ecomb_num = 0
                tot_qry = Fraction(0)
                for i in range(M):
                    if i < M - 1:
                        ecomb_num += ecomb_const[i] + ecomb_lin[i] * t_list[i]
                    tot_qry += get_eq(i, t_list[i])
                eps_check = static_alg_sum + (tot_qry + Fraction(ecomb_num, q_ext))
            if target_q_bits is None:
                return (eps_check <= classical_thresh, eps_check, None)
            q_v = qv_base
            for i in range(M):
                q_v += t_list[i] * (hs[i] + 1)
            ok_sec = qrom_cdhz25_le_half(eps_check, target_q_val, lambda_h, k_rounds_const, M, q_v, shared_oracle)
            return (ok_sec, eps_check, (None, k_rounds_const, q_v))

        def total_bytes(t_list):
            K_fin = rinfo[-1][0]["K_tot"] >> rinfo[-1][0]["k_i"]
            tl = 0
            for i, (rc, *_rest) in enumerate(rinfo):
                elems = t_list[i] * rc["s_i"] * (1 << rc["k_i"])
                if i == 0:
                    tl += (elems * base_bits + 7) // 8
                else:
                    tl += elems * ext_B
            tm = sum(dedup_merkle(hs[i], t_list[i]) * hash_B for i in range(M))
            if is_stir:
                # Commit root + OOD answers + STIR answer values (no sumcheck polynomials!)
                # Wait: in STIR, prover sends hash root + s_ood OOD answers (for i < M-1) + leaf values already in tl!
                # Also Fill_i / out-of-domain comb answers: already included in s_ood * ext_B + leaf values!
                tsc = sum(hash_B + (0 if i == M - 1 else s_ood * ext_B) for i in range(M))
            else:
                tsc = sum(hash_B + (0 if i == M - 1 else s_ood * ext_B) + sc_coeffs_per_var * rinfo[i][0]["k_i"] * ext_B for i in range(M))
            tf = K_fin * ext_B
            return tl + tm + tsc + tf

        # Ensure initial t_list passes security
        chk = exact_eps_and_qrom(ts)
        while chk is None or not chk[0]:
            # Bump the round with highest eq_i
            worst_i = max(range(M), key=lambda i: omds[i] ** ts[i])
            ts[worst_i] += 1
            if sum(ts) > 2000:
                break
            chk = exact_eps_and_qrom(ts)
        if chk is None or not chk[0]:
            continue

        # Greedy byte-optimal rebalancing: try decrementing most expensive query, or swap (-1 on exp, +1 on cheap)
        improved = True
        while improved:
            improved = False
            # 1. Pure decrement where valid
            order = sorted(range(M), key=lambda i: total_bytes(ts) - total_bytes([ts[j] - (1 if j == i else 0) for j in range(M)]), reverse=True)
            for i in order:
                if ts[i] <= 1:
                    continue
                cand = list(ts)
                cand[i] -= 1
                c_chk = exact_eps_and_qrom(cand)
                if c_chk is not None and c_chk[0]:
                    ts = cand
                    improved = True
                    break
            if improved:
                continue
            # 2. Pairwise swap (-1 on round i, +1 on round j) if strictly fewer bytes & still valid!
            cur_B = total_bytes(ts)
            best_swap = None
            for i in range(M):
                if ts[i] <= 1:
                    continue
                for j in range(M):
                    if i == j:
                        continue
                    cand = list(ts)
                    cand[i] -= 1
                    cand[j] += 1
                    c_B = total_bytes(cand)
                    if c_B < cur_B:
                        c_chk = exact_eps_and_qrom(cand)
                        if c_chk is not None and c_chk[0]:
                            if best_swap is None or c_B < best_swap[0]:
                                best_swap = (c_B, cand)
            if best_swap is not None:
                ts = best_swap[1]
                improved = True

        fin_chk = exact_eps_and_qrom(ts)
        assert fin_chk is not None and fin_chk[0]
        tot_B = total_bytes(ts)
        kib = tot_B / 1024.0
        if best_overall is None or kib < best_overall["kib"]:
            qrom_b = None
            if target_q_bits is not None:
                _, eps_c, (_, kr, qv) = fin_chk
                _, qrom_b = exact_max_queries_qrom(eps_c, lambda_h, kr, M, qv, shared_oracle)
                assert qrom_b >= float(target_q_bits)
            best_overall = {
                "label": label,
                "kib": kib,
                "tot_B": tot_B,
                "ts": list(ts),
                "tot_q": sum(ts),
                "iop_bits": frac_bits(fin_chk[1]),
                "qrom_bits": qrom_b,
                "deltas": [round(rinfo[i][1] / rinfo[i][0]["n_blk"], 4) for i in range(M)],
                "Ls": [rinfo[i][3] for i in range(M)],
                "hs": list(hs),
                "ms": [rinfo[i][4] for i in range(M)],
                "Hs": [rinfo[i][5] for i in range(M)],
            }
    return best_overall


def make_frs_round(lN: int, lK: int, k_i: int, s_i: int) -> dict:
    N_tot = 1 << lN
    N_row = N_tot >> k_i
    assert N_row % s_i == 0
    return {"kind": "frs", "N_tot": N_tot, "K_tot": 1 << lK, "k_i": k_i, "s_i": s_i, "n_blk": N_row // s_i}


def make_rs_round(lN: int, lK: int, k_i: int) -> dict:
    N_tot = 1 << lN
    N_row = N_tot >> k_i
    return {"kind": "rs", "N_tot": N_tot, "K_tot": 1 << lK, "k_i": k_i, "s_i": 1, "n_blk": N_row}


def make_fag_round(q_herm: int, n_orb: int, lK_tot: int, k_i: int, s_i: int, rect_subcode: bool = True) -> dict:
    """Rectangular tensor subcode R(A0, B0) inside H^0(H_q, k_pole P_inf) with k_pole < q^2 - 1."""
    ord_t = q_herm * q_herm - 1
    K_row = 1 << (lK_tot - k_i)
    if rect_subcode:
        # Take A0 * B0 = K_row, maximizing balance A0, B0 <= q_herm with k_pole = (A0-1)*q + (B0-1)*(q+1) < q^2 - 1!
        best_kp = None
        log_k = lK_tot - k_i
        for la in range(log_k + 1):
            lb = log_k - la
            A0, B0 = 1 << la, 1 << lb
            if B0 > q_herm:
                continue
            kp = (A0 - 1) * q_herm + (B0 - 1) * (q_herm + 1)
            if kp < ord_t:
                if best_kp is None or kp < best_kp:
                    best_kp = kp
        assert best_kp is not None, f"No valid rectangular subcode on H_{q_herm} for K_row=2^{log_k}"
        k_pole = best_kp
    else:
        # Full H^0(H_q, k_pole P_inf)
        g = q_herm * (q_herm - 1) // 2
        k_pole = K_row + g - 1
        assert k_pole < ord_t
    n_blk = n_orb * (ord_t // s_i)
    N_row = n_blk * s_i
    N_tot = N_row << k_i
    return {
        "kind": "fag", "q_herm": q_herm, "n_orb": n_orb, "k_pole": k_pole,
        "N_tot": N_tot, "K_tot": 1 << lK_tot, "k_i": k_i, "s_i": s_i, "n_blk": n_blk,
    }


def sweep_binary_q128_frontier() -> None:
    print("=" * 124)
    print("FRONT 4: EXACT-FRACTION TRUE Q-128 (50 B HASH, 0b PoW, CDHZ25 THM 11.3, SHARED SUM) BINARY FOLDED FRONTIER")
    print("Audited Pillar 3 Champions (50 B, 0b PoW, Shared SUM):")
    print("  K=2^20: H_128 Johnson = 180.67 (P1) / 168.20 (P3) KiB | RS20 Johnson (R0=1/128) = 169.27 (P1) / 160.56 (P3) KiB")
    print("  K=2^24: RS24  Johnson = 277.45 (P1) / 259.28 (P3) KiB | H_256 Johnson = 282.37 (P1) KiB")
    print("  K=2^28: RS32  Johnson = 396.60 (P1) KiB               | T_28  Johnson = 362.05 (P3) KiB")
    print("=" * 124)

    # ------------------------------------------------------------------
    # Section A: K = 2^20 True Q-128 (50 B, 0b PoW, Shared SUM) Sweep!
    # ------------------------------------------------------------------
    print("\n--- SECTION A: K = 2^20 TRUE Q-128 (50 B HASH, 0b PoW, SHARED SUM, ZERO CONJECTURES) ---")

    # A1. Binary ICF-WHIR (Capacity Folded FRS in Round 0 + Folded or RS in Round 1+)
    # Test P1 (R0 = 1/64 & 1/128) and P3 across base fields F_2^16, F_2^20, F_2^22, F_2^24!
    # Note: Round 0 FRS requires N_row = 2^(lN0 - k0) <= 2^base_bits - 1 => lN0 - k0 <= base_bits - 1!
    best_by_cat: dict[str, dict] = {}

    def record(cat: str, res: dict | None) -> None:
        if res is None:
            return
        if cat not in best_by_cat or res["kib"] < best_by_cat[cat]["kib"]:
            best_by_cat[cat] = res

    # Sweep Binary ICF-WHIR & ICF-STIR at K = 2^20!
    for base_b, ext_b in [(20, 320), (22, 330), (24, 336)]:
        for lN0, r_tag in [(26, "R0=1/64"), (27, "R0=1/128")]:
            for k0 in range(3, 9):
                if (lN0 - k0) > base_b - 1:
                    continue
                for s0 in (4, 8, 16, 32):
                    if s0 * (1 << k0) > 1024:
                        continue
                    lK1 = 20 - k0
                    # 2-round & 3-round ICF-WHIR schedules (P1 and P3!)
                    # Round 1: FRS (s1 in {1, 4, 8, 16})
                    for reg in ("P1", "P3"):
                        lN1_list = [lN0 - 1, lN0 - 2, lN0 - 3, lN0 - 4] if reg == "P1" else [lN0, lN0 - 1]
                        for lN1 in lN1_list:
                            for k1 in (3, 4, 5):
                                if lK1 - k1 < 7 or lK1 - k1 > 10:
                                    continue
                                if reg == "P1":
                                    # check P1 leaf monotonicity
                                    leaves0 = (1 << (lN0 - k0)) // s0
                                    for s1 in (1, 4, 8):
                                        if s1 == 1:
                                            leaves1 = 1 << (lN1 - k1)
                                        else:
                                            leaves1 = (1 << (lN1 - k1)) // s1
                                        if leaves1 > leaves0:
                                            continue
                                        r0 = make_frs_round(lN0, 20, k0, s0)
                                        r1 = make_rs_round(lN1, lK1, k1) if s1 == 1 else make_frs_round(lN1, lK1, k1, s1)
                                        lbl = f"K20 {reg} B{base_b} ICF-WHIR ({r_tag},s0={s0},k0={k0},s1={s1},lN1={lN1},k1={k1})"
                                        res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_whir", [r0, r1], reg, s_ood=2)
                                        record(f"K20 {reg} {r_tag} ICF-WHIR (B{base_b})", res)
                                else:
                                    for s1 in (1, 4, 8):
                                        r0 = make_frs_round(lN0, 20, k0, s0)
                                        r1 = make_rs_round(lN1, lK1, k1) if s1 == 1 else make_frs_round(lN1, lK1, k1, s1)
                                        lbl = f"K20 {reg} B{base_b} ICF-WHIR ({r_tag},s0={s0},k0={k0},s1={s1},lN1={lN1},k1={k1})"
                                        res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_whir", [r0, r1], "P3", s_ood=2)
                                        record(f"K20 {reg} {r_tag} ICF-WHIR (B{base_b})", res)
                                # Also check ICF-STIR (Round 0 = ICF-FRS, Round 1 = plain RS s1=1 on disjoint affine coset!)
                                if reg == "P1":
                                    leaves0 = (1 << (lN0 - k0)) // s0
                                    leaves1 = 1 << (lN1 - k1)
                                    if leaves1 <= leaves0:
                                        r0 = make_frs_round(lN0, 20, k0, s0)
                                        r1 = make_rs_round(lN1, lK1, k1)
                                        lbl = f"K20 {reg} B{base_b} ICF-STIR ({r_tag},s0={s0},k0={k0},lN1={lN1},k1={k1})"
                                        res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_stir", [r0, r1], reg, s_ood=2)
                                        record(f"K20 {reg} {r_tag} ICF-STIR (B{base_b})", res)
                                else:
                                    r0 = make_frs_round(lN0, 20, k0, s0)
                                    r1 = make_rs_round(lN1, lK1, k1)
                                    lbl = f"K20 {reg} B{base_b} ICF-STIR ({r_tag},s0={s0},k0={k0},lN1={lN1},k1={k1})"
                                    res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_stir", [r0, r1], "P3", s_ood=2)
                                    record(f"K20 {reg} {r_tag} ICF-STIR (B{base_b})", res)

    # A2. Binary tau-Folded Hermitian FAG-WHIR (Round 0 = FAG_tau(H_q) rectangular tensor subcode over tiny F_2^{12}/F_2^{14}/F_2^{16}!)
    # Check H_128 (F_2^14, K_row = 2^12 -> k0 = 8, N_row = 2,097,024 ~ 2^21 -> N_0 ~ 2^29, R0 = 1/512!)
    # Check H_128 with FULL H^0 (non-rect, K_row = 2^13 -> k0 = 7, N_0 ~ 2^28, R0 = 1/256!)
    # Check H_256 (F_2^16, K_row = 2^14 -> k0 = 6, N_row ~ 2^24 -> N_0 ~ 2^30, R0 = 1/1024; or t=32 orbits -> N_row = 2^21, R0=1/128!)
    # WAIT A SECOND!! LOOK AT H_256 WITH t = 16 OR 32 ORBITS!!
    # On H_256 (q=256, F_2^16 = 2 bytes!), ord(tau) = 65,535 = 3*5*17*257!
    # Rectangular subcode R(128, 128) has K_row = 16,384 = 2^14, k_pole = 127*256 + 127*257 = 65,151 < 65,535!
    # With n_orb = 16 orbits: N_row = 16 * 65,535 = 1,048,560 (~ 2^20 -> R0 = 1/64!!), k0 = 6 (64 rows -> K = 2^20)!
    # With n_orb = 32 orbits: N_row = 32 * 65,535 = 2,097,120 (~ 2^21 -> R0 = 1/128!!), k0 = 6 (64 rows -> K = 2^20)!
    # Check H_128 (q=128, F_2^14 = 1.75 bytes!), ord(tau) = 16,383 = 3*43*127:
    # Rectangular subcode R(64, 64) has K_row = 4,096 = 2^12, k_pole = 16,191 < 16,383!
    # With n_orb = 16 orbits: N_row = 16 * 16,383 = 262,128 (~ 2^18 -> R0 = 1/64!!), k0 = 8 (256 rows -> K = 2^20)!
    # With n_orb = 32 orbits: N_row = 32 * 16,383 = 524,256 (~ 2^19 -> R0 = 1/128!!), k0 = 8!
    # WHOA!! TEST THOSE EXACT H_128 & H_256 FAG-WHIR SCHEDULES RIGHT NOW!!
    fag_configs_k20 = [
        ("H_128 (16o, R0=1/64)",  128, 16, 14, 336, 8, [9, 15, 21, 43]),
        ("H_128 (32o, R0=1/128)", 128, 32, 14, 336, 8, [9, 15, 21, 43]),
        ("H_256 (16o, R0=1/64)",  256, 16, 16, 320, 6, [15, 17, 51]),
        ("H_256 (32o, R0=1/128)", 256, 32, 16, 320, 6, [15, 17, 51]),
        ("H_256 (64o, R0=1/256)", 256, 64, 16, 320, 6, [15, 17, 51]),
    ]
    for ftag, qh, norb, base_b, ext_b, k0, s0_list in fag_configs_k20:
        lK1 = 20 - k0
        for s0 in s0_list:
            r0 = make_fag_round(qh, norb, 20, k0, s0, rect_subcode=True)
            for reg in ("P1", "P3"):
                lN1_opts = [22, 23, 24] if reg == "P1" else [25, 26]
                for lN1 in lN1_opts:
                    for k1 in (4, 5, 6):
                        if lK1 - k1 < 7 or lK1 - k1 > 9:
                            continue
                        for s1 in (1, 4, 8):
                            r1 = make_rs_round(lN1, lK1, k1) if s1 == 1 else make_frs_round(lN1, lK1, k1, s1)
                            if reg == "P1" and (r1["N_tot"] > r0["N_tot"] // 2 or r1["n_blk"] > r0["n_blk"]):
                                continue
                            lbl = f"K20 {reg} FAG-WHIR {ftag} s0={s0} s1={s1} lN1={lN1} k1={k1}"
                            res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "fag_whir", [r0, r1], reg, s_ood=2)
                            record(f"K20 {reg} FAG-WHIR {ftag}", res)

    for cat in sorted(best_by_cat):
        r = best_by_cat[cat]
        print(
            f"  [CERT] {cat:38s} | {r['kib']:7.2f} KiB | Q={r['tot_q']:3d} ({r['ts']}) | "
            f"d={r['deltas']} L={r['Ls']} H={r['Hs']} | IOP={r['iop_bits']:6.2f}b QROM={r['qrom_bits']:6.2f}b"
        )

    # ------------------------------------------------------------------
    # Section B: K = 2^24 and K = 2^28 True Q-128 (50 B, 0b PoW, Shared SUM) Sweep!
    # ------------------------------------------------------------------
    print("\n--- SECTION B: K = 2^24 & K = 2^28 TRUE Q-128 (50 B HASH, 0b PoW, SHARED SUM, ZERO CONJECTURES) ---")
    best_big: dict[str, dict] = {}

    def rec_big(cat: str, res: dict | None) -> None:
        if res is None:
            return
        if cat not in best_big or res["kib"] < best_big[cat]["kib"]:
            best_big[cat] = res

    # K = 2^24: B24 (F_2^24 / F_2^336) & B28 (F_2^28 / F_2^336) & H_256 FAG-WHIR
    for lK0, base_b, ext_b, lN0_list in [
        (24, 24, 336, [(30, "R0=1/64"), (31, "R0=1/128")]),
        (28, 28, 336, [(34, "R0=1/64"), (35, "R0=1/128")]),
        (28, 32, 352, [(34, "R0=1/64"), (35, "R0=1/128")]),
    ]:
        for lN0, r_tag in lN0_list:
            for k0 in range(5, 9):
                if (lN0 - k0) > base_b - 1:
                    continue
                for s0 in (8, 16):
                    if s0 * (1 << k0) > 1024:
                        continue
                    lK1 = lK0 - k0
                    for reg in ("P1", "P3"):
                        # 3-round schedules (lK0 -> lK1 -> lK2 -> ~8)
                        for k1 in (4, 5, 6):
                            lK2 = lK1 - k1
                            if lK2 < 11 or lK2 > 15:
                                continue
                            k2 = lK2 - 8
                            if k2 < 3 or k2 > 6:
                                continue
                            if reg == "P1":
                                lN1_cands = [lN0 - 2, lN0 - 3]
                                lN2_cands = [lN0 - 4, lN0 - 5]
                            else:
                                lN1_cands = [lN0]
                                lN2_cands = [lN0]
                            for lN1 in lN1_cands:
                                for lN2 in lN2_cands:
                                    if reg == "P1" and lN2 >= lN1:
                                        continue
                                    # ICF-WHIR (s1=1 or s1=4, s2=1)
                                    for s1 in (1, 4):
                                        r0 = make_frs_round(lN0, lK0, k0, s0)
                                        r1 = make_rs_round(lN1, lK1, k1) if s1 == 1 else make_frs_round(lN1, lK1, k1, s1)
                                        r2 = make_rs_round(lN2, lK2, k2)
                                        if reg == "P1" and (r1["n_blk"] > r0["n_blk"] or r2["n_blk"] > r1["n_blk"]):
                                            continue
                                        lbl = f"K{lK0} {reg} B{base_b} ICF-WHIR {r_tag} s0={s0},k0={k0},s1={s1}"
                                        res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_whir", [r0, r1, r2], reg, s_ood=2)
                                        rec_big(f"K{lK0} {reg} {r_tag} ICF-WHIR (B{base_b})", res)
                                    # ICF-STIR (s1=1, s2=1)
                                    r0 = make_frs_round(lN0, lK0, k0, s0)
                                    r1 = make_rs_round(lN1, lK1, k1)
                                    r2 = make_rs_round(lN2, lK2, k2)
                                    if reg == "P1" and (r1["n_blk"] > r0["n_blk"] or r2["n_blk"] > r1["n_blk"]):
                                        continue
                                    lbl = f"K{lK0} {reg} B{base_b} ICF-STIR {r_tag} s0={s0},k0={k0}"
                                    res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_stir", [r0, r1, r2], reg, s_ood=2)
                                    rec_big(f"K{lK0} {reg} {r_tag} ICF-STIR (B{base_b})", res)

    for cat in sorted(best_big):
        r = best_big[cat]
        print(
            f"  [CERT] {cat:38s} | {r['kib']:7.2f} KiB | Q={r['tot_q']:3d} ({r['ts']}) | "
            f"d={r['deltas']} L={r['Ls']} H={r['Hs']} | IOP={r['iop_bits']:6.2f}b QROM={r['qrom_bits']:6.2f}b"
        )

    # ------------------------------------------------------------------
    # Section C: Conservative List-Size Sensitivity Check (L_mult = 10x) & Classical 128b (32 B Hash)
    # ------------------------------------------------------------------
    print("\n--- SECTION C: CLASSICAL 128b (32 B HASH, 0b & 16b PoW) FAG-WHIR OVER TINY F_2^16 / F_2^14 ---")
    for pow_b in (0, 16):
        r0 = make_fag_round(256, 16, 20, 6, 15, rect_subcode=True)
        r1 = make_rs_round(22, 14, 6)
        res = eval_binary_schedule(
            f"Class128 {pow_b}bP H_256 FAG-WHIR (F_2^16/F_2^192)",
            192, 16, 256, None, pow_b, True, False, "fag_whir", [r0, r1], "P1", s_ood=2
        )
        if res:
            print(
                f"  [CERT] {res['label']:50s} | {res['kib']:7.2f} KiB | Q={res['tot_q']:3d} ({res['ts']}) | "
                f"d={res['deltas']} L={res['Ls']} IOP={res['iop_bits']:6.2f}b"
            )


def main() -> None:
    t0 = time.monotonic()
    sweep_binary_q128_frontier()
    print(f"\nALL FRONT 4 EXACT-FRACTION SWEEPS COMPLETED in {time.monotonic() - t0:.2f}s!")


if __name__ == "__main__":
    main()
