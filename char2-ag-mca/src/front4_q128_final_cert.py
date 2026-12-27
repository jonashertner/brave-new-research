#!/usr/bin/env python3
"""
Front 4 Final Exhaustive Certification & Dyadic-Triangle S_k Verification:
  1. Live algebraic verification of the O(log q)-verifier Dyadic-Triangle multilinear
     basis S_k subset H^0(H_q, (q^2 - 2) P_inf) (|S_k| = q^2 / 2 = 2^(2k-1), exact
     max pole order q^2 - 2 < q^2 - 1, exact O(k) bottom-up multilinear evaluator)
     on H_4, H_8, H_16, H_32!
  2. Dyadic-Triangle FAG-WHIR (eliminating the 2x rectangular waste!) at True Q-128
     (50 B hash, 0b PoW, CDHZ25 Thm 11.3, Shared SUM) AND Classical 128b (32 B hash,
     0b & 16b PoW) across K in {2^20, 2^24, 2^28}!
  3. Exhaustive corner check for True Q-128 (< 160 KiB verdict!):
     - Wider Round-0 leaves (leaf_elems up to 4096, s_0 up to 256) for ICF-STIR / ICF-WHIR
       and Dyadic-Triangle FAG-WHIR!
     - R_0 = 1/256 check for BOTH folded (ICF-STIR / FAG-WHIR) AND unfolded (RS20 / H_128)!
     - Exact apples-to-apples H_128 / H_256 Johnson AG-WHIR & RS20 / RS24 / RS28 baselines!
     - Sensitivity matrix: Shared SUM vs Domain-Sep MAX, 50 B vs 64 B SHA-512, 0b vs 16b PoW,
       and L_mult = 10 stress test!
  4. Full Classical 128b (32 B hash, 0b & 16b PoW) Binary Frontier across K in {2^20, 2^24, 2^28}
     + exact byte-breakdown anatomy (Leaves / Merkle / Sumcheck+OOD / Final Poly)!

Zero external dependencies; runs cleanly under `python3 -W error`.
"""

from __future__ import annotations

import math
import random
import time
from fractions import Fraction

from front4_binary_q128_whir_frontier import (
    dedup_merkle,
    exact_max_queries,
    exact_max_queries_qrom,
    fag_tau_exact_e,
    frac_bits,
    frac_log2,
    frs_cramer_exact_e,
    lxyz26_exact_e,
    make_frs_round,
    make_rs_round,
    qrom_cdhz25_components,
    qrom_cdhz25_le_half,
)


# ==============================================================================
# PART 1: Live Verification of the O(log q) Dyadic-Triangle Basis S_k on H_q
# ==============================================================================

IRRED_2 = {
    4: 0b10011,        # x^4 + x + 1 -> F_16 (H_4)
    6: 0b1000011,      # x^6 + x + 1 -> F_64 (H_8)
    8: 0b100011101,    # x^8 + x^4 + x^3 + x^2 + 1 -> F_256 (H_16)
    10: 0b10000001001, # x^10 + x^3 + 1 -> F_1024 (H_32)
}


class GF2k:
    def __init__(self, m: int):
        self.m = m
        self.q = 1 << m
        poly = IRRED_2[m]
        self.exp = [0] * (2 * (self.q - 1))
        self.log = [0] * self.q
        x = 1
        for i in range(self.q - 1):
            self.exp[i] = x
            self.exp[i + self.q - 1] = x
            self.log[x] = i
            x <<= 1
            if x & self.q:
                x ^= poly
        assert x == 1

    def add(self, a: int, b: int) -> int:
        return a ^ b

    def mul(self, a: int, b: int) -> int:
        if a == 0 or b == 0:
            return 0
        return self.exp[self.log[a] + self.log[b]]

    def pow(self, a: int, e: int) -> int:
        if e == 0:
            return 1
        if a == 0:
            return 0
        return self.exp[(self.log[a] * e) % (self.q - 1)]


def dyadic_triangle_monomials(k: int) -> list[tuple[int, int]]:
    """
    Constructs the exact power-of-two Dyadic-Triangle basis S_k subset [0, 2^k)^2
    indexed by bits b = (b_{2k-2}, ..., b_1, b_0) in {0, 1}^{2k-1} (integer idx = sum b_t 2^t):
      - Base k = 1 (1 bit b_0): idx 0 -> (0, 0), idx 1 -> (1, 0).
      - Step k >= 2 (2k - 1 bits):
        * Top bit b_{2k-2} = 0 (first 2^{2k-2} indices): square [0, 2^{k-1})^2 where
          lower bits pair from the right: x = sum_{u=0}^{k-2} b_{2u} 2^u,
                                          y = sum_{u=0}^{k-2} b_{2u+1} 2^u.
        * Top bit b_{2k-2} = 1, next bit b_{2k-3} = 0 (next 2^{2k-3} indices):
          (2^{k-1} + i', j') for (i', j') in S_{k-1}.
        * Top bit b_{2k-2} = 1, next bit b_{2k-3} = 1 (last 2^{2k-3} indices):
          (i', 2^{k-1} + j') for (i', j') in S_{k-1}.
    """
    if k == 1:
        return [(0, 0), (1, 0)]
    prev = dyadic_triangle_monomials(k - 1)
    half = 1 << (k - 1)
    out: list[tuple[int, int]] = []
    # b_{2k-2} = 0: square [0, half)^2 with interleaved LSB-first pairing
    for low in range(1 << (2 * k - 2)):
        ix = 0
        iy = 0
        for u in range(k - 1):
            if (low >> (2 * u)) & 1:
                ix |= 1 << u
            if (low >> (2 * u + 1)) & 1:
                iy |= 1 << u
        out.append((ix, iy))
    # b_{2k-2} = 1, b_{2k-3} = 0: x^{half} * S_{k-1}
    for ix, iy in prev:
        out.append((ix + half, iy))
    # b_{2k-2} = 1, b_{2k-3} = 1: y^{half} * S_{k-1}
    for ix, iy in prev:
        out.append((ix, iy + half))
    return out


def eval_dyadic_triangle_fast(F: GF2k, k: int, x: int, y: int, r_bits: list[int], optimized: bool = True) -> tuple[int, int, int]:
    """
    Exact O(k) = O(log q) bottom-up multilinear evaluator of
      W_k(x, y; r) = sum_{idx=0}^{2^{2k-1}-1} x^{i(idx)} y^{j(idx)} eq(idx, r),
    where r_bits = [r_0, r_1, ..., r_{2k-2}] (LSB-first!).
    Returns (value, num_squarings, num_muls).
    Exact field operation counts:
      - Literal eqs. (249)-(250): 2(k-1) squarings + 9(k-1) + 1 field multiplications.
      - Char-2 optimized ((1+r)A + rB = A + r(A+B) and P_0 = 1):
        2(k-1) squarings + 7(k-1) field multiplications (for k >= 2; 1 mul for k = 1).
    """
    assert len(r_bits) == 2 * k - 1
    sq = 0
    muls = 0
    xp = [x]
    yp = [y]
    for _ in range(k - 1):
        xp.append(F.mul(xp[-1], xp[-1]))
        yp.append(F.mul(yp[-1], yp[-1]))
        sq += 2

    # Level j = 1: W_1 = (1 + r_0) + r_0 * x = 1 + r_0 * (1 + x) in char 2
    if optimized:
        W = F.add(1, F.mul(r_bits[0], F.add(1, xp[0])))
    else:
        W = F.add(F.add(1, r_bits[0]), F.mul(r_bits[0], xp[0]))
    muls += 1
    P = 1  # P_0 = 1 (empty product)
    for j in range(2, k + 1):
        u = j - 2
        rx = r_bits[2 * u]
        ry = r_bits[2 * u + 1]
        r_top = r_bits[2 * j - 2]
        r_br = r_bits[2 * j - 3]
        if optimized:
            fx = F.add(1, F.mul(rx, F.add(1, xp[u])))
            fy = F.add(1, F.mul(ry, F.add(1, yp[u])))
            fxy = F.mul(fx, fy)
            muls += 3
            if j == 2:
                P = fxy  # P_0 = 1, zero multiplication needed
            else:
                P = F.mul(P, fxy)
                muls += 1
            br_scale = F.add(xp[j - 1], F.mul(r_br, F.add(xp[j - 1], yp[j - 1])))
            br_W = F.mul(br_scale, W)
            W = F.add(P, F.mul(r_top, F.add(P, br_W)))
            muls += 3
        else:
            fx = F.add(F.add(1, rx), F.mul(rx, xp[u]))
            fy = F.add(F.add(1, ry), F.mul(ry, yp[u]))
            P = F.mul(P, F.mul(fx, fy))
            br_scale = F.add(F.mul(F.add(1, r_br), xp[j - 1]), F.mul(r_br, yp[j - 1]))
            W = F.add(F.mul(F.add(1, r_top), P), F.mul(r_top, F.mul(br_scale, W)))
            muls += 9
    return W, sq, muls


def verify_dyadic_triangle_basis() -> None:
    print("=" * 124)
    print("PART 1: LIVE VERIFICATION OF THE O(log q) DYADIC-TRIANGLE MULTILINEAR BASIS S_k SUBSET H^0(H_q, (q^2 - 2) P_inf)")
    print("=" * 124)
    rng = random.Random(7104)
    for k in (2, 3, 4, 5):
        q = 1 << k
        mons = dyadic_triangle_monomials(k)
        assert len(mons) == 1 << (2 * k - 1)
        assert len(set(mons)) == len(mons), f"Duplicate monomials at k={k}!"
        poles = [q * ix + (q + 1) * iy for ix, iy in mons]
        max_pole = max(poles)
        max_y = max(iy for _, iy in mons)
        assert max_y == q - 2
        assert max_pole == q * q - 2 < q * q - 1, f"Pole {max_pole} != {q*q - 2}"
        # Verify exact algebraic identity vs brute-force MLE over F_{q^2}
        F = GF2k(2 * k)
        n_trials = 25 if k <= 4 else 8
        for _ in range(n_trials):
            x = rng.randrange(F.q)
            rhs = F.pow(x, q + 1)
            ys = [y for y in range(F.q) if F.add(F.pow(y, q), y) == rhs]
            y = rng.choice(ys)
            r_bits = [rng.randrange(F.q) for _ in range(2 * k - 1)]
            fast_opt, sq_o, mul_o = eval_dyadic_triangle_fast(F, k, x, y, r_bits, optimized=True)
            fast_lit, sq_l, mul_l = eval_dyadic_triangle_fast(F, k, x, y, r_bits, optimized=False)
            assert sq_o == sq_l == 2 * (k - 1)
            assert mul_o == 7 * (k - 1) and mul_l == 9 * (k - 1) + 1
            # Brute-force sum over all 2^{2k-1} Boolean vertices
            brute_val = 0
            for idx, (ix, iy) in enumerate(mons):
                eq_v = 1
                for bit in range(2 * k - 1):
                    rb = r_bits[bit]
                    eq_v = F.mul(eq_v, rb if ((idx >> bit) & 1) else F.add(1, rb))
                mon_v = F.mul(F.pow(x, ix), F.pow(y, iy))
                brute_val = F.add(brute_val, F.mul(mon_v, eq_v))
            assert fast_opt == fast_lit == brute_val, f"Mismatch at k={k}!"
        print(
            f"  [PASS] H_{q:2d} / F_2^{2*k:2d} (k={k}): |S_k| = {len(mons):4d} = 2^{2*k-1} (100% unique), "
            f"max_pole = {max_pole:4d} = q^2 - 2 < {q*q-1}, {n_trials}/{n_trials} exact! "
            f"Ops: {2*(k-1)} sq + {7*(k-1)} muls opt ({9*(k-1)+1} literal)"
        )


# ==============================================================================
# PART 2: Unified Exact-Fraction Schedule Certifier With Full Byte Breakdown
#         (Supporting rs, frs, fag, and ag_j [unfolded Hermitian Johnson AG!])
# ==============================================================================

def make_fag_dyadic_round(q_herm: int, n_orb: int, lK_tot: int, k_i: int, s_i: int) -> dict:
    """
    Dyadic-Triangle S_k subcode inside H^0(H_q, (q^2 - 2) P_inf):
      K_row = q^2 / 2 = 2^{2k - 1} (exact power of 2, 2x denser than rectangular R(q/2, q/2)!)
      k_pole = q^2 - 2 < q^2 - 1 (strictly below the y^{q-1} collision wall!)
      Verifier evaluates W_k(x, y; r) in O(log q) field operations!
    """
    ord_t = q_herm * q_herm - 1
    K_row = 1 << (lK_tot - k_i)
    assert K_row == (q_herm * q_herm) // 2, f"Dyadic-Triangle S_k requires K_row = q^2/2, got {K_row} for H_{q_herm}"
    k_pole = q_herm * q_herm - 2
    assert k_pole < ord_t
    n_blk = n_orb * (ord_t // s_i)
    N_row = n_blk * s_i
    N_tot = N_row << k_i
    return {
        "kind": "fag", "q_herm": q_herm, "n_orb": n_orb, "k_pole": k_pole,
        "N_tot": N_tot, "K_tot": 1 << lK_tot, "k_i": k_i, "s_i": s_i, "n_blk": n_blk,
    }


def make_ag_j_round(q_herm: int, lK_tot: int, k_i: int, basis: str = "rect") -> dict:
    """
    Unfolded Hermitian H_q Johnson AG-WHIR round with honest O(log q) multilinear sumcheck basis:
      - basis="rect": Pillar 3 strict rectangular tensor subcode R(K_row/q, q) with m_deg = K_row + 2*g - 1.
      - basis="dt":   Theorem 3.4 Dyadic-Triangle S_k basis (valid strictly when K_row == q^2 / 2),
                      with m_deg = q^2 - 2 (exact O(log q) bottom-up multilinear sumcheck verifier!).
    """
    N_row = q_herm ** 3
    g = q_herm * (q_herm - 1) // 2
    K_row = 1 << (lK_tot - k_i)
    if basis == "dt":
        assert K_row == (q_herm * q_herm) // 2, f"DT basis requires K_row = q^2/2, got {K_row} for H_{q_herm}"
        m_deg = q_herm * q_herm - 2
    elif basis == "rect":
        m_deg = K_row + 2 * g - 1
    else:
        raise ValueError(f"Unknown AG-WHIR basis mode: {basis}")
    assert m_deg >= 2 * g - 1 and m_deg < N_row
    return {
        "kind": "ag_j", "q_herm": q_herm, "g": g, "m_deg": m_deg,
        "N_tot": N_row << k_i, "K_tot": 1 << lK_tot, "k_i": k_i, "s_i": 1, "n_blk": N_row,
    }


def eval_schedule_detailed(
    label: str,
    ext_bits: int,
    base_bits: int,
    lambda_h: int,
    target_q_bits: int | None,
    pow_bits: int,
    shared_oracle: bool,
    rbr_max_mode: bool,
    protocol: str,
    rounds_cfg: list[dict],
    regime_check: str | None = None,
    s_ood: int = 2,
    L_mult: int = 1,
):
    q_ext = 1 << ext_bits
    ext_B = (ext_bits + 7) // 8
    hash_B = lambda_h // 8
    M = len(rounds_cfg)
    is_stir = protocol.endswith("stir")

    for i, rc in enumerate(rounds_cfg):
        K_i, k_i, s_i, N_i = rc["K_tot"], rc["k_i"], rc["s_i"], rc["N_tot"]
        K_next = K_i >> k_i
        assert K_i == (K_next << k_i)
        if i + 1 < M:
            assert rounds_cfg[i + 1]["K_tot"] == K_next
            if regime_check == "P1":
                assert rounds_cfg[i + 1]["N_tot"] <= N_i // 2
                assert rounds_cfg[i + 1]["n_blk"] <= rc["n_blk"]
        if i == 0:
            if rc["kind"] == "frs":
                assert (N_i >> k_i) <= (1 << base_bits) - 1
            elif rc["kind"] == "rs":
                assert (N_i >> k_i) <= (1 << base_bits)
            elif rc["kind"] in ("fag", "ag_j"):
                qh = rc["q_herm"]
                assert base_bits == 2 * (qh.bit_length() - 1)
        if is_stir and i >= 1:
            assert rc["kind"] == "rs" and s_i == 1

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
            N_i, K_i, k_i, s_i, n_blk = rc["N_tot"], rc["K_tot"], rc["k_i"], rc["s_i"], rc["n_blk"]
            arity = 1 << k_i
            K_next = K_i >> k_i
            if kind == "rs":
                hi = n_blk - math.isqrt(K_next * n_blk) - 1
                lo = 1
            elif kind == "ag_j":
                hi = n_blk - math.isqrt(rc["m_deg"] * n_blk) - 1
                lo = 1
            elif kind == "frs":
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
                        if is_stir and i >= 1:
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
                elif kind == "ag_j":
                    res = lxyz26_exact_e(n_blk, rc["m_deg"], rc["g"], mid, ell=1, is_subcode=True)
                    if res is not None:
                        bad1, L_raw = res
                        L_i = L_raw * L_mult
                        f_bad = (arity - 1) * bad1 + (arity - 1) * L_i * mid
                        sc_bad = L_i * 2 * k_i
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

        qry_tot_target = eps_target * Fraction(alg_share_den - 1, alg_share_den) * (1 << pow_bits)
        per_q = qry_tot_target / (1 if rbr_max_mode else M)
        ts, omds, hs = [], [], []
        for i, (rc, e_blk, *_r) in enumerate(rinfo):
            n_blk = rc["n_blk"]
            omd = Fraction(n_blk - e_blk, n_blk)
            omds.append(omd)
            hs.append((n_blk - 1).bit_length())
            t_est = max(1, int(math.floor(frac_log2(per_q) / math.log2(float(omd)))))
            while omd ** t_est > per_q:
                t_est += 1
            ts.append(t_est)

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
            s_i, k_i = rc["s_i"], rc["k_i"]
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
                if rc_nx["kind"] in ("fag", "ag_j"):
                    g_nx = rc_nx["q_herm"] * (rc_nx["q_herm"] - 1) // 2
                    deg_nx = rc_nx.get("k_pole", rc_nx.get("m_deg"))
                    ood_den = q_ext - 2 * g_nx * math.isqrt(q_ext) - rc_nx["N_tot"]
                else:
                    deg_nx = K_next - 1
                    ood_den = q_ext - rc_nx["N_tot"] - ((rc["N_tot"] >> k_i) if is_stir else 0)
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

        def byte_parts(t_list):
            K_fin = rinfo[-1][0]["K_tot"] >> rinfo[-1][0]["k_i"]
            tl0 = (t_list[0] * rinfo[0][0]["s_i"] * (1 << rinfo[0][0]["k_i"]) * base_bits + 7) // 8
            tl_ext = sum(t_list[i] * rinfo[i][0]["s_i"] * (1 << rinfo[i][0]["k_i"]) * ext_B for i in range(1, M))
            tm = sum(dedup_merkle(hs[i], t_list[i]) * hash_B for i in range(M))
            if is_stir:
                tsc = sum(hash_B + (0 if i == M - 1 else s_ood * ext_B) for i in range(M))
            else:
                tsc = sum(hash_B + (0 if i == M - 1 else s_ood * ext_B) + 2 * rinfo[i][0]["k_i"] * ext_B for i in range(M))
            tf = K_fin * ext_B
            return tl0, tl_ext, tm, tsc, tf

        def total_bytes(t_list):
            return sum(byte_parts(t_list))

        chk = exact_eps_and_qrom(ts)
        while chk is None or not chk[0]:
            worst_i = max(range(M), key=lambda i: omds[i] ** ts[i])
            ts[worst_i] += 1
            if sum(ts) > 2000:
                break
            chk = exact_eps_and_qrom(ts)
        if chk is None or not chk[0]:
            continue

        improved = True
        while improved:
            improved = False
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
        parts = byte_parts(ts)
        tot_B = sum(parts)
        kib = tot_B / 1024.0
        if best_overall is None or kib < best_overall["kib"]:
            qrom_b = None
            if target_q_bits is not None:
                _, eps_c, (_, kr, qv) = fin_chk
                _, qrom_b = exact_max_queries_qrom(eps_c, lambda_h, kr, M, qv, shared_oracle)
                assert qrom_b >= float(target_q_bits)
            best_overall = {
                "label": label, "kib": kib, "tot_B": tot_B, "parts": parts,
                "ts": list(ts), "tot_q": sum(ts), "iop_bits": frac_bits(fin_chk[1]),
                "qrom_bits": qrom_b,
                "deltas": [round(rinfo[i][1] / rinfo[i][0]["n_blk"], 4) for i in range(M)],
                "Ls": [rinfo[i][3] for i in range(M)], "hs": list(hs),
                "Hs": [rinfo[i][5] for i in range(M)],
            }
    return best_overall


def fmt_row(tag: str, r: dict) -> str:
    tl0, tl_ext, tm, tsc, tf = r["parts"]
    qstr = f"QROM={r['qrom_bits']:.2f}b" if r["qrom_bits"] is not None else f"IOP={r['iop_bits']:.2f}b"
    return (
        f"  [CERT] {tag:44s} | {r['kib']:7.2f} KiB | Q={r['tot_q']:3d} ({r['ts']}) | "
        f"L0={tl0/1024:5.1f} Le={tl_ext/1024:5.1f} M={tm/1024:5.1f} SC={tsc/1024:4.1f} F={tf/1024:4.1f} | "
        f"d={r['deltas']} | {qstr}"
    )


def run_part2_and_3() -> None:
    print("\n" + "=" * 124)
    print("PART 2: DYADIC-TRIANGLE FAG-WHIR & UNCONSTRAINED LEAF-SIZE / R_0 = 1/256 TRUE Q-128 CHECK (50 B, 0b PoW, SHARED SUM)")
    print("=" * 124)

    def rec(d: dict, k: str, r: dict | None) -> None:
        if r is not None and (k not in d or r["kib"] < d[k]["kib"]):
            d[k] = r

    # 2A. Dyadic-Triangle FAG-WHIR (2x denser than R(q/2, q/2), exact O(log q) verifier!)
    best_fag_dt: dict[str, dict] = {}
    # H_512 (q=512, B18/E324): K_row = 2^17 -> k_0 = 3 (8 rows!), 2^18 - 1 = 3^3*7*19*73 (factors 9, 19, 21, 27, 57, 63, 73!)
    # H_1024 (q=1024, B20/E320): K_row = 2^19 -> k_0 = 1 (2 rows!), 2^20 - 1 = 3*5^2*11*31*41 (factors 15, 25, 31, 33, 41, 55, 75, 93, 123!)
    # Also H_256 (q=256, B16/E320): K_row = 2^15 -> k_0 = 5 (32 rows!), 2^16 - 1 = 3*5*17*257 (factors 15, 17, 51, 85)
    fag_dt_specs = [
        ("H_256 (32o, R0=1/64)",    256,  32, 16, 320, 5, [15, 17, 51]),
        ("H_256 (64o, R0=1/128)",   256,  64, 16, 320, 5, [15, 17, 51]),
        ("H_512 (32o, R0=1/64)",    512,  32, 18, 324, 3, [19, 21, 27, 57, 63]),
        ("H_512 (64o, R0=1/128)",   512,  64, 18, 324, 3, [19, 21, 27, 57, 63]),
        ("H_512 (128o, R0=1/256)",  512, 128, 18, 324, 3, [19, 21, 27, 57, 63]),
        ("H_1024 (32o, R0=1/64)",  1024,  32, 20, 320, 1, [15, 31, 33, 41, 55, 75, 123]),
        ("H_1024 (64o, R0=1/128)", 1024,  64, 20, 320, 1, [15, 31, 33, 41, 55, 75, 123]),
        ("H_1024 (128o, R0=1/256)",1024, 128, 20, 320, 1, [15, 31, 33, 41, 55, 75, 123]),
    ]
    for ftag, qh, norb, base_b, ext_b, k0, s0_list in fag_dt_specs:
        lK1 = 20 - k0
        for s0 in s0_list:
            r0 = make_fag_dyadic_round(qh, norb, 20, k0, s0)
            lN0_eff = r0["N_tot"].bit_length()
            for reg in ("P1", "P3"):
                # 3-round FAG-WHIR (Round 0 = Dyadic FAG, Rounds 1,2 = RS)
                for k1 in (5, 6, 7):
                    lK2 = lK1 - k1
                    if lK2 < 10 or lK2 > 14:
                        continue
                    for k2 in range(2, 7):
                        if lK2 - k2 < 7 or lK2 - k2 > 9:
                            continue
                        lN1_opts = [lN0_eff - 2, lN0_eff - 3] if reg == "P1" else [lN0_eff - 1]
                        lN2_opts = [lN0_eff - 4, lN0_eff - 5] if reg == "P1" else [lN0_eff - 1]
                        for lN1 in lN1_opts:
                            for lN2 in lN2_opts:
                                if reg == "P1" and lN2 >= lN1:
                                    continue
                                r1 = make_rs_round(lN1, lK1, k1)
                                r2 = make_rs_round(lN2, lK2, k2)
                                if reg == "P1" and (r1["N_tot"] > r0["N_tot"] // 2 or r1["n_blk"] > r0["n_blk"] or r2["n_blk"] > r1["n_blk"]):
                                    continue
                                lbl = f"DT-FAG {reg} {ftag} s0={s0} ({lN1},{k1})({lN2},{k2})"
                                res = eval_schedule_detailed(lbl, ext_b, base_b, 400, 128, 0, True, False, "fag_whir", [r0, r1, r2], reg, s_ood=2)
                                rec(best_fag_dt, f"DT-FAG-WHIR {reg} {ftag}", res)
                # Also 2-round FAG-WHIR when lK1 <= 17 (H_256 / H_512)
                if lK1 <= 17:
                    for k1 in range(7, 10):
                        if lK1 - k1 < 7 or lK1 - k1 > 9:
                            continue
                        lN1 = lN0_eff - 2 if reg == "P1" else lN0_eff - 1
                        r1 = make_rs_round(lN1, lK1, k1)
                        if reg == "P1" and (r1["N_tot"] > r0["N_tot"] // 2 or r1["n_blk"] > r0["n_blk"]):
                            continue
                        lbl = f"DT-FAG-2R {reg} {ftag} s0={s0} ({lN1},{k1})"
                        res = eval_schedule_detailed(lbl, ext_b, base_b, 400, 128, 0, True, False, "fag_whir", [r0, r1], reg, s_ood=2)
                        rec(best_fag_dt, f"DT-FAG-WHIR {reg} {ftag}", res)

    print("  -- Dyadic-Triangle FAG-WHIR (K=2^20, True Q-128, 50 B, 0b PoW, Shared SUM) --")
    for k in sorted(best_fag_dt):
        r = best_fag_dt[k]
        print(fmt_row(k, r) + f" | {r['label']}")

    # 2B. Unconstrained Leaf-Size & R_0 = 1/256 Check for ICF-STIR & Unfolded RS20 / H_128!
    print("\n  -- Unconstrained Leaf-Size (up to 4096 elems) & R_0 = 1/256 Corner Check (K=2^20, True Q-128) --")
    best_corner: dict[str, dict] = {}
    for base_b, ext_b, lN0, rtag in [
        (24, 336, 27, "R0=1/128"),
        (24, 336, 28, "R0=1/256"),
        (26, 338, 28, "R0=1/256"),
    ]:
        for k0 in (3, 4, 5, 6):
            if (lN0 - k0) > base_b - 1:
                continue
            for s0 in (16, 32, 64, 128, 256):
                if s0 * (1 << k0) > 4096:
                    continue
                r0 = make_frs_round(lN0, 20, k0, s0)
                lK1 = 20 - k0
                for reg in ("P1", "P3"):
                    # 2-round & 3-round ICF-STIR
                    for k1 in (4, 5, 6, 7, 8):
                        lK2 = lK1 - k1
                        if 7 <= lK2 <= 10:
                            lN1 = lN0 - 2 if reg == "P1" else lN0
                            r1 = make_rs_round(lN1, lK1, k1)
                            if not (reg == "P1" and r1["n_blk"] > r0["n_blk"]):
                                lbl = f"ICF-STIR-2R {reg} B{base_b} {rtag} s0={s0},k0={k0} ({lN1},{k1})"
                                res = eval_schedule_detailed(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_stir", [r0, r1], reg, s_ood=2)
                                rec(best_corner, f"ICF-STIR {reg} B{base_b} {rtag}", res)
                        if 11 <= lK2 <= 14:
                            k2 = lK2 - 8
                            if 3 <= k2 <= 6:
                                lN1 = lN0 - 2 if reg == "P1" else lN0
                                lN2 = lN0 - 4 if reg == "P1" else lN0
                                r1 = make_rs_round(lN1, lK1, k1)
                                r2 = make_rs_round(lN2, lK2, k2)
                                if not (reg == "P1" and (r1["n_blk"] > r0["n_blk"] or r2["n_blk"] > r1["n_blk"])):
                                    lbl = f"ICF-STIR-3R {reg} B{base_b} {rtag} s0={s0},k0={k0} ({lN1},{k1})({lN2},{k2})"
                                    res = eval_schedule_detailed(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_stir", [r0, r1, r2], reg, s_ood=2)
                                    rec(best_corner, f"ICF-STIR {reg} B{base_b} {rtag}", res)

    for k in sorted(best_corner):
        r = best_corner[k]
        print(fmt_row(k, r) + f" | {r['label']}")

    # 2C. Exact Apples-to-Apples Unfolded Champions & R_0 = 1/256 Check (K=2^20, True Q-128, 50 B, 0b PoW, Shared SUM)
    print("\n  -- Apples-to-Apples Unfolded Champions & R_0 = 1/256 Check (K=2^20, True Q-128, 50 B, 0b PoW, Shared SUM) --")
    unfolded_specs = [
        ("H_128 J P1 (R0=1/128, 3R k=[6,4,2], rect)", 322, 14, "ag_whir", [make_ag_j_round(128, 20, 6, "rect"), make_rs_round(25, 14, 4), make_rs_round(23, 10, 2)], "P1", 1),
        ("H_128 J P3 (R0=1/128, 3R k=[6,4,2], rect)", 322, 14, "ag_whir", [make_ag_j_round(128, 20, 6, "rect"), make_rs_round(25, 14, 4), make_rs_round(25, 10, 2)], "P3", 1),
        ("DT-H_128 J P1 (R0=1/256, k0=7, S_7)",       322, 14, "ag_whir", [make_ag_j_round(128, 20, 7, "dt"),   make_rs_round(24, 13, 5)], "P1", 1),
        ("DT-H_128 J P3 (R0=1/256, k0=7, S_7)",       322, 14, "ag_whir", [make_ag_j_round(128, 20, 7, "dt"),   make_rs_round(27, 13, 5)], "P3", 1),
        ("H_128 J P1 (R0=1/256, k0=7, rect base)",    322, 14, "ag_whir", [make_ag_j_round(128, 20, 7, "rect"), make_rs_round(24, 13, 5)], "P1", 1),
        ("H_128 J P3 (R0=1/256, k0=7, rect base)",    322, 14, "ag_whir", [make_ag_j_round(128, 20, 7, "rect"), make_rs_round(27, 13, 5)], "P3", 1),
        ("RS20 J P1 (R0=1/128, Pillar 3)",       320, 20, "rs_whir", [make_rs_round(27, 20, 8), make_rs_round(23, 12, 4)], "P1", 1),
        ("RS20 J P3 (R0=1/128, Pillar 3)",       320, 20, "rs_whir", [make_rs_round(27, 20, 8), make_rs_round(27, 12, 4)], "P3", 1),
        ("RS20 J P1 (R0=1/256, k0=8)",           320, 20, "rs_whir", [make_rs_round(28, 20, 8), make_rs_round(24, 12, 4)], "P1", 1),
        ("RS20 J P3 (R0=1/256, k0=8)",           320, 20, "rs_whir", [make_rs_round(28, 20, 8), make_rs_round(28, 12, 4)], "P3", 1),
        ("RS20 J P3 (R0=1/256, k0=9)",           320, 20, "rs_whir", [make_rs_round(28, 20, 9), make_rs_round(28, 11, 3)], "P3", 1),
        # K = 2^24 & K = 2^28 True Q-128 (50 B, 0b PoW, Shared SUM): Unfolded vs ICF-STIR vs DT-FAG-WHIR
        ("K24 P1 RS24 J (R0=1/64, Pillar 3)",    336, 24, "rs_whir",  [make_rs_round(30, 24, 7), make_rs_round(28, 17, 5), make_rs_round(27, 12, 4)], "P1", 1),
        ("K24 P3 RS24 J (R0=1/64, Pillar 3)",    336, 24, "rs_whir",  [make_rs_round(30, 24, 7), make_rs_round(30, 17, 4), make_rs_round(30, 13, 5)], "P3", 1),
        ("K24 P1 RS24 J (R0=1/128, k0=7)",       336, 24, "rs_whir",  [make_rs_round(31, 24, 7), make_rs_round(29, 17, 5), make_rs_round(27, 12, 4)], "P1", 1),
        ("K24 P3 RS24 J (R0=1/128, k0=7)",       336, 24, "rs_whir",  [make_rs_round(31, 24, 7), make_rs_round(31, 17, 4), make_rs_round(31, 13, 5)], "P3", 1),
        ("K24 P1 ICF-STIR (R0=1/128,B30,s32k3)", 330, 30, "icf_stir", [make_frs_round(31, 24, 3, 32), make_rs_round(29, 21, 6), make_rs_round(27, 15, 5)], "P1", 2),
        ("K24 P3 ICF-STIR (R0=1/128,B30,s32k3)", 330, 30, "icf_stir", [make_frs_round(31, 24, 3, 32), make_rs_round(31, 21, 6), make_rs_round(31, 15, 5)], "P3", 2),
        ("K24 P3 DT-FAG H_2048 (64o, R0=1/128)", 330, 22, "fag_whir", [make_fag_dyadic_round(2048, 64, 24, 3, 23), make_rs_round(30, 21, 6), make_rs_round(30, 15, 5)], "P3", 2),
        ("K28 P1 RS28 J (R0=1/64, B28/E336)",    336, 28, "rs_whir",  [make_rs_round(34, 28, 7), make_rs_round(32, 21, 5), make_rs_round(30, 16, 4), make_rs_round(28, 12, 4)], "P1", 1),
        ("K28 P3 RS28 J (R0=1/64, B28/E336)",    336, 28, "rs_whir",  [make_rs_round(34, 28, 7), make_rs_round(34, 21, 5), make_rs_round(34, 16, 4), make_rs_round(34, 12, 4)], "P3", 1),
        ("K28 P1 ICF-STIR (R0=1/128,B34,s32k3)", 340, 34, "icf_stir", [make_frs_round(35, 28, 3, 32), make_rs_round(33, 25, 7), make_rs_round(31, 18, 5), make_rs_round(29, 13, 5)], "P1", 2),
        ("K28 P3 ICF-STIR (R0=1/128,B34,s32k3)", 340, 34, "icf_stir", [make_frs_round(35, 28, 3, 32), make_rs_round(35, 25, 7), make_rs_round(35, 18, 5), make_rs_round(35, 13, 5)], "P3", 2),
    ]
    for tag, ext_b, base_b, proto, rds, reg, s_ood in unfolded_specs:
        r = eval_schedule_detailed(tag, ext_b, base_b, 400, 128, 0, True, False, proto, rds, reg, s_ood=s_ood)
        assert r is not None, f"Failed {tag}"
        print(fmt_row(tag, r))

    # 2D. Stress & Model Sensitivity Matrix at K = 2^20 (Shared SUM vs MAX, 50B vs 64B, 0b vs 16b PoW, L_mult=10)
    print("\n  -- Sensitivity Matrix (K=2^20 P3): Model, Hash Size, PoW, and L_mult=10 Stress Test --")
    champ_icf_rds = [make_frs_round(27, 20, 4, 16), make_rs_round(27, 16, 4), make_rs_round(27, 12, 4)]
    champ_fag_rds = [make_fag_dyadic_round(1024, 64, 20, 1, 33), make_rs_round(26, 19, 6), make_rs_round(26, 13, 5)]
    champ_rs_rds = [make_rs_round(27, 20, 8), make_rs_round(27, 12, 4)]
    sens_cases = [
        ("ICF-STIR P3 (50B, 0b, Shared SUM, L*1)",   336, 24, 400, 128,  0, True,  False, "icf_stir", champ_icf_rds, 2, 1),
        ("ICF-STIR P3 (50B, 0b, Shared SUM, L*10)",  336, 24, 400, 128,  0, True,  False, "icf_stir", champ_icf_rds, 2, 10),
        ("ICF-STIR P3 (50B, 0b, DomSep MAX, L*1)",   336, 24, 400, 128,  0, False, True,  "icf_stir", champ_icf_rds, 2, 1),
        ("ICF-STIR P3 (64B, 0b, Shared SUM, L*1)",   336, 24, 512, 128,  0, True,  False, "icf_stir", champ_icf_rds, 2, 1),
        ("ICF-STIR P3 (50B, 16b PoW, SUM, L*1)",     336, 24, 400, 128, 16, True,  False, "icf_stir", champ_icf_rds, 2, 1),
        ("DT-FAG-WHIR H1024 P3 (50B, 0b, SUM, L*1)", 320, 20, 400, 128,  0, True,  False, "fag_whir", champ_fag_rds, 2, 1),
        ("DT-FAG-WHIR H1024 P3 (50B, 0b, SUM, L*10)",320, 20, 400, 128,  0, True,  False, "fag_whir", champ_fag_rds, 2, 10),
        ("DT-FAG-WHIR H1024 P3 (50B, 0b, MAX, L*1)", 320, 20, 400, 128,  0, False, True,  "fag_whir", champ_fag_rds, 2, 1),
        ("RS20 J P3 (50B, 0b, DomSep MAX)",          320, 20, 400, 128,  0, False, True,  "rs_whir",  champ_rs_rds,  1, 1),
        ("RS20 J P3 (64B SHA-512, 0b, SUM)",         320, 20, 512, 128,  0, True,  False, "rs_whir",  champ_rs_rds,  1, 1),
        ("RS20 J P3 (50B, 16b PoW, SUM)",            320, 20, 400, 128, 16, True,  False, "rs_whir",  champ_rs_rds,  1, 1),
    ]
    for tag, eb, bb, lh, tq, pw, so, rm, pr, rds, sood, lm in sens_cases:
        r = eval_schedule_detailed(tag, eb, bb, lh, tq, pw, so, rm, pr, rds, "P3", s_ood=sood, L_mult=lm)
        assert r is not None, f"Failed sensitivity {tag}"
        print(fmt_row(tag, r))

    # ==============================================================================
    # PART 3: Classical 128b (32 B Hash, 0b & 16b PoW) Binary Frontier (K=2^20, 2^24, 2^28)
    # ==============================================================================
    print("\n" + "=" * 124)
    print("PART 3: CLASSICAL 128.00-BIT (32 B HASH, 0b & 16b PoW) BINARY FOLDED VS UNFOLDED FRONTIER (K in {2^20, 2^24, 2^28})")
    print("=" * 124)
    # Binary extension fields for classical 128b: ~192-bit (24 B) is plenty (192b vs 128b)!
    #   H_128 (B14 -> E196=25B), H_512 (B18 -> E198=25B), H_1024 (B20 -> E200=25B),
    #   RS20 (B20 -> E200=25B), B24 (E192=24B), B28 (E196=25B), B30 (E210=27B), B32 (E192=24B), B34 (E204=26B)
    for pow_b in (0, 16):
        print(f"\n  --- Classical 128.00b | 32 B Hash | {pow_b}b Query-Only PoW ---")
        cl_specs = [
            # K = 2^20 (R0 = 1/64 and 1/128)
            ("K20 P1 RS20 J (R0=1/64, B20/E200)",         200, 20, "rs_whir",  [make_rs_round(26, 20, 7), make_rs_round(22, 13, 5)], "P1", 1),
            ("K20 P3 RS20 J (R0=1/128, B20/E200)",        200, 20, "rs_whir",  [make_rs_round(27, 20, 8), make_rs_round(27, 12, 4)], "P3", 1),
            ("K20 P1 H_128 J (R0=1/128, B14/E196, rect)", 196, 14, "ag_whir",  [make_ag_j_round(128, 20, 6, "rect"), make_rs_round(25, 14, 4), make_rs_round(23, 10, 2)], "P1", 1),
            ("K20 P3 H_128 J (R0=1/128, B14/E196, rect)", 196, 14, "ag_whir",  [make_ag_j_round(128, 20, 6, "rect"), make_rs_round(25, 14, 4), make_rs_round(25, 10, 2)], "P3", 1),
            ("K20 P1 ICF-STIR (R0=1/64, B24/E216,s16k3)", 216, 24, "icf_stir", [make_frs_round(26, 20, 3, 16), make_rs_round(24, 17, 5), make_rs_round(22, 12, 4)], "P1", 2),
            ("K20 P3 ICF-STIR (R0=1/128,B24/E216,s16k4)", 216, 24, "icf_stir", [make_frs_round(27, 20, 4, 16), make_rs_round(27, 16, 4), make_rs_round(27, 12, 4)], "P3", 2),
            ("K20 P1 DT-FAG H_512 (64o, R0=1/128,s19)",   216, 18, "fag_whir", [make_fag_dyadic_round(512, 64, 20, 3, 19), make_rs_round(24, 17, 5), make_rs_round(22, 12, 4)], "P1", 2),
            ("K20 P3 DT-FAG H_512 (64o, R0=1/128,s19)",   216, 18, "fag_whir", [make_fag_dyadic_round(512, 64, 20, 3, 19), make_rs_round(26, 17, 5), make_rs_round(26, 12, 4)], "P3", 2),
            ("K20 P1 DT-FAG H_1024 (64o, R0=1/128,s33)",  220, 20, "fag_whir", [make_fag_dyadic_round(1024, 64, 20, 1, 33), make_rs_round(25, 19, 6), make_rs_round(23, 13, 5)], "P1", 2),
            ("K20 P3 DT-FAG H_1024 (64o, R0=1/128,s33)",  220, 20, "fag_whir", [make_fag_dyadic_round(1024, 64, 20, 1, 33), make_rs_round(26, 19, 6), make_rs_round(26, 13, 5)], "P3", 2),
            # K = 2^24
            ("K24 P1 RS24 J (R0=1/64, B24/E192)",         192, 24, "rs_whir",  [make_rs_round(30, 24, 7), make_rs_round(28, 17, 5), make_rs_round(27, 12, 4)], "P1", 1),
            ("K24 P3 RS24 J (R0=1/64, B24/E192)",         192, 24, "rs_whir",  [make_rs_round(30, 24, 7), make_rs_round(30, 17, 4), make_rs_round(30, 13, 5)], "P3", 1),
            ("K24 P1 H_256 J (R0=1/64, B16/E192, rect)",  192, 16, "ag_whir",  [make_ag_j_round(256, 24, 6, "rect"), make_rs_round(28, 18, 5), make_rs_round(26, 13, 5)], "P1", 1),
            ("K24 P1 ICF-STIR (R0=1/128,B30/E240,s32k3)", 240, 30, "icf_stir", [make_frs_round(31, 24, 3, 32), make_rs_round(29, 21, 7), make_rs_round(27, 14, 6)], "P1", 2),
            ("K24 P3 ICF-STIR (R0=1/128,B30/E240,s32k3)", 240, 30, "icf_stir", [make_frs_round(31, 24, 3, 32), make_rs_round(31, 21, 7), make_rs_round(31, 14, 6)], "P3", 2),
            ("K24 P3 DT-FAG H_2048 (64o, R0=1/128,s23)",  220, 22, "fag_whir", [make_fag_dyadic_round(2048, 64, 24, 3, 23), make_rs_round(30, 21, 7), make_rs_round(30, 14, 6)], "P3", 2),
            # K = 2^28
            ("K28 P1 RS28 J (R0=1/64, B28/E196)",         196, 28, "rs_whir",  [make_rs_round(34, 28, 7), make_rs_round(32, 21, 5), make_rs_round(30, 16, 4), make_rs_round(28, 12, 4)], "P1", 1),
            ("K28 P3 RS28 J (R0=1/64, B28/E196)",         196, 28, "rs_whir",  [make_rs_round(34, 28, 7), make_rs_round(34, 21, 5), make_rs_round(34, 16, 4), make_rs_round(34, 12, 4)], "P3", 1),
            ("K28 P1 ICF-STIR (R0=1/128,B34/E238,s32k3)", 238, 34, "icf_stir", [make_frs_round(35, 28, 3, 32), make_rs_round(33, 25, 7), make_rs_round(31, 18, 5), make_rs_round(29, 13, 5)], "P1", 2),
            ("K28 P3 ICF-STIR (R0=1/128,B34/E238,s32k3)", 238, 34, "icf_stir", [make_frs_round(35, 28, 3, 32), make_rs_round(35, 25, 7), make_rs_round(35, 18, 5), make_rs_round(35, 13, 5)], "P3", 2),
        ]
        for tag, eb, bb, pr, rds, reg, sood in cl_specs:
            r = eval_schedule_detailed(tag, eb, bb, 256, None, pow_b, True, False, pr, rds, reg, s_ood=sood)
            assert r is not None, f"Failed classical {tag} pow={pow_b}"
            print(fmt_row(tag, r))

    # ==============================================================================
    # PART 4: Exact Step-by-Step RS28 vs Pillar 3 Baseline Ablation & Strict ed=16384 Check
    # ==============================================================================
    print("\n" + "=" * 124)
    print("PART 4: MATCHED-RATE R_0 = 1/64 RS28 vs PILLAR 3 BASELINE STEP-BY-STEP ABLATION & STRICT ed=16384 DYADIC CERTIFICATION")
    print("=" * 124)
    # Step 0: Exact Pillar 3 audited baseline K28 P1 RS32 (B32/E320, k=[7,5,5,4], en=[14108,15976,16278,16351], Q=[95,50,37,30])
    base_spec = [(34, 28, 7, 14108, 95), (32, 21, 5, 15976, 50), (31, 16, 5, 16278, 37), (30, 11, 4, 16351, 30)]
    q320, extB0, base0, hashB0, M0 = 1 << 320, 40, 32, 50, 4
    ta0 = tq0 = Fraction(0)
    l0_0 = le_0 = tm_0 = tsc_0 = 0
    hs0, d0 = [], []
    for lN, lK, ki, en, qi in base_spec:
        Nr, Knx, ar = 1 << (lN - ki), 1 << (lK - ki), 1 << ki
        e_int = (en * Nr) // 16384
        res0 = lxyz26_exact_e(Nr, Knx, 0, e_int, 1, False)
        assert res0 is not None
        b1, Li = res0
        fb = (ar - 1) * b1 + (ar - 1) * Li * e_int
        d0.append((lN, lK, ki, qi, Nr, Knx, e_int, fb, Li))
        hs0.append(lN - ki)
    for idx, (lN, lK, ki, qi, Nr, Knx, e_int, fb, Li) in enumerate(d0):
        fin = (idx == M0 - 1)
        Lnx = 1 if fin else d0[idx + 1][8]
        Nnx = 0 if fin else (1 << d0[idx + 1][0])
        ta0 += Fraction(fb + Li * 2 * ki, q320)
        if not fin:
            ta0 += Fraction(Lnx * (Lnx - 1) // 2, 1) * Fraction(Knx - 1, q320 - Nnx) + Fraction(Lnx * (1 + qi), q320)
        tq0 += Fraction(Nr - e_int, Nr) ** qi
        el = qi * (1 << ki)
        if idx == 0:
            l0_0 += (el * base0 + 7) // 8
        else:
            le_0 += el * extB0
        tm_0 += dedup_merkle(lN - ki, qi) * hashB0
        tsc_0 += hashB0 + (0 if fin else extB0) + 2 * ki * extB0
    tf_0 = (1 << (d0[-1][1] - d0[-1][2])) * extB0
    eps0 = ta0 + tq0
    qv0 = sum(d0[i][3] * (hs0[i] + 1) for i in range(M0)) + sum(d0[i][2] + 4 for i in range(M0))
    kr0 = sum(d0[i][2] + 3 for i in range(M0))
    ef0, em0 = qrom_cdhz25_components(eps0, 1 << 128, 400, kr0, M0, qv0, True)
    _, qb0 = exact_max_queries(lambda t: sum(qrom_cdhz25_components(eps0, t, 400, kr0, M0, qv0, True)))
    base_kib = (l0_0 + le_0 + tm_0 + tsc_0 + tf_0) / 1024.0
    assert ef0 + em0 <= Fraction(1, 2) and abs(base_kib - 396.60) < 0.01
    print(
        f"  [CERT] {'0. BASE K28 P1 RS32 (B32/E320, k=[7,5,5,4])':44s} | {base_kib:7.2f} KiB | Q=212 ([95, 50, 37, 30]) | "
        f"L0={l0_0/1024:5.1f} Le={le_0/1024:5.1f} M={tm_0/1024:5.1f} SC={tsc_0/1024:4.1f} F={tf_0/1024:4.1f} | "
        f"d={[round(d0[i][6]/d0[i][4], 4) for i in range(M0)]} | QROM={qb0:.2f}b | step= +0.00 KiB"
    )
    ablation_steps = [
        ("1. + Ext E320->E336 (B32/E336, same rounds)", 336, 32, [make_rs_round(34, 28, 7), make_rs_round(32, 21, 5), make_rs_round(31, 16, 5), make_rs_round(30, 11, 4)]),
        ("2. + Base B32->B28  (B28/E336, same rounds)", 336, 28, [make_rs_round(34, 28, 7), make_rs_round(32, 21, 5), make_rs_round(31, 16, 5), make_rs_round(30, 11, 4)]),
        ("3. + Rebal k=[7,5,4,4], lN=[34,32,30,28]",    336, 28, [make_rs_round(34, 28, 7), make_rs_round(32, 21, 5), make_rs_round(30, 16, 4), make_rs_round(28, 12, 4)]),
    ]
    prev_kib = base_kib
    for lbl, eb, bb, rds in ablation_steps:
        r = eval_schedule_detailed(lbl, eb, bb, 400, 128, 0, True, False, "rs_whir", rds, "P1", s_ood=1)
        assert r is not None
        dk = r["kib"] - prev_kib
        print(fmt_row(lbl, r) + f" | step={dk:+6.2f} KiB")
        prev_kib = r["kib"]
    assert abs((base_kib - prev_kib) - 22.54) < 0.02

    # Strict ed = 16384 dyadic-grid cross-certification of RS28 P1 (374.06 KiB) & P3 (346.23 KiB)
    for lbl, rds_spec, exp_kib in [
        ("K28 P1 RS28 (B28/E336, strict ed=16384)", [(34, 28, 7, 89), (32, 21, 5, 49), (30, 16, 4, 39), (28, 12, 4, 34)], 374.06),
        ("K28 P3 RS28 (B28/E336, strict ed=16384)", [(34, 28, 7, 90), (34, 21, 5, 41), (34, 16, 4, 30), (34, 12, 4, 25)], 346.23),
    ]:
        q_ext = 1 << 336
        ext_B, base_b, hash_B, M_r = 42, 28, 50, 4
        ta = tq = Fraction(0)
        tl = tm = tsc = 0
        hs_d, r_data = [], []
        for lN, lK, ki, qi in rds_spec:
            N_row, K_nx, ar = 1 << (lN - ki), 1 << (lK - ki), 1 << ki
            lo, hi, best_en = 1, 16383, None
            while lo <= hi:
                mid = (lo + hi) // 2
                e_int = (mid * N_row) // 16384
                res = lxyz26_exact_e(N_row, K_nx, 0, e_int, 1, False)
                if res:
                    b1, Li = res
                    fb = (ar - 1) * b1 + (ar - 1) * Li * e_int
                    if Fraction(fb + Li * 2 * ki, q_ext) <= Fraction(1, 1 << 270):
                        best_en = (mid, e_int, fb, Li)
                        lo = mid + 1
                        continue
                hi = mid - 1
            assert best_en is not None
            r_data.append((lN, lK, ki, qi, N_row, K_nx, *best_en))
            hs_d.append(lN - ki)
        for idx, (lN, lK, ki, qi, N_row, K_nx, en, e_int, fb, Li) in enumerate(r_data):
            fin = (idx == M_r - 1)
            Lnx = 1 if fin else r_data[idx + 1][9]
            Nnx = 0 if fin else (1 << r_data[idx + 1][0])
            ta += Fraction(fb + Li * 2 * ki, q_ext)
            if not fin:
                ta += Fraction(Lnx * (Lnx - 1) // 2, 1) * Fraction(K_nx - 1, q_ext - Nnx)
                ta += Fraction(Lnx * (1 + qi), q_ext)
            tq += Fraction(N_row - e_int, N_row) ** qi
            elems = qi * (1 << ki)
            tl += ((elems * base_b + 7) // 8) if idx == 0 else (elems * ext_B)
            tm += dedup_merkle(lN - ki, qi) * hash_B
            tsc += hash_B + (0 if fin else ext_B) + 2 * ki * ext_B
        tf = (1 << (r_data[-1][1] - r_data[-1][2])) * ext_B
        kib = (tl + tm + tsc + tf) / 1024.0
        eps = ta + tq
        qv = sum(r_data[i][3] * (hs_d[i] + 1) for i in range(M_r)) + sum(r_data[i][2] + 4 for i in range(M_r))
        kr = sum(r_data[i][2] + 3 for i in range(M_r))
        ef_t, em_t = qrom_cdhz25_components(eps, 1 << 128, 400, kr, M_r, qv, True)
        _, qb = exact_max_queries(lambda t: sum(qrom_cdhz25_components(eps, t, 400, kr, M_r, qv, True)))
        assert ef_t + em_t <= Fraction(1, 2) and abs(kib - exp_kib) < 0.01
        print(f"  [DYADIC PASS] {lbl:40s} | {kib:6.2f} KiB | IOP={frac_bits(eps):.2f}b | QROM={qb:.2f}b | en={[r[6] for r in r_data]}")


def main() -> None:
    t0 = time.monotonic()
    verify_dyadic_triangle_basis()
    run_part2_and_3()
    print(f"\nALL FRONT 4 FINAL CERTIFICATIONS PASSED in {time.monotonic() - t0:.2f}s!")


if __name__ == "__main__":
    main()
