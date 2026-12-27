#!/usr/bin/env python3
"""
verify_rbm_allorder_dp.py
Verifies the compiled C All-Order (d = 1..6) Block-Min & 2D-DP engine (rbm_allorder.c):
  1. Bit-exact (==) parity between eval_affine_simplex_dp (with exact max_wb =
     ((d - 1) * cap) / (alpha_w + beta_w * (d - 1))) and brute-force eval_simplex_interpolation
     across all multi-variable remainder edge cases (d = 3..6).
  2. Exact live GF(1009) RREF rank parity (exact_gfp_rank_vtight == block_min_rank_exact)
     for orders d = 1..5.
  3. Exact u128-safe 2D-DP verification on the N = 2^20, R = 1/32 Beyond-Johnson frontier
     for orders d = 1..6 (including the d = 6 config where max_wb = 181).
"""

import ctypes
from pathlib import Path

PILLAR_DIR = Path(__file__).resolve().parent.parent
LIB_PATH = PILLAR_DIR / "build" / "librbm_allorder.so"


def load_lib():
    lib = ctypes.CDLL(str(LIB_PATH))
    lib.eval_simplex_interpolation.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int64, ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int32), ctypes.c_int32,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.eval_affine_simplex_dp.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int64, ctypes.c_int64,
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.block_min_rank_exact.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int32), ctypes.c_size_t
    ]
    lib.block_min_rank_exact.restype = ctypes.c_uint64
    lib.exact_gfp_rank_vtight.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int32), ctypes.c_size_t, ctypes.c_uint64
    ]
    lib.exact_gfp_rank_vtight.restype = ctypes.c_uint64
    return lib


def u128(lo, hi):
    return int(lo.value) | (int(hi.value) << 64)


def run_dp(lib, d, m, K, W_lim, aw, bw, cap):
    nb_lo, nb_hi = ctypes.c_uint64(), ctypes.c_uint64()
    rbm_lo, rbm_hi = ctypes.c_uint64(), ctypes.c_uint64()
    v_lo, v_hi = ctypes.c_uint64(), ctypes.c_uint64()
    sb0_lo, sb0_hi = ctypes.c_uint64(), ctypes.c_uint64()
    B_tot, B0_max = ctypes.c_int64(), ctypes.c_int64()
    Bj_max = (ctypes.c_int64 * 6)()
    lib.eval_affine_simplex_dp(
        d, m, K, W_lim, aw, bw, cap,
        ctypes.byref(nb_lo), ctypes.byref(nb_hi),
        ctypes.byref(rbm_lo), ctypes.byref(rbm_hi),
        ctypes.byref(v_lo), ctypes.byref(v_hi),
        ctypes.byref(sb0_lo), ctypes.byref(sb0_hi),
        ctypes.byref(B_tot), ctypes.byref(B0_max), Bj_max,
    )
    return {
        "n_b": u128(nb_lo, nb_hi),
        "R_BM": u128(rbm_lo, rbm_hi),
        "v": u128(v_lo, v_hi),
        "sum_b0": u128(sb0_lo, sb0_hi),
        "B_tot": int(B_tot.value),
        "B0_max": int(B0_max.value),
        "Bj_max": [int(Bj_max[j]) for j in range(d)],
    }


def run_brute(lib, d, m, K, W_lim, aw, bw, cap):
    w_arr = (ctypes.c_int32 * d)(*[aw + bw * j for j in range(d)])
    nb = ctypes.c_uint64()
    rbm = ctypes.c_uint64()
    v_lo, v_hi = ctypes.c_uint64(), ctypes.c_uint64()
    sb0_lo, sb0_hi = ctypes.c_uint64(), ctypes.c_uint64()
    B_tot, B0_max = ctypes.c_int64(), ctypes.c_int64()
    Bj_max = (ctypes.c_int64 * 6)()
    lib.eval_simplex_interpolation(
        d, m, K, W_lim, w_arr, cap,
        ctypes.byref(nb), ctypes.byref(rbm),
        ctypes.byref(v_lo), ctypes.byref(v_hi),
        ctypes.byref(sb0_lo), ctypes.byref(sb0_hi),
        ctypes.byref(B_tot), ctypes.byref(B0_max), Bj_max,
    )
    return {
        "n_b": int(nb.value),
        "R_BM": int(rbm.value),
        "v": u128(v_lo, v_hi),
        "sum_b0": u128(sb0_lo, sb0_hi),
        "B_tot": int(B_tot.value),
        "B0_max": int(B0_max.value),
        "Bj_max": [int(Bj_max[j]) for j in range(d)],
    }


def main():
    print("=" * 88)
    print("ALL-ORDER PRIME-FIELD MCA: C 2D-DP, max_wb EXACTNESS & GF(1009) RREF VERIFIER")
    print("=" * 88)
    lib = load_lib()

    # 1. Bit-exact parity across all 7 multi-variable remainder edge cases
    print("[CHECK 1] Bit-exact parity: eval_affine_simplex_dp == eval_simplex_interpolation (7 edge cases)")
    edge_cases = [
        (3, 8, 100, 1200, 1, 1, 5,  16, 376),
        (3, 8, 100, 1200, 2, 3, 13, 18, 407),
        (4, 10, 100, 1500, 1, 1, 11, 121, 3553),
        (5, 10, 100, 1500, 1, 1, 14, 324, 8837),
        (6, 10, 100, 1500, 1, 1, 17, 797, 20545),
        (4, 12, 200, 3000, 3, 2, 19, None, None),
        (5, 12, 200, 3000, 2, 3, 23, None, None),
    ]
    for d, m, K, W_lim, aw, bw, cap, exp_nb, exp_rbm in edge_cases:
        dp = run_dp(lib, d, m, K, W_lim, aw, bw, cap)
        br = run_brute(lib, d, m, K, W_lim, aw, bw, cap)
        assert dp == br, f"DP vs brute mismatch at d={d}, aw={aw}, bw={bw}, cap={cap}: {dp} != {br}"
        if exp_nb is not None:
            assert dp["n_b"] == exp_nb and dp["R_BM"] == exp_rbm
    print("  PASSED: 7/7 multi-variable remainder edge cases match bit-for-bit (==)!")

    # 2. Live GF(1009) RREF rank parity for d = 1..5
    print("[CHECK 2] Live GF(1009) exact RREF rank parity: exact_gfp_rank_vtight == block_min_rank_exact")
    p_test = 1009
    rref_cases = [
        (1, 5, 1, 0, 3),
        (2, 5, 1, 1, 4),
        (3, 5, 1, 1, 4),
        (4, 5, 1, 1, 4),
        (5, 5, 1, 1, 4),
    ]
    for d, m, aw, bw, cap in rref_cases:
        pts = []
        def gen(j, rem, cur):
            if j == d:
                pts.extend(cur)
                return
            wj = aw + bw * j
            for val in range(rem // wj + 1):
                cur.append(val)
                gen(j + 1, rem - val * wj, cur)
                cur.pop()
        gen(0, cap, [])
        n_b = len(pts) // d
        arr = (ctypes.c_int32 * len(pts))(*pts)
        rbm = int(lib.block_min_rank_exact(d, m, arr, n_b))
        rk_gfp = int(lib.exact_gfp_rank_vtight(d, m, arr, n_b, p_test))
        assert rbm == rk_gfp, f"GF(1009) RREF mismatch at d={d}: R_BM={rbm} vs RREF={rk_gfp}"
        print(f"  d={d}, m={m}, |B|={n_b:3d}: R_BM = {rbm:4d} == GF(1009) RREF = {rk_gfp:4d} [EXACT!]")

    # 3. Verify d = 1..6 frontier configs at N = 2^20, R = 1/32 (incl. d = 6 max_wb = 181)
    print("[CHECK 3] All-order d = 1..6 exact 2D-DP frontier check at N = 2^20, R = 1/32")
    N = 1 << 20
    K = 1 << 15
    frontier = [
        (1, 14,  1, 0,   7, 168192,  71),
        (2, 30,  1, 1,  32, 150891, 138),
        (3, 48,  2, 3, 144, 142187, 208),
        (4, 72,  1, 1, 112, 136840, 300),
        (5, 104, 1, 1, 161, 133170, 422),
        (6, 132, 1, 1, 218, 130653, 526),
    ]
    for d, m, aw, bw, cap, A, exp_B in frontier:
        W_lim = m * A - 1
        dp = run_dp(lib, d, m, K, W_lim, aw, bw, cap)
        assert dp["v"] > N * dp["R_BM"], f"No interpolation surplus at d={d}"
        assert dp["B_tot"] == exp_B, f"B_tot mismatch at d={d}: {dp['B_tot']} vs {exp_B}"
        if d == 6:
            # Verify exact max_wb = (5 * 218) // 6 = 181 is reached (not truncated at 180!)
            assert dp["n_b"] == 277584357 and dp["R_BM"] == 870088057378 and dp["v"].bit_length() < 120
        print(f"  d={d} (m={m:3d}, cap={cap:3d}, B={dp['B_tot']:3d}): |B|={dp['n_b']:10d}, R_BM={dp['R_BM']:13d}, v={dp['v']:18d} > N*R_BM [PASS!]")

    print("=" * 88)
    print("ALL 3/3 C 2D-DP & GF(1009) RREF CHECKS PASSED WITH 0 WARNINGS!")
    print("=" * 88)


if __name__ == "__main__":
    main()
