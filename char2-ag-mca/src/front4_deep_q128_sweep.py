#!/usr/bin/env python3
"""
Front 4 Full-Range Exact-Fraction True Q-128 Optimizer & Certifier:
Testing whether Binary Capacity Folded WHIR / STIR / FAG-WHIR (with full k_0 >= 1,
s_0 in {8, 16, 32, 64, 128, 256}, 2-to-4 rounds, R_0 in {1/32, 1/64, 1/128}) shatters
our audited Pillar 3 True Q-128 baseline (< 160 KiB, 50 B hash, 0b PoW, CDHZ25 Thm 11.3,
Shared SUM, zero conjectures!) across K in {2^20, 2^24, 2^28} -- OR hits a sharp Leaf Wall!

Zero external dependencies; runs cleanly under `python3 -W error`.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from functools import lru_cache

from front4_binary_q128_whir_frontier import (
    eval_binary_schedule,
    make_fag_round,
    make_frs_round,
    make_rs_round,
)


def run_deep_sweep() -> None:
    print("=" * 128)
    print("FRONT 4 DEEP SWEEP: FULL (s_0, k_0, R_0, M) SPACE FOR TRUE Q-128 (50 B HASH, 0b PoW, CDHZ25 THM 11.3, SHARED SUM)")
    print("Targets to Beat (Pillar 3 Audited Champions, 50 B, 0b PoW, Shared SUM):")
    print("  K=2^20: H_128 J = 180.67 (P1) / 168.20 (P3) KiB | RS20 J (R0=1/128) = 169.27 (P1) / 160.56 (P3) KiB")
    print("  K=2^24: RS24  J = 277.45 (P1) / 259.28 (P3) KiB | H_256 J = 282.37 (P1) KiB")
    print("  K=2^28: RS32  J = 396.60 (P1) KiB               | T_28  J = 362.05 (P3) KiB")
    print("=" * 128)

    # ------------------------------------------------------------------
    # 1. K = 2^20: Full sweep over s0 in {16, 32, 64, 128, 256}, k0 in {1..5}, 2 & 3 rounds!
    # Also test BOTH Shared SUM and Domain-Separated MAX!
    # ------------------------------------------------------------------
    print("\n--- 1. K = 2^20 BINARY ICF-WHIR & ICF-STIR (FULL s_0=16..256, k_0=1..5, 2 & 3 ROUNDS) ---")
    best_k20: dict[str, dict] = {}

    def rec(d: dict, key: str, res: dict | None) -> None:
        if res is None:
            return
        if key not in d or res["kib"] < d[key]["kib"]:
            d[key] = res

    # Base fields: B24 (24b, 3B -> F_2^336 = 42B), B26 (26b, 3.25B -> F_2^338 = 43B), B28 (28b, 3.5B -> F_2^336 = 42B)
    # Note: for R0=1/64 (lN0=26) with k0=1, N_row = 2^25 <= 2^26 - 1 => needs base_b >= 26!
    #       for R0=1/64 (lN0=26) with k0=2, N_row = 2^24 <= 2^25 - 1 => needs base_b >= 25 (or 26)!
    #       for R0=1/64 (lN0=26) with k0=3, N_row = 2^23 <= 2^24 - 1 => fits in B24!
    #       for R0=1/32 (lN0=25) with k0=2, N_row = 2^23 <= 2^24 - 1 => fits in B24!
    #       for R0=1/128 (lN0=27) with k0=1, N_row = 2^26 => needs base_b >= 27 (e.g. B28 / F_2^336)!
    #       for R0=1/128 (lN0=27) with k0=2, N_row = 2^25 => fits in B26 / F_2^338!
    field_specs_k20 = [
        ("B24/E336", 24, 336),
        ("B26/E338", 26, 338),
        ("B28/E336", 28, 336),
    ]
    for ftag, base_b, ext_b in field_specs_k20:
        for lN0, rtag in [(25, "R0=1/32"), (26, "R0=1/64"), (27, "R0=1/128")]:
            for k0 in (1, 2, 3, 4):
                if (lN0 - k0) > base_b - 1:
                    continue
                for s0 in (16, 32, 64, 128, 256):
                    leaf_elems = s0 * (1 << k0)
                    if leaf_elems < 64 or leaf_elems > 512:
                        continue
                    lK1 = 20 - k0
                    r0 = make_frs_round(lN0, 20, k0, s0)
                    for reg in ("P1", "P3"):
                        # 3-round schedules: K: 20 -> lK1 -> lK2 -> 8..9 (ideal when k0 = 1..3!)
                        for k1 in (4, 5, 6):
                            lK2 = lK1 - k1
                            if lK2 < 11 or lK2 > 14:
                                continue
                            k2 = lK2 - 8
                            if k2 < 3 or k2 > 6:
                                continue
                            lN1_opts = [lN0 - 1, lN0 - 2] if reg == "P1" else [lN0]
                            lN2_opts = [lN0 - 2, lN0 - 3, lN0 - 4] if reg == "P1" else [lN0]
                            for lN1 in lN1_opts:
                                for lN2 in lN2_opts:
                                    if reg == "P1" and lN2 >= lN1:
                                        continue
                                    # ICF-STIR (Round 0 = ICF-FRS, Rounds 1,2 = plain RS s=1!)
                                    r1 = make_rs_round(lN1, lK1, k1)
                                    r2 = make_rs_round(lN2, lK2, k2)
                                    if not (reg == "P1" and (r1["n_blk"] > r0["n_blk"] or r2["n_blk"] > r1["n_blk"])):
                                        lbl = f"K20 {reg} {ftag} ICF-STIR {rtag} s0={s0},k0={k0} ({lN1},{k1})({lN2},{k2})"
                                        res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_stir", [r0, r1, r2], reg, s_ood=2)
                                        rec(best_k20, f"K20 {reg} {rtag} ICF-STIR ({ftag})", res)
                                    # ICF-WHIR (Round 0 = ICF-FRS, Round 1 = RS or FRS s1=16/32, Round 2 = RS!)
                                    for s1 in (1, 16, 32):
                                        if s1 > 1 and (s1 * (1 << k1)) > 256:
                                            continue
                                        r1w = make_rs_round(lN1, lK1, k1) if s1 == 1 else make_frs_round(lN1, lK1, k1, s1)
                                        if reg == "P1" and (r1w["n_blk"] > r0["n_blk"] or r2["n_blk"] > r1w["n_blk"]):
                                            continue
                                        lbl = f"K20 {reg} {ftag} ICF-WHIR {rtag} s0={s0},k0={k0},s1={s1} ({lN1},{k1})({lN2},{k2})"
                                        res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_whir", [r0, r1w, r2], reg, s_ood=2)
                                        rec(best_k20, f"K20 {reg} {rtag} ICF-WHIR ({ftag})", res)
                        # Also 2-round schedules when k0 >= 3 (lK1 <= 17 -> k1 = 6..8 -> lK2 = 8..10)
                        if lK1 <= 17:
                            for k1 in range(6, 9):
                                if lK1 - k1 < 7 or lK1 - k1 > 10:
                                    continue
                                lN1_opts = [lN0 - 1, lN0 - 2] if reg == "P1" else [lN0]
                                for lN1 in lN1_opts:
                                    r1 = make_rs_round(lN1, lK1, k1)
                                    if reg == "P1" and r1["n_blk"] > r0["n_blk"]:
                                        continue
                                    lbl = f"K20 {reg} {ftag} ICF-STIR-2R {rtag} s0={s0},k0={k0} ({lN1},{k1})"
                                    res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "icf_stir", [r0, r1], reg, s_ood=2)
                                    rec(best_k20, f"K20 {reg} {rtag} ICF-STIR ({ftag})", res)
                                    lbl2 = f"K20 {reg} {ftag} ICF-WHIR-2R {rtag} s0={s0},k0={k0} ({lN1},{k1})"
                                    res2 = eval_binary_schedule(lbl2, ext_b, base_b, 400, 128, 0, True, False, "icf_whir", [r0, r1], reg, s_ood=2)
                                    rec(best_k20, f"K20 {reg} {rtag} ICF-WHIR ({ftag})", res2)

    for k in sorted(best_k20):
        r = best_k20[k]
        print(
            f"  [CERT] {k:40s} | {r['kib']:7.2f} KiB | Q={r['tot_q']:3d} ({r['ts']}) | "
            f"d={r['deltas']} L={r['Ls']} H={r['Hs']} | {r['label']}"
        )

    # ------------------------------------------------------------------
    # 2. Check H_512 (F_2^18) & H_1024 (F_2^20) FAG-WHIR at K = 2^20!
    # On H_1024 (q=1024, base_b=20, ext_b=320): ord(tau) = 2^20 - 1 = 3*5^2*11*31*41 (factors: 31, 41, 55, 75, 123, 155!)
    # Rectangular subcode R(512, 512) has K_row = 2^18 => k0 = 2 (ONLY 4 ROWS!!)!
    # With n_orb = 16 orbits: N_row = 16 * (2^20 - 1) ~ 2^24 => N_0 ~ 2^26 (EXACT R0 = 1/64!!)!
    # With n_orb = 32 orbits: N_row = 32 * (2^20 - 1) ~ 2^25 => N_0 ~ 2^27 (EXACT R0 = 1/128!!)!
    # With s0 = 55 or 75 or 123 and k0 = 2: leaf_elems = 4 * s0 = 220..492 base elements (550B..1230B)!
    # ------------------------------------------------------------------
    print("\n--- 2. K = 2^20 BINARY tau-FOLDED HERMITIAN FAG-WHIR (H_512 / F_2^18 & H_1024 / F_2^20!) ---")
    best_fag: dict[str, dict] = {}
    fag_cands = [
        ("H_512 (16o, R0=1/64)",   512, 16, 18, 324, 4, [21, 27, 45, 63]),   # 2^18 - 1 = 262143 = 3^3*7*19*73
        ("H_512 (32o, R0=1/128)",  512, 32, 18, 324, 4, [21, 27, 45, 63]),
        ("H_1024 (8o, R0=1/32)",  1024,  8, 20, 320, 2, [33, 55, 75, 123]),  # 2^20 - 1 = 3*5^2*11*31*41
        ("H_1024 (16o, R0=1/64)", 1024, 16, 20, 320, 2, [33, 55, 75, 123]),
        ("H_1024 (32o, R0=1/128)",1024, 32, 20, 320, 2, [33, 55, 75, 123]),
    ]
    for ftag, qh, norb, base_b, ext_b, k0, s0_list in fag_cands:
        lK1 = 20 - k0
        for s0 in s0_list:
            r0 = make_fag_round(qh, norb, 20, k0, s0, rect_subcode=True)
            lN0_eff = r0["N_tot"].bit_length()
            for reg in ("P1", "P3"):
                for k1 in (5, 6):
                    lK2 = lK1 - k1
                    if lK2 < 10 or lK2 > 13:
                        continue
                    k2 = lK2 - 8
                    if k2 < 2 or k2 > 5:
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
                            lbl = f"K20 {reg} FAG-WHIR {ftag} s0={s0} ({lN1},{k1})({lN2},{k2})"
                            res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, "fag_whir", [r0, r1, r2], reg, s_ood=2)
                            rec(best_fag, f"K20 {reg} FAG-WHIR {ftag}", res)

    for k in sorted(best_fag):
        r = best_fag[k]
        print(
            f"  [CERT] {k:40s} | {r['kib']:7.2f} KiB | Q={r['tot_q']:3d} ({r['ts']}) | "
            f"d={r['deltas']} L={r['Ls']} H={r['Hs']} | {r['label']}"
        )

    # ------------------------------------------------------------------
    # 3. Also test K = 2^24 & K = 2^28 with optimal small k0 = 1..3, big s0 = 64..256!
    # ------------------------------------------------------------------
    print("\n--- 3. K = 2^24 & K = 2^28 BINARY ICF-STIR & ICF-WHIR (FULL s_0=32..256, k_0=1..3!) ---")
    best_24_28: dict[str, dict] = {}
    for lK0, base_b, ext_b, lN0_list in [
        (24, 28, 336, [(29, "R0=1/32"), (30, "R0=1/64"), (31, "R0=1/128")]),
        (24, 30, 330, [(30, "R0=1/64"), (31, "R0=1/128")]),
        (28, 32, 352, [(33, "R0=1/32"), (34, "R0=1/64")]),
        (28, 34, 340, [(34, "R0=1/64"), (35, "R0=1/128")]),
    ]:
        for lN0, rtag in lN0_list:
            for k0 in (1, 2, 3):
                if (lN0 - k0) > base_b - 1:
                    continue
                for s0 in (32, 64, 128, 256):
                    if s0 * (1 << k0) > 512:
                        continue
                    lK1 = lK0 - k0
                    r0 = make_frs_round(lN0, lK0, k0, s0)
                    for reg in ("P1", "P3"):
                        # 3-round (for K=2^24) or 4-round (for K=2^28)
                        if lK0 == 24:
                            for k1 in (6, 7, 8):
                                lK2 = lK1 - k1
                                if lK2 < 12 or lK2 > 16:
                                    continue
                                for k2 in (4, 5, 6):
                                    lK3 = lK2 - k2
                                    if lK3 < 7 or lK3 > 10:
                                        continue
                                    lN1 = lN0 - 2 if reg == "P1" else lN0
                                    lN2 = lN0 - 4 if reg == "P1" else lN0
                                    r1 = make_rs_round(lN1, lK1, k1)
                                    r2 = make_rs_round(lN2, lK2, k2)
                                    if reg == "P1" and (r1["n_blk"] > r0["n_blk"] or r2["n_blk"] > r1["n_blk"]):
                                        continue
                                    for proto in ("icf_stir", "icf_whir"):
                                        lbl = f"K24 {reg} B{base_b} {proto} {rtag} s0={s0},k0={k0} ({lN1},{k1})({lN2},{k2})"
                                        res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, proto, [r0, r1, r2], reg, s_ood=2)
                                        rec(best_24_28, f"K24 {reg} {rtag} {proto.upper()} (B{base_b})", res)
                        else:  # K = 2^28: 4 rounds (28 -> lK1 -> lK2 -> lK3 -> 8)
                            for k1 in (6, 7, 8):
                                lK2 = lK1 - k1
                                for k2 in (5, 6):
                                    lK3 = lK2 - k2
                                    if lK3 < 12 or lK3 > 15:
                                        continue
                                    k3 = lK3 - 8
                                    if k3 < 4 or k3 > 6:
                                        continue
                                    lN1 = lN0 - 2 if reg == "P1" else lN0
                                    lN2 = lN0 - 4 if reg == "P1" else lN0
                                    lN3 = lN0 - 6 if reg == "P1" else lN0
                                    r1 = make_rs_round(lN1, lK1, k1)
                                    r2 = make_rs_round(lN2, lK2, k2)
                                    r3 = make_rs_round(lN3, lK3, k3)
                                    if reg == "P1" and (r1["n_blk"] > r0["n_blk"] or r2["n_blk"] > r1["n_blk"] or r3["n_blk"] > r2["n_blk"]):
                                        continue
                                    for proto in ("icf_stir", "icf_whir"):
                                        lbl = f"K28 {reg} B{base_b} {proto} {rtag} s0={s0},k0={k0}"
                                        res = eval_binary_schedule(lbl, ext_b, base_b, 400, 128, 0, True, False, proto, [r0, r1, r2, r3], reg, s_ood=2)
                                        rec(best_24_28, f"K28 {reg} {rtag} {proto.upper()} (B{base_b})", res)

    for k in sorted(best_24_28):
        r = best_24_28[k]
        print(
            f"  [CERT] {k:40s} | {r['kib']:7.2f} KiB | Q={r['tot_q']:3d} ({r['ts']}) | "
            f"d={r['deltas']} L={r['Ls']} H={r['Hs']} | {r['label']}"
        )

    # ------------------------------------------------------------------
    # 4. Also check PURE BINARY UNFOLDED RS-WHIR WITH GREEDY REBALANCING & RATE-QUARTERING AT TRUE Q-128
    #    (to be 100% apples-to-apples fair on what beats 160.56 KiB!)
    # ------------------------------------------------------------------
    print("\n--- 4. APPLES-TO-APPLES CHECK: UNFOLDED BINARY RS-WHIR (REBALANCED, 50 B, 0b PoW, SHARED SUM) ---")
    for base_b, ext_b, lK0, lN0, rds, reg, tag in [
        (20, 320, 20, 27, [make_rs_round(27, 20, 8), make_rs_round(23, 12, 4)], "P1", "K20 P1 RS20 R0=1/128 (rebal)"),
        (20, 320, 20, 27, [make_rs_round(27, 20, 8), make_rs_round(27, 12, 4)], "P3", "K20 P3 RS20 R0=1/128 (rebal)"),
        (20, 320, 20, 26, [make_rs_round(26, 20, 8), make_rs_round(22, 12, 4)], "P1", "K20 P1 RS20 R0=1/64 (rebal)"),
        (24, 336, 24, 30, [make_rs_round(30, 24, 7), make_rs_round(28, 17, 5), make_rs_round(27, 12, 4)], "P1", "K24 P1 RS24 R0=1/64 (rebal)"),
        (24, 336, 24, 30, [make_rs_round(30, 24, 7), make_rs_round(30, 17, 4), make_rs_round(30, 13, 5)], "P3", "K24 P3 RS24 R0=1/64 (rebal)"),
    ]:
        res = eval_binary_schedule(tag, ext_b, base_b, 400, 128, 0, True, False, "rs_whir", rds, reg, s_ood=1)
        if res:
            print(f"  [CERT] {tag:40s} | {res['kib']:7.2f} KiB | Q={res['tot_q']:3d} ({res['ts']}) | d={res['deltas']} QROM={res['qrom_bits']:.2f}b")


if __name__ == "__main__":
    t0 = time.monotonic()
    run_deep_sweep()
    print(f"\nDEEP SWEEP COMPLETED in {time.monotonic() - t0:.2f}s!")
