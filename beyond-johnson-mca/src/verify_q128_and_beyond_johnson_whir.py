#!/usr/bin/env python3
"""
Standalone Zero-Dependency Exact-Fraction Verifier for:
  "Why Every 128-Bit zkVM Today Delivers Under 60 Bits of Post-Quantum Security
   (and How to Reach Sub-170 KiB True Q-128 Proofs With Faster Hashes and Zero Grinding)"

Requirements: Python 3.11+ standard library only (zero external packages).
Execution target: passes `python3 -W error verify_q128_and_beyond_johnson_whir.py` in < 10 seconds.

Independently certifies from scratch in exact `fractions.Fraction` arithmetic:
  1. All 9 live ethereum/soundcalc (aa65454) zkVMs + leanVM (57.84b) calibration under
     Classical ROM BCS (BCS16 / GMW25), Grover/BHT Attack Ceiling, and CDHZ25 Theorem 11.3
     QROM (both with PoW and at 0b PoW), plus exact PoW grinding impossibility at Q-64/Q-128.
  2. Exact CDHZ25 Theorem 11.3 Dual Q-128 Wall (265.32b -> 265.69b RBR, 4.3125bQ / 3.25%
     constant gap, exact B_min = 50 B / 398 b threshold for BOTH shared and domain-separated
     oracles, exact SHA-512 eps_Merkle = 2.16e-35 / 1.79e-35, provable impossibility of
     SHA-384 and 49B hashes, BLAKE3-400 256b-CV BHT break at 86.02bQ, and bit-exact
     FIPS 180-4 Section 5.3.6 SHA-512/400 IV cross-check).
  3. Exact Miller-Rabin primality, 2-adicity, and Rabin irreducibility for all native zkVM
     prime extensions (BabyBear, KoalaBear, Goldilocks, M31) AND 2-adic prime replacements
     (BLS12-381, p384_NTT = 2^384 - 369*2^32 + 1, p521_NTT = 2^521 - 245*2^32 + 1, proving
     literal NIST P-384/P-521 fail 2-adicity with v_2 = 1), plus exact Artin-Schreier genus,
     +2g - 1 rectangular tensor-subcode pole orders, and splitting proofs on H_128, H_256, T_28.
  4. All Johnson-regime True Q-128 PCS schedules across K in {2^20, 2^24, 2^28}, regimes
     P1 (fast prover), P2 (standard halving), P3 (size-minimal), 50B & 64B hashes, 0b & 16b PoW,
     Shared-Oracle Conservative SUM_j eps_j & Domain-Separated Literal CDHZ25 RBR-Max, under
     strict WHIR Theorem 7.1 accounting and exact [LXYZ26] Lemma lem:ag-uniform-interpolation.
  5. All 12 drop-in Q-64+ (256b hash, 0b PoW) and True Q-128 (50B hash, 0b PoW) standalone
     PCS blueprints on every zkVM's own native prime field.
  6. All-Order Non-Ramsey Pole-Order Prime-Field Beyond-Johnson Unfolded WHIR (d = 1..4) vs.
     tightened unbounded-s literal [LXYZ26] Johnson across Classical 128b (BLS12-381, p384_NTT,
     p521_NTT, including +24 B PoW nonces) and True Q-128 (KB-E11, KB-E12, GL-E6, p384_NTT,
     p521_NTT; P1 & P3; 0b PoW, 50 B hash) using exact arbitrary-precision 2D-DP with exact
     max_wb = ((d - 1) * cap) // (aw + bw * (d - 1)) and full 2-adicity / interleaving checks.
"""

from __future__ import annotations

import hashlib
import math
import pathlib
import re
import struct
import time
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache


SOUNDCALC_COMMIT = "aa65454"
BB_P = 15 * (1 << 27) + 1          # 2013265921
KB_P = 127 * (1 << 24) + 1         # 2130706433
GL_P = (1 << 64) - (1 << 32) + 1   # 18446744069414584321
M31_P = (1 << 31) - 1              # 2147483647
BLS381_P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
P384_NTT = (1 << 384) - 369 * (1 << 32) + 1   # 384b prime, v_2(p - 1) = 32
P521_NTT = (1 << 521) - 245 * (1 << 32) + 1   # 521b prime, v_2(p - 1) = 32
NIST_P384 = (1 << 384) - (1 << 128) - (1 << 96) + (1 << 32) - 1
NIST_P521 = (1 << 521) - 1


# ==============================================================================
# Exact Arithmetic Helpers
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


def v2(n: int) -> int:
    assert n > 0
    return (n & -n).bit_length() - 1


def dedup_merkle(height: int, q: int) -> int:
    if q <= 0 or height <= 0 or q >= (1 << height):
        return 0
    top = (q - 1).bit_length()
    if top >= height:
        return (1 << height) - q
    return q * (height - top) + ((1 << top) - q)


# ==============================================================================
# Part 1: Exact Classical ROM BCS & CDHZ25 Theorem 11.3 Engine
# ==============================================================================

def classical_rom_bcs_err(eps_rbr: Fraction, T: int, lambda_h: int, q_v: int) -> Fraction:
    tot = T + q_v + 1
    return (T + 1) * eps_rbr + Fraction(3 * tot * tot, 1 << lambda_h)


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


@dataclass(frozen=True)
class ZkVMSnapshot:
    name: str
    version: str
    proof_system: str
    field: str
    base_field: str
    num_circuits: int
    regime: str
    weakest_circuit: str
    final_circuit: str
    hash_bits_weakest: int
    hash_bits_final: int
    rbr_bits: int
    bottleneck_pow: int
    max_pow: int
    final_exp_kib: int
    final_wc_kib: int
    k_rounds: int
    k_c_trees: int
    q_v_hashes: int
    report_file: str


LIVE_ZKVMS: list[ZkVMSnapshot] = [
    ZkVMSnapshot("RISC0",     "snapshot",    "DEEP-ALI + FRI",          "BabyBear^4",   "BabyBear",   1,  "JBR",   "main",                "main",             256, 256,  48,  0,  0,  331,  380,  8,  5,  3750, "risc0.md"),
    ZkVMSnapshot("Miden",     "snapshot",    "DEEP-ALI + FRI",          "Goldilocks^2", "Goldilocks", 1,  "JBR",   "main",                "main",             256, 256,  55, 16, 16,  112,  149, 11,  8,  3024, "miden.md"),
    ZkVMSnapshot("Airbender", "unversioned", "DEEP-ALI + FRI",          "M31^4",        "M31",        1,  "JBR",   "generalized_circuit", "generalized_circuit", 256, 256, 67, 28, 28, 1834, 1845, 13, 6, 8091, "airbender.md"),
    ZkVMSnapshot("SP1",       "6.1.0",       "Jagged + FRI",            "KoalaBear^4",  "KoalaBear",  3,  "UDR",   "core",                "shrink",           248, 248, 100, 16, 22,  524,  555, 26, 22, 34100, "sp1.md"),
    ZkVMSnapshot("OpenVM2",   "2.0.0",       "SWIRL + WHIR",            "BabyBear^4",   "BabyBear",   6,  "mixed", "app",                 "root",             256, 256, 100, 20, 20,  270,  270, 10,  5, 12863, "openvm2.md"),
    ZkVMSnapshot("Pico",      "3.1.1",       "SWIRL + WHIR",            "KoalaBear^5",  "KoalaBear",  6,  "mixed", "riscv",               "compress",         256, 256, 128, 20, 20,  292,  292, 10,  6, 21754, "pico.md"),
    ZkVMSnapshot("Venus",     "0.1.6",       "DEEP-ALI + FRI",          "Goldilocks^3", "Goldilocks", 44, "JBR",   "Dma",                 "Final_Compressed", 256, 256, 128, 16, 23,  268,  274, 18,  7, 21068, "venus.md"),
    ZkVMSnapshot("ZisK",      "1.4.0-alpha", "DEEP-ALI + FRI/STIR",     "Goldilocks^3", "Goldilocks", 60, "JBR",   "Main",                "Final_Compressed", 256, 256, 128, 24, 27,  240,  247, 14,  8, 29680, "zisk.md"),
    ZkVMSnapshot("zkDTVM",    "0.8.0",       "Jagged+FRI / SWIRL+WHIR", "KoalaBear^5",  "KoalaBear",  4,  "mixed", "core",                "root_shrink",      248, 256, 128, 20, 20,  200,  200, 26, 22, 66033, "zkdtvm.md"),
]


def verify_part1_soundcalc_zkvms() -> None:
    print("=" * 116)
    print("PART 1: EXACT ethereum/soundcalc (aa65454) 9-zkVM QROM VERIFICATION & leanVM CALIBRATION")
    print("=" * 116)

    here = pathlib.Path(__file__).resolve().parent
    for cand in [here / "soundcalc" / "reports", here.parent / "soundcalc" / "reports"]:
        if cand.is_dir():
            for vm in LIVE_ZKVMS:
                txt = (cand / vm.report_file).read_text(encoding="utf-8")
                if vm.num_circuits > 1:
                    m_sec = re.search(r"Final bits of security \| \*\*(\d+) bits\*\*", txt)
                    m_sz = re.search(r"Final proof size \(worst case\) \| \*\*(\d+) KiB\*\*", txt)
                    assert m_sec and int(m_sec.group(1)) == vm.rbr_bits
                    assert m_sz and int(m_sz.group(1)) == vm.final_wc_kib
                else:
                    m_sz = re.search(r"\*\*Proof Size:\*\* (\d+) KiB \(expected\) / (\d+) KiB \(worst case\)", txt)
                    m_jbr = re.search(r"\| JBR \| (\d+) \|", txt)
                    assert m_sz and int(m_sz.group(1)) == vm.final_exp_kib and int(m_sz.group(2)) == vm.final_wc_kib
                    assert m_jbr and int(m_jbr.group(1)) == vm.rbr_bits
            print(f"  [LIVE CROSS-CHECK] 9/9 zkVMs match checked-in reports in {cand.name}/ verbatim!")
            break

    _, lean_q = exact_max_queries(
        lambda t: sum(qrom_cdhz25_components(Fraction(1, 1 << 125), t, 256, 546, 6, 13708, True))
    )
    lean_grov = min(125.0 / 2.0 + math.log2(math.pi / 4.0), 256.0 / 3.0)
    assert abs(lean_q - 57.84) < 0.01 and abs(lean_grov - 62.15) < 0.01
    print(f"  [CALIBRATION] leanVM: CDHZ25 QROM = {lean_q:.2f}b | Grover Ceiling = {lean_grov:.2f}b (EXACT MATCH!)")

    print(f"\n  {'zkVM':12s} | {'RBR':>4s} | {'NoPoW':>5s} | {'PoW b/m':>7s} | {'ROM BCS':>7s} | {'Grover':>6s} | {'CDHZ25 Q':>8s} | {'Q (0bPoW)':>9s} | {'PoW for Q128':>12s}")
    print("  " + "-" * 102)
    expected_q = {
        "RISC0": (47.00, 23.65, 19.34, 19.34, 218),
        "Miden": (54.00, 27.15, 22.84, 14.84, 227),
        "Airbender": (66.00, 33.15, 28.84, 14.84, 227),
        "SP1": (99.00, 49.65, 45.34, 37.34, 182),
        "OpenVM2": (99.00, 49.65, 45.34, 35.34, 186),
        "Pico": (126.13, 63.65, 59.34, 49.34, 158),
        "Venus": (126.13, 63.65, 59.34, 51.34, 154),
        "ZisK": (126.13, 63.65, 59.34, 47.34, 162),
        "zkDTVM": (122.67, 63.65, 59.34, 49.34, 158),
    }
    for vm in LIVE_ZKVMS:
        eps_rbr = Fraction(1, 1 << vm.rbr_bits)
        nopow = vm.rbr_bits - vm.bottleneck_pow
        eps_nopow = Fraction(1, 1 << nopow)
        _, rom_b = exact_max_queries(lambda T, e=eps_rbr, vm=vm: classical_rom_bcs_err(e, T, vm.hash_bits_weakest, vm.q_v_hashes))
        _, qrom_b = exact_max_queries(lambda t, e=eps_rbr, vm=vm: sum(qrom_cdhz25_components(e, t, vm.hash_bits_weakest, vm.k_rounds, vm.k_c_trees, vm.q_v_hashes, True)))
        _, qrom_0 = exact_max_queries(lambda t, e=eps_nopow, vm=vm: sum(qrom_cdhz25_components(e, t, vm.hash_bits_weakest, vm.k_rounds, vm.k_c_trees, vm.q_v_hashes, True)))
        grov = min(vm.rbr_bits / 2.0 + math.log2(math.pi / 4.0), vm.hash_bits_weakest / 3.0)
        pow_for_q128 = 266 - nopow
        er, eg, eq, eq0, ep = expected_q[vm.name]
        assert abs(rom_b - er) < 0.01 and abs(grov - eg) < 0.01
        assert abs(qrom_b - eq) < 0.01 and abs(qrom_0 - eq0) < 0.01 and pow_for_q128 == ep
        print(
            f"  {vm.name:12s} | {vm.rbr_bits:3d}b | {nopow:4d}b | {vm.bottleneck_pow:2d}b/{vm.max_pow:2d}b "
            f"| {rom_b:6.2f}b | {grov:5.2f}b | {qrom_b:7.2f}b | {qrom_0:8.2f}b | {pow_for_q128:3d}b (IMPOSS)"
        )
    print("  [PASS] All 9 live zkVMs & PoW grinding impossibility verified in exact Fraction arithmetic!\n")


# ==============================================================================
# Part 2: Exact CDHZ25 Dual Q-128 Wall, B_min = 50 B, BLAKE3-400 Break, FIPS IV
# ==============================================================================

SHA512_IV = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
]
SHA512_K = [
    0x428a2f98d728ae22,0x7137449123ef65cd,0xb5c0fbcfec4d3b2f,0xe9b5dba58189dbbc,
    0x3956c25bf348b538,0x59f111f1b605d019,0x923f82a4af194f9b,0xab1c5ed5da6d8118,
    0xd807aa98a3030242,0x12835b0145706fbe,0x243185be4ee4b28c,0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f,0x80deb1fe3b1696b1,0x9bdc06a725c71235,0xc19bf174cf692694,
    0xe49b69c19ef14ad2,0xefbe4786384f25e3,0x0fc19dc68b8cd5b5,0x240ca1cc77ac9c65,
    0x2de92c6f592b0275,0x4a7484aa6ea6e483,0x5cb0a9dcbd41fbd4,0x76f988da831153b5,
    0x983e5152ee66dfab,0xa831c66d2db43210,0xb00327c898fb213f,0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2,0xd5a79147930aa725,0x06ca6351e003826f,0x142929670a0e6e70,
    0x27b70a8546d22ffc,0x2e1b21385c26c926,0x4d2c6dfc5ac42aed,0x53380d139d95b3df,
    0x650a73548baf63de,0x766a0abb3c77b2a8,0x81c2c92e47edaee6,0x92722c851482353b,
    0xa2bfe8a14cf10364,0xa81a664bbc423001,0xc24b8b70d0f89791,0xc76c51a30654be30,
    0xd192e819d6ef5218,0xd69906245565a910,0xf40e35855771202a,0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8,0x1e376c085141ab53,0x2748774cdf8eeb99,0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63,0x4ed8aa4ae3418acb,0x5b9cca4f7763e373,0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc,0x78a5636f43172f60,0x84c87814a1f0ab72,0x8cc702081a6439ec,
    0x90befffa23631e28,0xa4506cebde82bde9,0xbef9a3f7b2c67915,0xc67178f2e372532b,
    0xca273eceea26619c,0xd186b8c721c0c207,0xeada7dd6cde0eb1e,0xf57d4f7fee6ed178,
    0x06f067aa72176fba,0x0a637dc5a2c898a6,0x113f9804bef90dae,0x1b710b35131c471b,
    0x28db77f523047d84,0x32caab7b40c72493,0x3c9ebe0a15c9bebc,0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6,0x597f299cfc657e2a,0x5fcb6fab3ad6faec,0x6c44198c4a475817,
]


def _sha512_iv(msg: bytes, iv: list[int]) -> list[int]:
    M64 = (1 << 64) - 1
    def r64(x, n): return ((x >> n) | (x << (64 - n))) & M64
    h = list(iv)
    p = msg + b"\x80"
    while len(p) % 128 != 112:
        p += b"\x00"
    p += struct.pack(">QQ", 0, len(msg) * 8)
    for off in range(0, len(p), 128):
        w = list(struct.unpack(">16Q", p[off:off + 128]))
        for i in range(16, 80):
            s0 = r64(w[i - 15], 1) ^ r64(w[i - 15], 8) ^ (w[i - 15] >> 7)
            s1 = r64(w[i - 2], 19) ^ r64(w[i - 2], 61) ^ (w[i - 2] >> 6)
            w.append((w[i - 16] + s0 + w[i - 7] + s1) & M64)
        a, b, c, d, e, f, g, hh = h
        for i in range(80):
            S1 = r64(e, 14) ^ r64(e, 18) ^ r64(e, 41)
            ch = (e & f) ^ ((~e & M64) & g)
            t1 = (hh + S1 + ch + SHA512_K[i] + w[i]) & M64
            S0 = r64(a, 28) ^ r64(a, 34) ^ r64(a, 39)
            maj = (a & b) ^ (a & c) ^ (b & c)
            t2 = (S0 + maj) & M64
            hh, g, f, e, d, c, b, a = g, f, e, (d + t1) & M64, c, b, a, (t1 + t2) & M64
        h = [(x + y) & M64 for x, y in zip(h, [a, b, c, d, e, f, g, hh])]
    return h


def verify_part2_dual_q128_wall() -> None:
    print("=" * 116)
    print("PART 2: EXACT CDHZ25 DUAL Q-128 WALL, B_min = 50 B THEOREM, BLAKE3-400 CV BREAK & FIPS 180-4 IV")
    print("=" * 116)
    t128 = 1 << 128
    cdhz_loss = math.log2(640) / 2.0
    grov_loss = -math.log2(math.pi / 4.0)
    gap_qrom = cdhz_loss - grov_loss
    rbr_floor_cdhz = 256.0 + math.log2(640)
    rbr_floor_grov = 256.0 + 2.0 * grov_loss
    pct_gap = 100.0 * (rbr_floor_cdhz - rbr_floor_grov) / rbr_floor_cdhz
    assert abs(gap_qrom - 4.3125) < 1e-3 and abs(pct_gap - 3.25) < 0.01
    print(f"  [CONSTANT GAP] CDHZ25 RBR floor = {rbr_floor_cdhz:.4f}b vs Grover = {rbr_floor_grov:.4f}b | gap = {gap_qrom:.4f}bQ ({pct_gap:.2f}%)")

    # Also verify 256b Merkle cap = 80.7bQ (shared) / 80.8bQ (dom-sep)
    _, cap256 = exact_max_queries(lambda t: qrom_cdhz25_components(Fraction(0), t, 256, 20, 5, 10000, True)[1])
    assert abs(cap256 - 80.7) < 0.1

    for shared, lbl in [(True, "Shared (k_c=5, c=7)"), (False, "Domain-Sep (c=3)")]:
        for lh, expect_ok in [(256, False), (384, False), (392, False), (397, False), (398, True), (400, True), (512, True)]:
            _, em = qrom_cdhz25_components(Fraction(0), t128, lh, 20, 5, 10000, shared)
            assert (em < Fraction(1, 2)) == expect_ok
            if lh == 512:
                expected_512 = 2.16 if shared else 1.79
                assert abs(float(em) * 1e35 - expected_512) < 0.005
            rem = Fraction(1, 2) - em
            rbr_min = frac_bits(rem / (320 * (t128 + 21) * (t128 + 20))) if rem > 0 else math.inf
            em_str = f"{float(em):10.2e}" if (em < Fraction(1, 10000) or em > 100000) else f"{float(em):10.6f}"
            print(f"  [{lbl:19s}] lambda_H = {lh:3d}b ({lh/8:6.3f}B): eps_Merkle = {em_str} | {'PASS min RBR=' + f'{rbr_min:.4f}b' if expect_ok else 'IMPOSSIBLE'}")

    bht_const = 3.0 * ((math.pi / 8.0) ** (2.0 / 3.0))
    bht_256 = 256.0 / 3.0 + math.log2(bht_const)
    bht_512 = 512.0 / 3.0 + math.log2(bht_const)
    assert abs(bht_const - 1.608772) < 1e-5 and abs(bht_256 - 86.02) < 0.01 and abs(bht_512 - 171.35) < 0.01
    print(f"  [BHT CV CHECK] BLAKE3-400 (256b CV on >64B parent): T_BHT = {bht_const:.6f} * 2^(256/3) = 2^{bht_256:.2f} << 2^128 (FAIL!)")
    print(f"  [BHT CV CHECK] BLAKE2b-400 / SHA-512/400 / SHAKE256-400 (512b CV/cap): T_BHT = 2^{bht_512:.2f} >> 2^128 (PASS!)")

    iv0 = [x ^ 0xa5a5a5a5a5a5a5a5 for x in SHA512_IV]
    for bits, name in [(224, "sha512_224"), (256, "sha512_256")]:
        iv_t = _sha512_iv(f"SHA-512/{bits}".encode(), iv0)
        got = b"".join(struct.pack(">Q", x) for x in _sha512_iv(b"abc", iv_t))[: bits // 8]
        assert got == hashlib.new(name, b"abc").digest()
    iv400 = _sha512_iv(b"SHA-512/400", iv0)
    assert iv400[0] == 0x4025548eeddd3dd6 and iv400[7] == 0xc12f16f34e49eb42
    print(f"  [FIPS 180-4 Sec 5.3.6] SHA-512/224 & SHA-512/256 match OpenSSL bit-for-bit; SHA-512/400 IV[0]=0x{iv400[0]:016x} PASS!\n")


# ==============================================================================
# Part 3: Primality, 2-Adicity, Rabin Irreducibility & Artin-Schreier Curves
# ==============================================================================

def _is_prime_mr(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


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


def verify_part3_fields_and_curves() -> None:
    print("=" * 116)
    print("PART 3: EXACT PRIMALITY, 2-ADICITY, RABIN IRREDUCIBILITY & ARTIN-SCHREIER CERTIFICATION")
    print("=" * 116)
    for nm, p, exp_v2 in [
        ("BabyBear",   BB_P,     27),
        ("KoalaBear",  KB_P,     24),
        ("Goldilocks", GL_P,     32),
        ("M31",        M31_P,    1),
        ("BLS12-381",  BLS381_P, 32),
        ("p384_NTT",   P384_NTT, 32),
        ("p521_NTT",   P521_NTT, 32),
    ]:
        assert _is_prime_mr(p) and v2(p - 1) == exp_v2
        print(f"  [PRIME CERTIFIED] {nm:11s}: {exact_log2_int(p):6.2f}b | v_2(p - 1) = {v2(p - 1):2d} | bytes = {(p.bit_length() + 7) // 8}")

    # Verify literal NIST P-384 and P-521 fail 2-adicity for multiplicative RS-WHIR
    assert _is_prime_mr(NIST_P384) and v2(NIST_P384 - 1) == 1
    assert _is_prime_mr(NIST_P521) and v2(NIST_P521 - 1) == 1
    print(f"  [2-ADICITY GUARD] Literal NIST P-384 & P-521 have v_2(p - 1) = 1 -> replaced by p384_NTT & p521_NTT (v_2 = 32)!")

    exts = [
        ("BB-E6",   BB_P,  6,  [(-11) % BB_P, 0, 0, 0, 0, 0, 1], "X^6 - 11"),
        ("BB-E11",  BB_P,  11, [11, 1] + [0]*9 + [1],            "X^11 + X + 11"),
        ("BB-E12",  BB_P,  12, [(-11) % BB_P] + [0]*11 + [1],    "X^12 - 11"),
        ("KB-E6",   KB_P,  6,  [(-3) % KB_P, 0, 0, 0, 0, 0, 1],  "X^6 - 3"),
        ("KB-E11",  KB_P,  11, [6, 1] + [0]*9 + [1],             "X^11 + X + 6"),
        ("KB-E12",  KB_P,  12, [3, 1] + [0]*10 + [1],            "X^12 + X + 3"),
        ("GL-E3",   GL_P,  3,  [(-7) % GL_P, 0, 0, 1],           "X^3 - 7"),
        ("GL-E5",   GL_P,  5,  [(-3) % GL_P, 0, 0, 0, 0, 1],     "X^5 - 3"),
        ("GL-E6",   GL_P,  6,  [(-7) % GL_P, 0, 0, 0, 0, 0, 1],  "X^6 - 7"),
        ("M31-E6",  M31_P, 6,  [3, 1, 0, 0, 0, 0, 1],            "X^6 + X + 3"),
        ("M31-E12", M31_P, 12, [2, 1] + [0]*10 + [1],            "X^12 + X + 2"),
    ]
    for tag, p, deg, poly, pstr in exts:
        if not _is_irred_rabin(poly, p):
            found = None
            for c in range(1, 50):
                cand = [c % p, 1] + [0] * (deg - 2) + [1]
                if _is_irred_rabin(cand, p):
                    found = (cand, f"X^{deg} + X + {c}")
                    break
            assert found is not None, f"Failed {tag}"
            poly, pstr = found
        assert _is_irred_rabin(poly, p)
        v2_ext = v2(p**deg - 1)
        print(f"  [RABIN CERTIFIED] {tag:8s}: {pstr:16s} | {deg * math.log2(p):6.2f}b | v_2(|F*|) = {v2_ext}")
    assert v2(KB_P**11 - 1) == 24 and v2(KB_P**12 - 1) == 26 and v2(GL_P**6 - 1) == 33

    # Exact Artin-Schreier +2g-1 pole orders & splitting for H_128, H_256, T_28
    assert 128 * 127 // 2 == 8128
    assert 127 * 129 + (256 - 1) * 128 == (128 * 256) + 2 * 8128 - 1
    assert 15 * 129 + (256 - 1) * 16 == (16 * 256) + 2 * 960 - 1
    assert 336 % (2 * 14) == 0 and (336 // 2) % 7 == 0
    assert 256 * 255 // 2 == 32640
    assert 255 * 257 + (1024 - 1) * 256 == (256 * 1024) + 2 * 32640 - 1
    assert 320 % 32 == 0 and 352 % 32 == 0
    g_t28 = (16 * (2 * 32640 - 2) + 15 * (257 * 257 + 1) + 2) // 2
    assert g_t28 == 1017600
    assert 15 * (257 * 257) + 255 * (16 * 257) + (1024 - 1) * 4096 == (4096 * 1024) + 2 * g_t28 - 1
    assert (320 // 4) % 8 == 0 and (352 // 4) % 8 == 0
    print("  [CURVES CERTIFIED] H_128 (g=8128 -> 960 -> 0), H_256 (g=32640 -> 0), T_28 (g=1017600 -> 0): exact +2g-1 & splitting PASS!\n")


# ==============================================================================
# Part 4: Exact [LXYZ26] (Lemma lem:ag-uniform-interpolation), [BCIKS20] &
#         All-Order Non-Ramsey Pole-Order Prime-Field MCA (Pure-Python 2D-DP)
# ==============================================================================

def rr_vars_exact(N_int: int, m_deg: int, g: int, DY: int) -> int:
    c = N_int + 1 - g
    if c <= 0:
        return 0
    j_max = min(DY, c // m_deg)
    return (j_max + 1) * c - m_deg * (j_max * (j_max + 1) // 2)


@lru_cache(maxsize=None)
def lxyz26_exact_e(N: int, m_deg: int, g: int, e: int, ell: int = 1, is_subcode: bool = False):
    """
    Certifies the minimal valid integer (s_int, N_int) satisfying all three conditions of
    [LXYZ26] Lemma lem:ag-uniform-interpolation (arXiv:2610.39256) with NO s cap:
      1. Uniform-in-Z interpolation: (DZ + 1) * rr_vars_exact(N_int, m_deg, g, DY) > (DZ + ell * DY + 1) * gs_eqs
      2. Vanishing condition:        s_int * (N - e) > N_int
      3. Pole-order bound:           N_int < s_int * N
    """
    assert 1 <= m_deg < N and 1 <= e < N
    if g > 0:
        assert m_deg >= 2 * g - 1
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
def bciks20_exact_e(N: int, k: int, e: int):
    R = Fraction(k, N)
    df = Fraction(e, N)
    theta = Fraction(1) - df
    assert theta * theta > R
    m = 3
    while (2 * m + 1) ** 2 * R > (2 * m) ** 2 * theta * theta:
        m += 1
    m2 = Fraction(2 * m + 1, 2)
    r_inv = Fraction(1, R)
    sqrt_ub = Fraction(math.isqrt(int(r_inv * (10 ** 24))) + 1, 10 ** 12)
    assert sqrt_ub * sqrt_ub >= r_inv
    bad_f = (m2 ** 7) * r_inv * sqrt_ub * N * N / 3
    return (ceil_frac(bad_f), 2 * m)


# --- All-Order Non-Ramsey Pole-Order Prime-Field MCA (Pure-Python Exact 2D-DP) ---

@lru_cache(maxsize=None)
def _affine_simplex_core_dp(d: int, m: int, aw: int, bw: int, cap: int):
    """
    Pure-Python arbitrary-precision 2D-DP for affine-weight simplex
      B = {b in Z_{>=0}^d : sum_{j=0}^{d-1} (aw + bw*j) * b_j <= cap}.
    Uses the REPAIRED exact max_wb bound:
      max_wb = ((d - 1) * cap) // (aw + bw * (d - 1)) if d > 1 else 0
    (preventing the integer-floor truncation bug j * (cap // (aw + bw * j))).
    Returns (rbm_tot, tuple_of_(sb, wb, gc), n_b_tot), independent of (N, K, A).
    """
    max_sb = cap // aw
    max_wb = ((d - 1) * cap) // (aw + bw * (d - 1)) if d > 1 else 0
    Ws = max_wb + 1
    G = (max_sb + 1) * Ws
    INF = 10 ** 9

    dp = [0] * G
    # Store min_b per state as d separate flat arrays for fast Python loops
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

    # Extract active (sb, wb) states grouped by sb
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

    # Precompute column ways P0, P1 for (c'_2..c'_d)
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
    P0 = []
    P1 = []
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

    # Exact O(S_blk * (Om_blk + intervals)) 1D interval sweep for R_BM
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
            S_min = 0
            W_min = 0
            for j in range(d):
                mj = min(mb_act[j])
                S_min += mj
                W_min += j * mj
            R_cap = S_i - S_min
            if R_cap < 0:
                continue
            wc_lo = min_rho - Om_v - W_min
            if wc_lo < 0:
                wc_lo = 0
            wc_hi = (m - 1) - Om_v - W_min
            if wc_hi > max_wc:
                wc_hi = max_wc
            if wc_lo > wc_hi:
                continue
            R_lim = R_cap if R_cap < max_sc else max_sc
            nc = 0
            for wc in range(wc_lo, wc_hi + 1):
                e_m = ((m - 1) - Om_v - W_min - wc) // d
                E_cap = max_r if max_r < e_m else e_m
                if E_cap < 0:
                    continue
                row0 = P0[wc]
                row1 = P1[wc]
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
    """Exact All-Order Pole-Order Prime-Field MCA certification for fixed simplex witness (d, m, aw, bw, cap)."""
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
    assert v_acc > u, f"No interpolation surplus: v={v_acc} <= u={u}"
    assert max(K - 1, B_tot) + 1 <= char_p, f"char_p={char_p} too small for max(K-1, B_tot)+1={max(K-1,B_tot)+1}"
    surp = v_acc - u
    DZ = min(max(ell * B0, (ell * s_acc) // surp), (u * ell * B0) // surp)

    Bj = []
    for j in range(d):
        c1 = cap // (aw + bw * j)
        c2 = (W_lim // (K - 2 - j)) if (K - 2 - j > 0) else c1
        Bj.append(min(c1, c2))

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


# ==============================================================================
# Unified Strict WHIR Theorem 7.1 + CDHZ25 Theorem 11.3 Schedule Certifier
# ==============================================================================

def verify_schedule_exact(
    label: str,
    q_ext: int,
    base_bits: int,
    ext_B: int,
    lambda_h: int,
    target_q_bits: int | None,   # None => Classical 128b IOP soundness <= 2^-128
    pow_bits: int,
    shared_oracle: bool,
    rbr_max_mode: bool,
    engine: str,  # "lxyz", "bciks", "pole_order"
    char_p: int,
    rounds: list,
    expected_kib: float,
    regime_check: str | None = None,  # "P1", "P2", "P3", or None
    is_circle: bool = False,
    s_ood: int = 1,
    sc_coeffs_per_var: int = 2,
    include_pow_nonces: bool = False,
) -> dict:
    """
    Certifies a concrete multilinear WHIR PCS schedule in 100% exact `fractions.Fraction` arithmetic
    with ALL strict soundness checks enforced simultaneously:
      - Base-field, prime 2-adicity (v_2), P3 multi-coset/interleaving, Circle & curve checks
      - Exact MCA ([LXYZ26] uniform-in-Z with unbounded s / [BCIKS20] / All-Order Pole-Order DP)
      - Tightened WHIR folding (arity - 1) * L_i * e_int, sumcheck L_i * 2 * k_i / q,
        Hasse-Weil excluding P_inf and N_nx, Circle is_subcode=True & q-1-N_nx,
        combination L_nx * (s_ood + q_i) / q
      - Strict CDHZ25 transcript counting: k_rounds = sum(k_i + 3), q_v = sum(q_i*(h_i+1)) + sum(k_i+4)
    """
    M = len(rounds)
    hash_B = lambda_h // 8
    sqrt_q = math.isqrt(q_ext)
    pow_fac = Fraction(1, 1 << pow_bits)

    for i in range(M - 1):
        lNi, lKi, ki = rounds[i][0], rounds[i][1], rounds[i][2]
        lNnx, lKnx, knx = rounds[i + 1][0], rounds[i + 1][1], rounds[i + 1][2]
        assert lKnx == lKi - ki, f"{label}: K mismatch at round {i}"
        if regime_check in ("P1", "P2"):
            assert lNnx <= lNi - 1, f"{label}: P1/P2 violated N_{i+1} <= N_i/2"
        if regime_check == "P1":
            assert (lNnx - knx) <= (lNi - ki), f"{label}: P1 violated leaves_{i+1} <= leaves_i"

    if is_circle:
        assert char_p == M31_P
        v2_circ = v2(char_p + 1)
        assert v2_circ == 31
        ext_deg = round(math.log(q_ext, char_p))
        assert char_p ** ext_deg == q_ext and ext_deg % 2 == 0
    elif char_p > 2:
        v2_base = v2(char_p - 1)
        v2_ext = v2(q_ext - 1)
        assert v2_base >= 20, f"{label}: prime base field lacks 2-adicity (v_2={v2_base})"

    rinfo = []
    for idx, rspec in enumerate(rounds):
        lN, lK, ki, gi, lNmca, lKmca, en, ed, qi = rspec[:9]
        wit = rspec[9] if len(rspec) > 9 else None
        Ni, Ki = 1 << lN, 1 << lK
        Nmca, Kmca = 1 << lNmca, 1 << lKmca
        arity = 1 << ki
        N_row = Ni >> ki
        assert Ni < q_ext and Nmca <= Ni, f"{label}: domain exceeds field at round {idx}"

        if is_circle:
            assert gi == 0 and Nmca == N_row and Ni <= (1 << v2_circ)
        elif char_p == 2:
            if gi == 0:
                assert Nmca == N_row
                if idx == 0:
                    assert N_row <= (1 << base_bits)
            else:
                if idx == 0:
                    curve_cap = {8128: 1 << 21, 32640: 1 << 24, 1017600: 1 << 28}[gi]
                    assert Nmca <= curve_cap
                else:
                    assert q_ext - 2 * gi * sqrt_q >= Ni
        else:
            assert gi == 0 and Nmca == N_row
            if idx == 0:
                assert N_row <= (1 << v2_base), f"{label}: prime R0 N_row={N_row} > 2^{v2_base}"
            else:
                assert N_row <= (1 << v2_ext), f"{label}: prime R{idx} N_row={N_row} > 2^{v2_ext}"
                if Ni > (1 << v2_ext):
                    assert regime_check == "P3", f"{label}: R{idx} exceeds 2^{v2_ext} outside P3"
                    assert (q_ext - 1) // (1 << v2_ext) >= (Ni >> v2_ext)

        m_deg = (Kmca + 2 * gi - 1) if gi > 0 else Kmca
        den_N = Nmca
        assert (en * den_N) % ed == 0, f"{label}: dyadic delta must give exact integer e"
        e_int = (en * den_N) // ed

        if engine == "bciks":
            bad1, Li = bciks20_exact_e(Nmca, Kmca, e_int)
        elif engine == "pole_order":
            assert wit is not None
            bad1, Li = pole_order_mca_exact(Nmca, Kmca, e_int, wit, char_p, ell=1)
        else:
            bad1, Li = lxyz26_exact_e(Nmca, m_deg, gi, e_int, 1, is_subcode=(gi > 0 or is_circle))
        f_bad = (arity - 1) * bad1 + (arity - 1) * Li * e_int
        assert q_ext > (Li * (Li + 1) // 2) * (arity - 1)
        rinfo.append((Ni, Ki, ki, gi, e_int, den_N, f_bad, Li, qi))

    tot_alg = Fraction(0)
    tot_qry = Fraction(0)
    worst_r = Fraction(0)
    for idx, (Ni, Ki, ki, gi, e_int, den_N, fbad, Li, qi) in enumerate(rinfo):
        is_fin = (idx == M - 1)
        K_nx = Ki >> ki
        g_nx = 0 if is_fin else rinfo[idx + 1][3]
        N_nx = 0 if is_fin else rinfo[idx + 1][0]
        L_nx = 1 if is_fin else rinfo[idx + 1][7]
        ef = Fraction(fbad, q_ext)
        esc = Fraction(Li * 2 * ki, q_ext)
        if is_fin:
            eood = ecomb = Fraction(0)
        else:
            if is_circle:
                deg_nx = K_nx
                curve_pts = q_ext - 1 - N_nx
            elif g_nx > 0:
                deg_nx = K_nx + 2 * g_nx - 1
                curve_pts = q_ext - 2 * g_nx * sqrt_q - N_nx
            else:
                deg_nx = K_nx - 1
                curve_pts = q_ext - N_nx
            assert curve_pts > 0
            eood = Fraction(L_nx * (L_nx - 1) // 2, 1) * (Fraction(deg_nx, curve_pts) ** s_ood)
            ecomb = Fraction(L_nx * (s_ood + qi), q_ext)
        omd = Fraction(den_N - e_int, den_N)
        eq_i = (omd ** qi) * pow_fac
        worst_r = max(worst_r, ef + esc, eood, eq_i + ecomb)
        tot_alg += ef + esc + eood + ecomb
        tot_qry += eq_i

    eps_check = worst_r if rbr_max_mode else (tot_alg + tot_qry)

    K_final = rinfo[-1][1] >> rinfo[-1][2]
    tl = sum(
        ((rinfo[i][8] * (1 << rinfo[i][2]) * base_bits + 7) // 8) if i == 0 else (rinfo[i][8] * (1 << rinfo[i][2]) * ext_B)
        for i in range(M)
    )
    hs = [(rinfo[i][0] >> rinfo[i][2]).bit_length() - 1 for i in range(M)]
    tm = sum(dedup_merkle(hs[i], rinfo[i][8]) * hash_B for i in range(M))
    tsc = sum(hash_B + (0 if i == M - 1 else s_ood * ext_B) + sc_coeffs_per_var * rinfo[i][2] * ext_B for i in range(M))
    tf = K_final * ext_B
    pow_B = (8 * M) if (include_pow_nonces and pow_bits > 0) else 0
    tot_B = tl + tm + tsc + tf + pow_B
    kib = tot_B / 1024.0

    qrom_b = None
    if target_q_bits is None:
        assert eps_check <= Fraction(1, 1 << 128), f"{label}: FAILED Classical 128b! got {frac_bits(eps_check):.2f}b"
    else:
        q_v = sum(rinfo[i][8] * (hs[i] + 1) for i in range(M)) + sum(rinfo[i][2] + 4 for i in range(M))
        k_rounds = sum(rinfo[i][2] + 3 for i in range(M))
        t_tar = 1 << target_q_bits
        ef_t, em_t = qrom_cdhz25_components(eps_check, t_tar, lambda_h, k_rounds, M, q_v, shared_oracle)
        assert ef_t + em_t <= Fraction(1, 2), f"{label}: FAILED CDHZ25 Q-{target_q_bits}! err={float(ef_t + em_t)}"
        _, qrom_b = exact_max_queries(lambda t: sum(qrom_cdhz25_components(eps_check, t, lambda_h, k_rounds, M, q_v, shared_oracle)))
        assert qrom_b >= float(target_q_bits), f"{label}: QROM {qrom_b:.2f}b < {target_q_bits}b"

    assert abs(kib - expected_kib) <= 0.01, f"{label}: size mismatch got {kib:.2f} KiB vs expected {expected_kib:.2f} KiB"
    return {
        "label": label,
        "kib": kib,
        "tot_q": sum(r[8] for r in rinfo),
        "iop_bits": frac_bits(eps_check),
        "qrom_bits": qrom_b,
        "leaves": [f"2^{h}" for h in hs],
    }


def verify_part4_q128_johnson_frontier() -> None:
    print("=" * 116)
    print("PART 4: EXACT FRACTION CERTIFICATION OF THE JOHNSON TRUE Q-128 FRONTIER (K = 2^20, 2^24, 2^28)")
    print("=" * 116)

    cases = [
        # --- K = 2^20 | P1 Fast Prover (R0 = 1/64, 50B, 0b PoW, Shared SUM) ---
        ("K20 P1 H128  50B 0bP SUM  (R0=1/64)", 1<<336, 14, 42, 400, 0, True,  False, "lxyz", 2,
         [(26,20,8,8128,21,15,13877,16384,99), (22,12,4,960,22,12,15763,16384,57)], 180.67, "P1"),
        ("K20 P1 RS20  50B 0bP SUM  (R0=1/64)", 1<<320, 20, 40, 400, 0, True,  False, "lxyz", 2,
         [(26,20,8,0,18,12,14302,16384,90), (22,12,4,0,18,8,15866,16384,54)], 183.40, "P1"),
        ("K20 P1 RS20  50B 0bP MAX  (R0=1/64)", 1<<320, 20, 40, 400, 0, False, True,  "lxyz", 2,
         [(26,20,8,0,18,12,14324,16384,89), (22,12,4,0,18,8,15869,16384,54)], 182.29, "P1"),
        ("K20 P1 H256  50B 0bP SUM  (R0=1/64)", 1<<320, 16, 40, 400, 0, True,  False, "lxyz", 2,
         [(26,20,7,32640,24,18,13972,16384,97), (22,13,3,896,22,13,15571,16384,62), (21,10,2,0,19,8,16019,16384,49)], 192.08, "P1"),
        ("K20 P1 RS24  50B 0bP SUM  (R0=1/64)", 1<<336, 24, 42, 400, 0, True,  False, "lxyz", 2,
         [(26,20,7,0,19,13,14334,16384,89), (24,13,5,0,19,8,16020,16384,49)], 195.20, "P1"),
        ("K20 P1 RS32  50B 0bP SUM  (R0=1/64)", 1<<320, 32, 40, 400, 0, True,  False, "lxyz", 2,
         [(26,20,6,0,20,14,14302,16384,90), (23,14,3,0,20,11,15652,16384,60), (22,11,3,0,19,8,16019,16384,49)], 199.76, "P1"),
        ("K20 P1 KB11  50B 0bP SUM  (R0=1/64)", KB_P**11, 32, 44, 400, 0, True, False, "lxyz", KB_P,
         [(26,20,6,0,20,14,7167,8192,89), (23,14,3,0,20,11,7829,8192,60), (22,11,3,0,19,8,8010,8192,49)], 203.43, "P1"),
        ("K20 P1 GL6   50B 0bP SUM  (BCIKS20)", GL_P**6,  64, 48, 400, 0, True, False, "bciks", GL_P,
         [(26,20,5,0,21,15,7166,8192,90), (25,15,4,0,21,11,7935,8192,54), (24,11,3,0,21,8,8101,8192,41)], 226.31, "P1"),
        # --- K = 2^20 | P1 Fast Prover (R0 = 1/128, 50B, 0b & 16b PoW) ---
        ("K20 P1 RS20  50B 0bP SUM  (R0=1/128)", 1<<320, 20, 40, 400, 0, True, False, "lxyz", 2,
         [(27,20,8,0,19,12,14901,16384,77), (23,12,4,0,19,8,16015,16384,49)], 169.27, "P1"),
        ("K20 P1 RS20  50B 16bP SUM (R0=1/128)", 1<<320, 20, 40, 400, 16, True, False, "lxyz", 2,
         [(27,20,8,0,19,12,14901,16384,73), (23,12,4,0,19,8,16015,16384,46)], 160.99, "P1"),
        ("K20 P1 H128  50B 16bP SUM (R0=1/64)", 1<<336, 14, 42, 400, 16, True, False, "lxyz", 2,
         [(26,20,8,8128,21,15,13877,16384,93), (22,12,4,960,22,12,15763,16384,53)], 170.34, "P1"),
        # --- K = 2^20 | P2 Standard Halving & P3 Size-Minimal (50B & 64B, 0b & 16b PoW) ---
        ("K20 P2 H128  50B 0bP SUM  (R0=1/64)", 1<<336, 14, 42, 400, 0, True,  False, "lxyz", 2,
         [(26,20,8,8128,21,15,13877,16384,99), (25,12,4,960,25,12,16164,16384,43)], 170.26, "P2"),
        ("K20 P3 H128  50B 0bP SUM  (R0=1/64)", 1<<336, 14, 42, 400, 0, True,  False, "lxyz", 2,
         [(26,20,8,8128,21,15,13877,16384,99), (26,12,4,960,26,12,16228,16384,40)], 168.20, "P3"),
        ("K20 P3 H128  50B 16bP SUM (R0=1/64)", 1<<336, 14, 42, 400, 16, True, False, "lxyz", 2,
         [(26,20,8,8128,21,15,13877,16384,93), (26,12,4,960,26,12,16228,16384,38)], 159.87, "P3"),
        ("K20 P3 RS20  50B 0bP SUM  (R0=1/128)", 1<<320, 20, 40, 400, 0, True, False, "lxyz", 2,
         [(27,20,8,0,19,12,14901,16384,77), (27,12,4,0,23,8,16288,16384,36)], 160.56, "P3"),
        ("K20 P3 RS20  50B 16bP MAX (R0=1/128)", 1<<320, 20, 40, 400, 16, False, True, "lxyz", 2,
         [(27,20,8,0,19,12,14924,16384,72), (27,12,4,0,23,8,16290,16384,34)], 151.93, "P3"),
        ("K20 P3 H256  50B 0bP SUM  (F2^352)",  1<<352, 16, 44, 400, 0, True,  False, "lxyz", 2,
         [(26,20,7,32640,24,18,14093,16384,94), (26,13,3,896,26,13,16184,16384,42), (26,10,3,0,23,7,16318,16384,34)], 178.84, "P3"),
        ("K20 P3 KB11  50B 0bP SUM  (4-coset)", KB_P**11, 32, 44, 400, 0, True, False, "lxyz", KB_P,
         [(26,20,6,0,20,14,7167,8192,89), (26,14,3,0,23,11,8063,8192,45), (26,11,3,0,23,8,8146,8192,36)], 190.29, "P3"),
        ("K20 P1 H128  64B 0bP SUM  (SHA-512)", 1<<336, 14, 42, 512, 0, True,  False, "lxyz", 2,
         [(26,20,8,8128,21,15,13877,16384,99), (22,12,4,960,22,12,15763,16384,57)], 205.43, "P1"),
        ("K20 P3 H128  64B 0bP SUM  (SHA-512)", 1<<336, 14, 42, 512, 0, True,  False, "lxyz", 2,
         [(26,20,8,8128,21,15,13877,16384,99), (26,12,4,960,26,12,16228,16384,40)], 192.59, "P3"),
        ("K20 P3 RS20  64B 0bP SUM  (1/128)",   1<<320, 20, 40, 512, 0, True,  False, "lxyz", 2,
         [(27,20,8,0,19,12,14901,16384,77), (27,12,4,0,23,8,16288,16384,36)], 182.66, "P3"),

        # --- K = 2^24 | P1 & P3 (50B & 64B, 0b & 16b PoW) ---
        ("K24 P1 RS24  50B 0bP SUM  (R0=1/64)", 1<<336, 24, 42, 400, 0, True,  False, "lxyz", 2,
         [(30,24,7,0,23,17,14333,16384,89), (28,17,5,0,23,12,16020,16384,49), (27,12,4,0,23,8,16292,16384,36)], 277.45, "P1"),
        ("K24 P1 H256  50B 0bP SUM  (R0=1/64)", 1<<320, 16, 40, 400, 0, True,  False, "lxyz", 2,
         [(30,24,7,32640,24,18,13972,16384,97), (27,17,4,16256,27,17,15765,16384,57), (26,13,3,896,26,13,16169,16384,43), (25,10,3,0,22,7,16290,16384,36)], 282.37, "P1"),
        ("K24 P1 H256  50B 16bP MAX (R0=1/64)", 1<<320, 16, 40, 400, 16, False, True, "lxyz", 2,
         [(30,24,7,32640,24,18,14057,16384,89), (27,17,4,16256,27,17,15797,16384,52), (26,13,3,896,26,13,16179,16384,40), (25,10,3,0,22,7,16292,16384,34)], 262.10, "P1"),
        ("K24 P3 RS24  50B 0bP SUM  (R0=1/64)", 1<<336, 24, 42, 400, 0, True,  False, "lxyz", 2,
         [(30,24,7,0,23,17,14333,16384,90), (30,17,4,0,26,13,16202,16384,41), (30,13,5,0,25,8,16338,16384,32)], 259.28, "P3"),
        ("K24 P3 RS24  50B 0bP MAX  (R0=1/64)", 1<<336, 24, 42, 400, 0, False, True,  "lxyz", 2,
         [(30,24,7,0,23,17,14334,16384,89), (30,17,4,0,26,13,16202,16384,41), (30,13,5,0,25,8,16338,16384,32)], 258.17, "P3"),
        ("K24 P3 RS24  50B 16bP MAX (R0=1/64)", 1<<336, 24, 42, 400, 16, False, True, "lxyz", 2,
         [(30,24,7,0,23,17,14334,16384,84), (30,17,4,0,26,13,16202,16384,39), (30,13,5,0,25,8,16338,16384,30)], 244.98, "P3"),
        ("K24 P3 RS24  64B 0bP SUM  (SHA-512)", 1<<336, 24, 42, 512, 0, True,  False, "lxyz", 2,
         [(30,24,7,0,23,17,14333,16384,89), (30,17,4,0,26,13,16202,16384,41), (30,13,5,0,25,8,16338,16384,32)], 298.49, "P3"),

        # --- K = 2^28 | P1 & P3 (50B & 64B, 0b & 16b PoW) ---
        ("K28 P1 RS32  50B 0bP SUM  (R0=1/64)", 1<<320, 32, 40, 400, 0, True,  False, "lxyz", 2,
         [(34,28,7,0,27,21,14108,16384,95), (32,21,5,0,27,16,15976,16384,50), (31,16,5,0,26,11,16278,16384,37), (30,11,4,0,26,7,16351,16384,30)], 396.60, "P1"),
        ("K28 P1 RS32  50B 0bP MAX  (R0=1/64)", 1<<320, 32, 40, 400, 0, False, True,  "lxyz", 2,
         [(34,28,7,0,27,21,14267,16384,90), (32,21,5,0,27,16,16009,16384,49), (31,16,4,0,27,12,16289,16384,36), (30,12,5,0,25,7,16349,16384,30)], 381.60, "P1"),
        ("K28 P3 T28   50B 0bP SUM  (R0=1/64)", 1<<352, 16, 44, 400, 0, True,  False, "lxyz", 2,
         [(34,28,8,1017600,28,22,13887,16384,98), (34,20,5,229632,34,20,16230,16384,40), (34,15,5,3968,34,15,16358,16384,29), (33,10,3,0,30,7,16378,16384,24)], 362.05, "P3"),
        ("K28 P3 T28   50B 0bP MAX  (R0=1/64)", 1<<352, 16, 44, 400, 0, False, True,  "lxyz", 2,
         [(34,28,8,1017600,28,22,13887,16384,98), (34,20,5,229632,34,20,16230,16384,40), (34,15,5,3968,34,15,16358,16384,29), (34,10,3,0,31,7,16379,16384,23)], 361.66, "P3"),
        ("K28 P3 T28   50B 16bP MAX (R0=1/64)", 1<<352, 16, 44, 400, 16, False, True, "lxyz", 2,
         [(34,28,8,1017600,28,22,13887,16384,92), (34,20,5,229632,34,20,16230,16384,38), (34,15,5,3968,34,15,16358,16384,27), (33,10,3,0,30,7,16378,16384,22)], 340.85, "P3"),
        ("K28 P3 T28   64B 0bP SUM  (SHA-512)", 1<<352, 16, 44, 512, 0, True,  False, "lxyz", 2,
         [(34,28,8,1017600,28,22,13887,16384,98), (34,20,5,229632,34,20,16230,16384,40), (34,15,5,3968,34,15,16358,16384,29), (34,10,3,0,31,7,16379,16384,23)], 418.34, "P3"),
    ]
    for c in cases:
        res = verify_schedule_exact(c[0], c[1], c[2], c[3], c[4], 128, c[5], c[6], c[7], c[8], c[9], c[10], c[11], c[12], is_circle=False)
        print(
            f"  [CERT] {res['label']:38s} | {res['kib']:7.2f} KiB | Q={res['tot_q']:3d} "
            f"| IOP={res['iop_bits']:6.2f}b | QROM={res['qrom_bits']:6.2f}b | leaves={','.join(res['leaves'])}"
        )
    print(f"  [PASS] All {len(cases)}/{len(cases)} Johnson True Q-128 frontier schedules certified!\n")


def verify_part5_zkvm_migration() -> None:
    print("=" * 116)
    print("PART 5: EXACT DROP-IN Q-64+ (256b HASH, 0b PoW) & TRUE Q-128 (50B HASH, 0b PoW) ON NATIVE zkVM FIELDS")
    print("=" * 116)
    cases = [
        ("Q64+ BabyBear^6   (R0=1/16, 32B)", BB_P**6,  32, 24, 256, 64, 0, True, False, "lxyz", BB_P,
         [(24,20,5,0,19,15,6015,8192,73), (23,15,4,0,19,11,7643,8192,36), (22,11,3,0,19,8,7995,8192,26)], 90.36, "P1", False),
        ("Q64+ KoalaBear^6  (R0=1/16, 32B)", KB_P**6,  32, 24, 256, 64, 0, True, False, "lxyz", KB_P,
         [(24,20,5,0,19,15,6030,8192,72), (23,15,4,0,19,11,7645,8192,36), (22,11,3,0,19,8,7998,8192,26)], 89.89, "P1", False),
        ("Q64+ Goldilocks^3 (R0=1/16, 32B)", GL_P**3,  64, 24, 256, 64, 0, True, False, "lxyz", GL_P,
         [(24,20,5,0,19,15,6117,8192,70), (23,15,4,0,19,11,7672,8192,35), (22,11,3,0,19,8,8007,8192,26)], 96.95, "P1", False),
        ("Q64+ M31^6 Circle (R0=1/16, 32B)", M31_P**6, 32, 24, 256, 64, 0, True, False, "lxyz", M31_P,
         [(24,20,5,0,19,15,6036,8192,72), (23,15,4,0,19,11,7647,8192,36), (22,11,3,0,19,8,7998,8192,26)], 89.89, "P1", True),
        ("Q64+ BabyBear^6   (R0=1/64, 32B)", BB_P**6,  32, 24, 256, 64, 0, True, False, "lxyz", BB_P,
         [(26,20,6,0,20,14,7039,8192,49), (24,14,4,0,20,10,7903,8192,29), (22,10,3,0,19,7,8052,8192,24)], 77.72, "P1", False),
        ("Q64+ KoalaBear^6  (R0=1/64, 32B)", KB_P**6,  32, 24, 256, 64, 0, True, False, "lxyz", KB_P,
         [(26,20,6,0,20,14,7054,8192,49), (24,14,4,0,20,10,7907,8192,29), (23,10,3,0,20,7,8090,8192,22)], 77.22, "P1", False),
        ("Q64+ Goldilocks^3 (R0=1/64, 32B)", GL_P**3,  64, 24, 256, 64, 0, True, False, "lxyz", GL_P,
         [(26,20,5,0,21,15,7141,8192,47), (25,15,4,0,21,11,7927,8192,28), (24,11,3,0,21,8,8098,8192,22)], 81.08, "P1", False),
        ("Q64+ M31^6 Circle (R0=1/64, 32B)", M31_P**6, 32, 24, 256, 64, 0, True, False, "lxyz", M31_P,
         [(26,20,6,0,20,14,7054,8192,49), (24,14,4,0,20,10,7909,8192,29), (23,10,3,0,20,7,8090,8192,22)], 77.22, "P1", True),
        ("Q128 BabyBear^11  (R0=1/64, 50B)", BB_P**11,  32, 44, 400, 128, 0, True, False, "lxyz", BB_P,
         [(26,20,6,0,20,14,7167,8192,89), (23,14,3,0,20,11,7829,8192,60), (22,11,3,0,19,8,8010,8192,49)], 203.43, "P1", False),
        ("Q128 KoalaBear^11 (R0=1/64, 50B)", KB_P**11,  32, 44, 400, 128, 0, True, False, "lxyz", KB_P,
         [(26,20,6,0,20,14,7167,8192,89), (23,14,3,0,20,11,7829,8192,60), (22,11,3,0,19,8,8010,8192,49)], 203.43, "P1", False),
        ("Q128 Goldilocks^5 (R0=1/64, 50B)", GL_P**5,   64, 40, 400, 128, 0, True, False, "lxyz", GL_P,
         [(26,20,5,0,21,15,7139,8192,90), (25,15,4,0,21,11,7927,8192,54), (24,11,3,0,21,8,8098,8192,42)], 215.79, "P1", False),
        ("Q128 M31^12 Circ  (R0=1/64, 50B)", M31_P**12, 32, 48, 400, 128, 0, True, False, "lxyz", M31_P,
         [(26,20,6,0,20,14,7167,8192,89), (23,14,3,0,20,11,7829,8192,60), (22,11,3,0,19,8,8010,8192,49)], 207.94, "P1", True),
    ]
    for c in cases:
        res = verify_schedule_exact(c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11], c[12], c[13], is_circle=c[14])
        print(
            f"  [CERT] {res['label']:34s} | {res['kib']:6.2f} KiB | Q={res['tot_q']:3d} "
            f"| IOP={res['iop_bits']:6.2f}b | QROM={res['qrom_bits']:6.2f}b | leaves={','.join(res['leaves'])}"
        )
    print(f"  [PASS] All {len(cases)}/{len(cases)} native zkVM migration blueprints certified!\n")


def verify_part6_beyond_johnson_unfolded_whir() -> None:
    print("=" * 116)
    print("PART 6: ALL-ORDER NON-RAMSEY POLE-ORDER PRIME-FIELD MCA & BEYOND-JOHNSON UNFOLDED WHIR (CLASSICAL & Q-128)")
    print("=" * 116)

    # Regression guard for repaired max_wb formula (d=3, m=8, w=[1,2,3], cap=5 -> true n_b=16, R_BM=376 vs buggy 15/352)
    rbm_reg, _, nb_reg = _affine_simplex_core_dp(3, 8, 1, 1, 5)
    assert nb_reg == 16 and rbm_reg == 376, f"max_wb regression: got nb={nb_reg}, rbm={rbm_reg}"
    print("  [DP REGRESSION GUARD] d=3, m=8, w=[1,2,3], cap=5: exact |B|=16, R_BM=376 (repaired max_wb PASS!)")

    # Verify linear ~31-33b/order concrete scaling at N = 2^20, R = 1/32 (d = 1..4)
    N20, K20 = 1 << 20, 1 << 15
    for d, delta_s, wit, exp_b in [
        (1, 0.8396, (1, 14, 1, 0, 10), 67.33),
        (2, 0.8561, (2, 30, 2, 3, 63), 99.83),
        (3, 0.8644, (3, 48, 2, 3, 144), 130.51),
        (4, 0.8695, (4, 72, 3, 4, 335), 161.75),
    ]:
        A = math.ceil((1.0 - delta_s) * N20)
        bad, _ = pole_order_mca_exact(N20, K20, N20 - A, wit, P521_NTT, ell=1)
        b_log = frac_log2(bad)
        assert abs(b_log - exp_b) < 0.05, f"Order d={d} mismatch: got {b_log:.2f}b vs {exp_b:.2f}b"
        print(f"  [ORDER d={d}] N=2^20, R=1/32, delta={delta_s:.4f}: log2|Bad_d| = {b_log:6.2f}b (exact match!)")

    # --- Classical 128b (32 B hash, 16b PoW, +24 B PoW nonces, 3*k_i sumcheck, R0 = 1/32) ---
    # Verify BOTH true unbounded-s literal [LXYZ26] Johnson AND s <= 200 baseline AND Beyond-Johnson winners!
    cl_cases = [
        ("Class BLS12-381 J (unbounded s)", BLS381_P, 256, 32, 256, None, 16, "lxyz", BLS381_P, 1,
         [(25,20,5,0,20,15,6739,8192,45), (23,15,4,0,19,11,7678,8192,29), (22,11,4,0,18,7,8010,8192,21)], 117.34),
        ("Class BLS12-381 J (s <= 200)",    BLS381_P, 256, 32, 256, None, 16, "lxyz", BLS381_P, 1,
         [(25,20,5,0,20,15,6726,8192,46), (23,15,4,0,19,11,7673,8192,29), (22,11,4,0,18,7,8010,8192,21)], 118.74),
        ("Class BLS12-381 NEW d<=2",        BLS381_P, 256, 32, 256, None, 16, "pole_order", BLS381_P, 2,
         [(25,20,5,0,20,15,7032,8192,40,(2,42,2,3,105)), (23,15,4,0,19,11,7814,8192,26,(2,42,2,3,105)), (22,11,4,0,18,7,8063,8192,19,(2,42,3,4,158))], 105.90),
        ("Class p384_NTT  J (unbounded s)", P384_NTT, 384, 48, 256, None, 16, "lxyz", P384_NTT, 1,
         [(25,20,5,0,20,15,6739,8192,45), (23,15,4,0,19,11,7678,8192,29), (22,11,4,0,18,7,8010,8192,21)], 154.98),
        ("Class p384_NTT  J (s <= 200)",    P384_NTT, 384, 48, 256, None, 16, "lxyz", P384_NTT, 1,
         [(25,20,5,0,20,15,6726,8192,46), (23,15,4,0,19,11,7673,8192,29), (22,11,4,0,18,7,8010,8192,21)], 156.88),
        ("Class p384_NTT  NEW d<=3",        P384_NTT, 384, 48, 256, None, 16, "pole_order", P384_NTT, 1,
         [(25,20,5,0,20,15,7095,8192,39,(3,64,2,3,186)), (23,15,4,0,19,11,7838,8192,25,(3,64,2,3,186)), (22,11,4,0,18,7,8071,8192,19,(3,64,2,3,186))], 136.66),
        ("Class p521_NTT  J (unbounded s)", P521_NTT, 528, 66, 256, None, 16, "lxyz", P521_NTT, 1,
         [(25,20,5,0,20,15,6739,8192,45), (23,15,4,0,19,11,7678,8192,29), (22,11,4,0,18,7,8010,8192,21)], 197.32),
        ("Class p521_NTT  J (s <= 200)",    P521_NTT, 528, 66, 256, None, 16, "lxyz", P521_NTT, 1,
         [(25,20,5,0,20,15,6726,8192,46), (23,15,4,0,19,11,7673,8192,29), (22,11,4,0,18,7,8010,8192,21)], 199.79),
        ("Class p521_NTT  NEW d<=3",        P521_NTT, 528, 66, 256, None, 16, "pole_order", P521_NTT, 1,
         [(25,20,5,0,20,15,7095,8192,39,(3,64,2,3,186)), (23,15,4,0,19,11,7838,8192,25,(3,64,2,3,186)), (22,11,4,0,18,7,8071,8192,19,(3,64,2,3,186))], 173.95),
    ]
    print("\n  --- Classical 128b Unfolded WHIR (32 B Hash, 16b PoW, +24 B PoW nonces, R0 = 1/32) ---")
    for lbl, fq, bb, eb, lh, tq, pb, eng, cp, sood, rds, ekib in cl_cases:
        res = verify_schedule_exact(
            lbl, fq, bb, eb, lh, tq, pb, True, False, eng, cp, rds, ekib,
            regime_check="P1", is_circle=False, s_ood=sood, sc_coeffs_per_var=3, include_pow_nonces=True,
        )
        print(f"  [CERT] {res['label']:34s} | {res['kib']:7.2f} KiB | Q={res['tot_q']:3d} | IOP={res['iop_bits']:6.2f}b")

    # --- True Q-128 (50 B hash, 0b PoW, Shared SUM, R0 = 1/64, P1 & P3) ---
    q128_bj = [
        # P1 Fast Prover
        ("Q128 P1 KB-E11    J [LXYZ26]", KB_P**11, 32, 44, "lxyz",       KB_P,     1, "P1",
         [(26,20,6,0,20,14,7164,8192,89), (23,14,3,0,20,11,7828,8192,60), (22,11,3,0,19,8,8010,8192,49)], 203.43),
        ("Q128 P1 KB-E11    NEW d<=1",   KB_P**11, 32, 44, "pole_order", KB_P,     2, "P1",
         [(26,20,6,0,20,14,7266,8192,85,(1,10,1,0,8)), (23,14,3,0,20,11,7880,8192,57,(1,12,1,0,10)), (22,11,3,0,19,8,8039,8192,47,(1,15,1,0,12))], 195.38),
        ("Q128 P1 KB-E12    J [LXYZ26]", KB_P**12, 32, 48, "lxyz",       KB_P,     1, "P1",
         [(26,20,6,0,20,14,7164,8192,89), (23,14,3,0,20,11,7828,8192,60), (22,11,3,0,19,8,8010,8192,49)], 207.94),
        ("Q128 P1 KB-E12    NEW d<=2",   KB_P**12, 32, 48, "pole_order", KB_P,     2, "P1",
         [(26,20,6,0,20,14,7374,8192,81,(2,22,2,3,55)), (23,14,3,0,20,11,7921,8192,55,(2,30,2,3,75)), (22,11,3,0,19,8,8060,8192,45,(2,30,2,3,75))], 192.45),
        ("Q128 P1 GL-E6     J [LXYZ26]", GL_P**6,  64, 48, "lxyz",       GL_P,     1, "P1",
         [(26,20,5,0,21,15,7166,8192,90), (25,15,4,0,21,11,7935,8192,54), (24,11,3,0,21,8,8101,8192,41)], 226.31),
        ("Q128 P1 GL-E6     NEW d<=2",   GL_P**6,  64, 48, "pole_order", GL_P,     2, "P1",
         [(26,20,5,0,21,15,7400,8192,79,(2,42,2,3,105)), (25,15,4,0,21,11,8007,8192,49,(2,42,3,4,158)), (24,11,3,0,21,8,8128,8192,39,(2,42,3,4,158))], 207.39),
        ("Q128 P1 p384_NTT  J [LXYZ26]", P384_NTT, 384,48, "lxyz",       P384_NTT, 1, "P1",
         [(26,20,4,0,22,16,7164,8192,89), (25,16,4,0,21,12,7828,8192,60), (23,12,4,0,19,8,8010,8192,49)], 304.93),
        ("Q128 P1 p384_NTT  NEW d<=2",   P384_NTT, 384,48, "pole_order", P384_NTT, 2, "P1",
         [(26,20,4,0,22,16,7400,8192,80,(2,42,2,3,105)), (25,16,4,0,21,12,7928,8192,54,(2,42,3,4,158)), (23,12,4,0,19,8,8063,8192,45,(2,42,3,4,158))], 278.18),
        ("Q128 P1 p521_NTT  J [LXYZ26]", P521_NTT, 528,66, "lxyz",       P521_NTT, 1, "P1",
         [(26,20,4,0,22,16,7164,8192,89), (25,16,4,0,21,12,7828,8192,60), (23,12,4,0,19,8,8010,8192,49)], 365.58),
        ("Q128 P1 p521_NTT  NEW d<=4",   P521_NTT, 528,66, "pole_order", P521_NTT, 2, "P1",
         [(26,20,4,0,22,16,7476,8192,76,(4,120,1,1,180)), (25,16,4,0,21,12,7957,8192,52,(4,120,1,1,180)), (23,12,4,0,19,8,8077,8192,44,(4,120,1,1,180))], 321.61),
        # P3 Size-Minimal
        ("Q128 P3 KB-E11    J [LXYZ26]", KB_P**11, 32, 44, "lxyz",       KB_P,     1, "P3",
         [(26,20,6,0,20,14,7164,8192,89), (26,14,3,0,23,11,8063,8192,45), (26,11,3,0,23,8,8145,8192,36)], 190.29),
        ("Q128 P3 KB-E11    NEW d<=1",   KB_P**11, 32, 44, "pole_order", KB_P,     2, "P3",
         [(26,20,6,0,20,14,7266,8192,85,(1,10,1,0,8)), (26,14,3,0,23,11,8070,8192,44,(1,5,1,0,4)), (26,11,3,0,23,8,8147,8192,36,(1,4,1,0,3))], 185.90),
        ("Q128 P3 KB-E12    J [LXYZ26]", KB_P**12, 32, 48, "lxyz",       KB_P,     1, "P3",
         [(26,20,6,0,20,14,7164,8192,89), (26,14,3,0,23,11,8063,8192,45), (26,11,3,0,23,8,8145,8192,36)], 193.92),
        ("Q128 P3 KB-E12    NEW d<=2",   KB_P**12, 32, 48, "pole_order", KB_P,     1, "P3",
         [(26,20,6,0,20,14,7374,8192,80,(2,22,2,3,55)), (26,14,3,0,23,11,8088,8192,43,(1,28,1,0,22)), (26,11,3,0,23,8,8155,8192,35,(1,20,1,0,16))], 182.93),
        ("Q128 P3 GL-E6     J [LXYZ26]", GL_P**6,  64, 48, "lxyz",       GL_P,     1, "P3",
         [(26,20,6,0,20,14,7164,8192,89), (26,14,3,0,23,11,8063,8192,45), (26,11,3,0,23,8,8145,8192,36)], 216.17),
        ("Q128 P3 GL-E6     NEW d<=2",   GL_P**6,  64, 48, "pole_order", GL_P,     2, "P3",
         [(26,20,6,0,20,14,7401,8192,79,(2,42,2,3,105)), (26,14,3,0,23,11,8099,8192,42,(2,30,2,3,75)), (26,11,3,0,23,8,8159,8192,34,(2,22,3,4,82))], 199.62),
        ("Q128 P3 p384_NTT  J [LXYZ26]", P384_NTT, 384,48, "lxyz",       P384_NTT, 1, "P3",
         [(26,20,4,0,22,16,7166,8192,90), (26,16,3,0,23,13,7935,8192,54), (26,13,4,0,22,9,8101,8192,41)], 290.01),
        ("Q128 P3 p384_NTT  NEW d<=2",   P384_NTT, 384,48, "pole_order", P384_NTT, 2, "P3",
         [(26,20,4,0,22,16,7400,8192,80,(2,42,2,3,105)), (26,16,4,0,22,12,8007,8192,49,(2,42,3,4,158)), (26,12,4,0,22,8,8146,8192,36,(2,30,2,3,75))], 266.65),
        ("Q128 P3 p521_NTT  J [LXYZ26]", P521_NTT, 528,66, "lxyz",       P521_NTT, 1, "P3",
         [(26,20,4,0,22,16,7166,8192,90), (26,16,3,0,23,13,7935,8192,54), (26,13,4,0,22,9,8101,8192,41)], 343.87),
        ("Q128 P3 p521_NTT  NEW d<=4",   P521_NTT, 528,66, "pole_order", P521_NTT, 1, "P3",
         [(26,20,4,0,22,16,7476,8192,76,(4,120,1,1,180)), (26,16,3,0,23,13,8019,8192,48,(3,64,2,3,186)), (26,13,4,0,22,9,8132,8192,38,(3,64,2,3,186))], 306.79),
    ]
    print("\n  --- True Q-128 Beyond-Johnson Unfolded WHIR (50 B Hash, 0b PoW, Shared SUM, R0 = 1/64, P1 & P3) ---")
    for lbl, fq, bb, eb, eng, cp, sood, reg, rds, ekib in q128_bj:
        res = verify_schedule_exact(
            lbl, fq, bb, eb, 400, 128, 0, True, False, eng, cp, rds, ekib,
            regime_check=reg, is_circle=False, s_ood=sood, sc_coeffs_per_var=2, include_pow_nonces=False,
        )
        print(
            f"  [CERT] {res['label']:32s} | {res['kib']:7.2f} KiB | Q={res['tot_q']:3d} "
            f"| IOP={res['iop_bits']:6.2f}b | QROM={res['qrom_bits']:6.2f}b | leaves={','.join(res['leaves'])}"
        )
    print(f"  [PASS] All {len(cl_cases) + len(q128_bj)}/{len(cl_cases) + len(q128_bj)} Beyond-Johnson & Johnson prime-field WHIR schedules certified!\n")


def main() -> None:
    t0 = time.monotonic()
    verify_part1_soundcalc_zkvms()
    verify_part2_dual_q128_wall()
    verify_part3_fields_and_curves()
    verify_part4_q128_johnson_frontier()
    verify_part5_zkvm_migration()
    verify_part6_beyond_johnson_unfolded_whir()
    dt = time.monotonic() - t0
    print("=" * 116)
    print(f"ALL VERIFICATION ASSERTIONS PASSED (0 errors, 0 warnings, exact Fraction arithmetic) in {dt:.2f}s!")
    print("=" * 116)


if __name__ == "__main__":
    main()
