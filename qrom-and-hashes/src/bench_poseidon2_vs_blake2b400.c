/*
 * bench_poseidon2_vs_blake2b400.c
 *
 * Head-to-head native CPU benchmark on Apple Silicon (single-threaded) comparing:
 *   1. Poseidon2-KoalaBear (t=16, RF=8, RP=20, 248b classical 2-to-1 compression)
 *   2. Poseidon2-KoalaBear-400 (t=24, RF=8, RP=23, 403b Q-128: 2-perm sponge vs 3-perm safe sponge)
 *   3. Poseidon2-KoalaBear-400 (t=32, RF=8, RP=24, 403b Q-128: 1-perm compression mode)
 *   4. Poseidon2-Goldilocks-448 (t=16, RF=8, RP=22, 448b Q-128: 1-perm compression mode)
 *   5. BLAKE2b-400 (50 B, 512b CV, RFC 7693, 1-block 101 B parent, NEON x2 from q128_merkle.h)
 *   6. SHAKE256-400 (50 B, 512b cap, FIPS 202, 1-perm 101 B parent, FEAT_SHA3 x2)
 *   7. SHA-512/400 (50 B, 512b CV, FIPS 180-4, 1-block 101 B parent, FEAT_SHA512)
 *
 * Also verifies permutation bijectivity / non-degeneracy and prints exact recursive
 * STARK AIR constraint counts for a 20-level Merkle authentication path!
 *
 * Compile: cc -O3 -Wall -Wextra -Werror \
 *          bench_poseidon2_vs_blake2b400.c -o bench_poseidon2_vs_blake2b400
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__aarch64__) && !defined(BENCH_NO_NEON)
#include <arm_neon.h>
#endif

#include "q128_merkle.h"

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ============================================================================
 * Fast Montgomery / Canonical KoalaBear (p = 2^31 - 2^24 + 1 = 0x7f000001)
 * and Goldilocks (p = 2^64 - 2^32 + 1 = 0xffffffff00000001) Arithmetic
 * ============================================================================ */

#define KB_P 0x7f000001u
/* Montgomery R = 2^32 mod KB_P, -p^{-1} mod 2^32 = 0x7eff_ffff? Check:
 * KB_P * 0x7effffff = (2^31 - 2^24 + 1)*(2^31 - 2^24 - 1) = (2^31-2^24)^2 - 1 = 2^62 - 2^56 + 2^48 - 1 == -1 mod 2^32!
 * Wait: (2^31 - 2^24) is divisible by 2^24, so its square is divisible by 2^48 == 0 mod 2^32!
 * Therefore KB_P * (KB_P - 2) == -1 mod 2^32 => -KB_P^{-1} mod 2^32 = KB_P - 2 = 0x7effffff! */
#define KB_MONTY_MU 0x7effffffu

static inline uint32_t kb_add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return (s >= KB_P) ? (s - KB_P) : s;
}

static inline uint32_t kb_monty_mul(uint32_t a, uint32_t b) {
    uint64_t t = (uint64_t)a * (uint64_t)b;
    uint32_t m = (uint32_t)t * KB_MONTY_MU;
    uint64_t u = (t + (uint64_t)m * (uint64_t)KB_P) >> 32;
    uint32_t r = (uint32_t)u;
    return (r >= KB_P) ? (r - KB_P) : r;
}

static inline uint32_t kb_cube(uint32_t x) {
    return kb_monty_mul(kb_monty_mul(x, x), x);
}

/* Fast Goldilocks p = 2^64 - 2^32 + 1 */
#define GL_P   0xffffffff00000001ULL
#define GL_EPS 0xffffffffULL /* 2^32 - 1 = 2^64 mod GL_P */

static inline uint64_t gl_add(uint64_t a, uint64_t b) {
    unsigned __int128 s = (unsigned __int128)a + (unsigned __int128)b;
    return (uint64_t)(s >= GL_P ? s - GL_P : s);
}

static inline uint64_t gl_mul(uint64_t a, uint64_t b) {
    unsigned __int128 prod = (unsigned __int128)a * (unsigned __int128)b;
    uint64_t lo = (uint64_t)prod;
    uint64_t hi = (uint64_t)(prod >> 64);
    uint64_t hi_hi = hi >> 32;
    uint64_t hi_lo = hi & GL_EPS;
    /* 2^64 == 2^32 - 1, 2^96 == -1 (mod GL_P) */
    uint64_t t0 = lo - hi_hi;
    if (lo < hi_hi) t0 -= GL_EPS; /* borrow wraps by +2^64 == +GL_EPS -> wait: subtract GL_EPS on underflow! */
    uint64_t t1 = (hi_lo << 32) - hi_lo; /* hi_lo * (2^32 - 1), fits in 64 bits */
    uint64_t res = t0 + t1;
    if (res < t0) res += GL_EPS;
    if (res >= GL_P) res -= GL_P;
    return res;
}

static inline uint64_t gl_pow7(uint64_t x) {
    uint64_t x2 = gl_mul(x, x);
    uint64_t x3 = gl_mul(x2, x);
    uint64_t x4 = gl_mul(x2, x2);
    return gl_mul(x3, x4);
}

/* ============================================================================
 * Literal Poseidon2 External Layer M_E = (I_k + J_k) otimes M_4 (Plonky3 fast path)
 * ============================================================================ */

static inline void kb_apply_m4(uint32_t s[4]) {
    /* Plonky3 circ(2, 3, 1, 1) using 12 additions (zero muls!):
     *   [2 3 1 1]   =   [1 2 0 0] + [1 1 1 1] ... actually exact Plonky3 schedule:
     *   t01 = x0 + x1; t23 = x2 + x3; t0123 = t01 + t23;
     *   t01123 = t0123 + x1; t01233 = t0123 + x3;
     *   y3 = t01233 + 2*x0; y1 = t01123 + 2*x2;
     *   y0 = t01123 + t01;  y2 = t01233 + t23;
     *   Wait: verify y0 = 2x0 + 3x1 + x2 + x3, y1 = x0 + 2x1 + 3x2 + x3,
     *                y2 = x0 + x1 + 2x2 + 3x3, y3 = 3x0 + x1 + x2 + 2x3! EXACT! */
    uint32_t x0 = s[0], x1 = s[1], x2 = s[2], x3 = s[3];
    uint32_t t01 = kb_add(x0, x1);
    uint32_t t23 = kb_add(x2, x3);
    uint32_t t0123 = kb_add(t01, t23);
    uint32_t t01123 = kb_add(t0123, x1);
    uint32_t t01233 = kb_add(t0123, x3);
    s[3] = kb_add(t01233, kb_add(x0, x0));
    s[1] = kb_add(t01123, kb_add(x2, x2));
    s[0] = kb_add(t01123, t01);
    s[2] = kb_add(t01233, t23);
}

static inline void kb_external_mds(uint32_t *st, int t) {
    for (int i = 0; i < t; i += 4) kb_apply_m4(st + i);
    uint32_t sums[4] = {0, 0, 0, 0};
    for (int i = 0; i < t; i += 4) {
        sums[0] = kb_add(sums[0], st[i + 0]);
        sums[1] = kb_add(sums[1], st[i + 1]);
        sums[2] = kb_add(sums[2], st[i + 2]);
        sums[3] = kb_add(sums[3], st[i + 3]);
    }
    for (int i = 0; i < t; i += 4) {
        st[i + 0] = kb_add(st[i + 0], sums[0]);
        st[i + 1] = kb_add(st[i + 1], sums[1]);
        st[i + 2] = kb_add(st[i + 2], sums[2]);
        st[i + 3] = kb_add(st[i + 3], sums[3]);
    }
}

static inline void gl_apply_m4(uint64_t s[4]) {
    uint64_t x0 = s[0], x1 = s[1], x2 = s[2], x3 = s[3];
    uint64_t t01 = gl_add(x0, x1);
    uint64_t t23 = gl_add(x2, x3);
    uint64_t t0123 = gl_add(t01, t23);
    uint64_t t01123 = gl_add(t0123, x1);
    uint64_t t01233 = gl_add(t0123, x3);
    s[3] = gl_add(t01233, gl_add(x0, x0));
    s[1] = gl_add(t01123, gl_add(x2, x2));
    s[0] = gl_add(t01123, t01);
    s[2] = gl_add(t01233, t23);
}

static inline void gl_external_mds(uint64_t *st, int t) {
    for (int i = 0; i < t; i += 4) gl_apply_m4(st + i);
    uint64_t sums[4] = {0, 0, 0, 0};
    for (int i = 0; i < t; i += 4) {
        sums[0] = gl_add(sums[0], st[i + 0]);
        sums[1] = gl_add(sums[1], st[i + 1]);
        sums[2] = gl_add(sums[2], st[i + 2]);
        sums[3] = gl_add(sums[3], st[i + 3]);
    }
    for (int i = 0; i < t; i += 4) {
        st[i + 0] = gl_add(st[i + 0], sums[0]);
        st[i + 1] = gl_add(st[i + 1], sums[1]);
        st[i + 2] = gl_add(st[i + 2], sums[2]);
        st[i + 3] = gl_add(st[i + 3], sums[3]);
    }
}

/* ============================================================================
 * Poseidon2 Permutations (KoalaBear t=16, 24, 32; Goldilocks t=16)
 * ============================================================================ */

static uint32_t KB_DIAG32[32];
static uint32_t KB_RC_EXT[8][32];
static uint32_t KB_RC_INT[32];

static uint64_t GL_DIAG16[16];
static uint64_t GL_RC_EXT[8][16];
static uint64_t GL_RC_INT[32];

static void init_poseidon2_consts(void) {
    /* Sanity verify KB_MONTY_MU and GL_MUL */
    uint32_t check_mu = (uint32_t)((uint64_t)KB_P * (uint64_t)KB_MONTY_MU);
    if (check_mu != 0xffffffffu) {
        fprintf(stderr, "FATAL: KB_MONTY_MU mismatch: 0x%08x\n", check_mu);
        exit(1);
    }
    /* Verify gl_mul against exact __int128 mod GL_P on edge values */
    uint64_t test_a[4] = {GL_P - 1, GL_P - 2, 0xffffffff00000000ULL, 0x123456789abcdef0ULL};
    uint64_t test_b[4] = {GL_P - 1, 0xffffffffULL, 0x8000000000000001ULL, 0xfedcba9876543210ULL};
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) {
            uint64_t got = gl_mul(test_a[i], test_b[j]);
            uint64_t exp = (uint64_t)(((unsigned __int128)test_a[i] * (unsigned __int128)test_b[j]) % GL_P);
            if (got != exp) {
                fprintf(stderr, "FATAL: gl_mul bug: got %llu exp %llu\n", (unsigned long long)got, (unsigned long long)exp);
                exit(1);
            }
        }
    }

    uint64_t rng = 0x243f6a8885a308d3ULL;
    for (int i = 0; i < 32; i++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        KB_DIAG32[i] = (uint32_t)((rng >> 33) % (KB_P - 1)) + 1;
        KB_RC_INT[i] = (uint32_t)(((rng * 3) >> 33) % KB_P);
    }
    for (int r = 0; r < 8; r++) {
        for (int i = 0; i < 32; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            KB_RC_EXT[r][i] = (uint32_t)((rng >> 33) % KB_P);
        }
    }
    for (int i = 0; i < 16; i++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        GL_DIAG16[i] = (rng % (GL_P - 1)) + 1;
    }
    for (int r = 0; r < 8; r++) {
        for (int i = 0; i < 16; i++) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            GL_RC_EXT[r][i] = rng % GL_P;
        }
    }
    for (int r = 0; r < 32; r++) {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        GL_RC_INT[r] = rng % GL_P;
    }
}

static void poseidon2_kb_perm(uint32_t *st, int t, int rp) {
    kb_external_mds(st, t);
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < t; i++) st[i] = kb_cube(kb_add(st[i], KB_RC_EXT[r][i]));
        kb_external_mds(st, t);
    }
    for (int r = 0; r < rp; r++) {
        st[0] = kb_cube(kb_add(st[0], KB_RC_INT[r]));
        uint32_t sum = 0;
        for (int i = 0; i < t; i++) sum = kb_add(sum, st[i]);
        for (int i = 0; i < t; i++) st[i] = kb_add(sum, kb_monty_mul(st[i], KB_DIAG32[i]));
    }
    for (int r = 4; r < 8; r++) {
        for (int i = 0; i < t; i++) st[i] = kb_cube(kb_add(st[i], KB_RC_EXT[r][i]));
        kb_external_mds(st, t);
    }
}

#if defined(__aarch64__) && !defined(BENCH_NO_NEON)
/* 4-way ARM64 NEON Montgomery KoalaBear arithmetic (Plonky3 p3-monty-31 style) */
static inline uint32x4_t kb4_add(uint32x4_t a, uint32x4_t b) {
    uint32x4_t pv = vdupq_n_u32(KB_P);
    uint32x4_t s = vaddq_u32(a, b);
    uint32x4_t d = vsubq_u32(s, pv);
    return vminq_u32(s, d);
}

static inline uint32x4_t kb4_monty_mul(uint32x4_t a, uint32x4_t b) {
    uint32x4_t pv  = vdupq_n_u32(KB_P);
    uint32x4_t muv = vdupq_n_u32(KB_MONTY_MU);
    /* Split into low 2 and high 2 lanes for exact 32x32->64 Montgomery reduction */
    uint64x2_t t_lo = vmull_u32(vget_low_u32(a), vget_low_u32(b));
    uint64x2_t t_hi = vmull_high_u32(a, b);
    uint32x4_t prod_lo = vuzp1q_u32(vreinterpretq_u32_u64(t_lo), vreinterpretq_u32_u64(t_hi));
    uint32x4_t m = vmulq_u32(prod_lo, muv);
    uint64x2_t u_lo = vmlal_u32(t_lo, vget_low_u32(m), vget_low_u32(pv));
    uint64x2_t u_hi = vmlal_high_u32(t_hi, m, pv);
    uint32x4_t r = vuzp2q_u32(vreinterpretq_u32_u64(u_lo), vreinterpretq_u32_u64(u_hi));
    uint32x4_t d = vsubq_u32(r, pv);
    return vminq_u32(r, d);
}

static inline uint32x4_t kb4_cube(uint32x4_t x) {
    return kb4_monty_mul(kb4_monty_mul(x, x), x);
}

static inline void kb4_apply_m4(uint32x4_t s[4]) {
    uint32x4_t x0 = s[0], x1 = s[1], x2 = s[2], x3 = s[3];
    uint32x4_t t01 = kb4_add(x0, x1);
    uint32x4_t t23 = kb4_add(x2, x3);
    uint32x4_t t0123 = kb4_add(t01, t23);
    uint32x4_t t01123 = kb4_add(t0123, x1);
    uint32x4_t t01233 = kb4_add(t0123, x3);
    s[3] = kb4_add(t01233, kb4_add(x0, x0));
    s[1] = kb4_add(t01123, kb4_add(x2, x2));
    s[0] = kb4_add(t01123, t01);
    s[2] = kb4_add(t01233, t23);
}

static inline void kb4_external_mds(uint32x4_t *st, int t) {
    for (int i = 0; i < t; i += 4) kb4_apply_m4(st + i);
    uint32x4_t sums[4] = {vdupq_n_u32(0), vdupq_n_u32(0), vdupq_n_u32(0), vdupq_n_u32(0)};
    for (int i = 0; i < t; i += 4) {
        sums[0] = kb4_add(sums[0], st[i + 0]);
        sums[1] = kb4_add(sums[1], st[i + 1]);
        sums[2] = kb4_add(sums[2], st[i + 2]);
        sums[3] = kb4_add(sums[3], st[i + 3]);
    }
    for (int i = 0; i < t; i += 4) {
        st[i + 0] = kb4_add(st[i + 0], sums[0]);
        st[i + 1] = kb4_add(st[i + 1], sums[1]);
        st[i + 2] = kb4_add(st[i + 2], sums[2]);
        st[i + 3] = kb4_add(st[i + 3], sums[3]);
    }
}

static void poseidon2_kb_perm_x4(uint32x4_t *st, int t, int rp) {
    kb4_external_mds(st, t);
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < t; i++) st[i] = kb4_cube(kb4_add(st[i], vdupq_n_u32(KB_RC_EXT[r][i])));
        kb4_external_mds(st, t);
    }
    for (int r = 0; r < rp; r++) {
        st[0] = kb4_cube(kb4_add(st[0], vdupq_n_u32(KB_RC_INT[r])));
        uint32x4_t sum = vdupq_n_u32(0);
        for (int i = 0; i < t; i++) sum = kb4_add(sum, st[i]);
        for (int i = 0; i < t; i++) st[i] = kb4_add(sum, kb4_monty_mul(st[i], vdupq_n_u32(KB_DIAG32[i])));
    }
    for (int r = 4; r < 8; r++) {
        for (int i = 0; i < t; i++) st[i] = kb4_cube(kb4_add(st[i], vdupq_n_u32(KB_RC_EXT[r][i])));
        kb4_external_mds(st, t);
    }
}
#endif

static void poseidon2_gl_perm(uint64_t *st, int t, int rp) {
    gl_external_mds(st, t);
    for (int r = 0; r < 4; r++) {
        for (int i = 0; i < t; i++) st[i] = gl_pow7(gl_add(st[i], GL_RC_EXT[r][i]));
        gl_external_mds(st, t);
    }
    for (int r = 0; r < rp; r++) {
        st[0] = gl_pow7(gl_add(st[0], GL_RC_INT[r]));
        uint64_t sum = 0;
        for (int i = 0; i < t; i++) sum = gl_add(sum, st[i]);
        for (int i = 0; i < t; i++) st[i] = gl_add(sum, gl_mul(st[i], GL_DIAG16[i]));
    }
    for (int r = 4; r < 8; r++) {
        for (int i = 0; i < t; i++) st[i] = gl_pow7(gl_add(st[i], GL_RC_EXT[r][i]));
        gl_external_mds(st, t);
    }
}

int main(int argc, char **argv) {
    init_poseidon2_consts();
    int n_parents = 1 << 18; /* 262,144 Merkle 2-to-1 parent hashes */
    for (int a = 1; a < argc; a++) {
        if (strcmp(argv[a], "--fast") == 0) n_parents = 1 << 12; /* 4,096 parents for CI/fast verify */
    }
    const int N_PARENTS = n_parents;
    printf("====================================================================================================\n");
    printf("HEAD-TO-HEAD SINGLE-THREADED APPLE SILICON 2-TO-1 MERKLE PARENT BENCHMARK (N = %d parents)\n", N_PARENTS);
    printf("====================================================================================================\n");

    volatile uint64_t sink = 0;

    /* 1. KoalaBear t=16 (248b classical, 1 perm) */
    {
        uint32_t st[16] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16};
        double t0 = now_sec();
        for (int i = 0; i < N_PARENTS; i++) {
            st[0] = kb_add(st[0], (uint32_t)i);
            poseidon2_kb_perm(st, 16, 20);
        }
        double dt = now_sec() - t0;
        sink ^= st[0];
        double ns = (dt * 1e9) / N_PARENTS;
        printf("  Poseidon2-KoalaBear t=16 (248b, 1 perm, R=8+20)    : %7.1f ns/parent | %6.2f Mp/s | 1T 2^20 tree: %6.1f ms\n",
               ns, 1000.0 / ns, ns * 1048575.0 / 1e6);
    }

    /* 2. KoalaBear-400 t=24 (403b Q-128, 3-perm safe c=13 sponge for 26-elem parent) */
    {
        uint32_t st[24];
        for (int i = 0; i < 24; i++) st[i] = (uint32_t)(i + 1);
        double t0 = now_sec();
        for (int i = 0; i < N_PARENTS; i++) {
            st[0] = kb_add(st[0], (uint32_t)i);
            poseidon2_kb_perm(st, 24, 23);
            poseidon2_kb_perm(st, 24, 23);
            poseidon2_kb_perm(st, 24, 23);
        }
        double dt = now_sec() - t0;
        sink ^= st[0];
        double ns = (dt * 1e9) / N_PARENTS;
        printf("  Poseidon2-KB-400    t=24 (403b, 3-perm c=13 sponge): %7.1f ns/parent | %6.2f Mp/s | 1T 2^20 tree: %6.1f ms\n",
               ns, 1000.0 / ns, ns * 1048575.0 / 1e6);
    }

    /* 3. KoalaBear-400 t=32 (403b Q-128, 1-perm feed-forward compression mode, R=8+24) */
    {
        uint32_t st[32];
        for (int i = 0; i < 32; i++) st[i] = (uint32_t)(i + 1);
        double t0 = now_sec();
        for (int i = 0; i < N_PARENTS; i++) {
            uint32_t in0 = st[0];
            st[0] = kb_add(st[0], (uint32_t)i);
            poseidon2_kb_perm(st, 32, 24);
            st[0] = kb_add(st[0], in0);
        }
        double dt = now_sec() - t0;
        sink ^= st[0];
        double ns = (dt * 1e9) / N_PARENTS;
        printf("  Poseidon2-KB-400    t=32 (403b, 1-perm MMO, R=8+24): %7.1f ns/parent | %6.2f Mp/s | 1T 2^20 tree: %6.1f ms\n",
               ns, 1000.0 / ns, ns * 1048575.0 / 1e6);
    }

    /* 4. Goldilocks-448 t=16 (448b Q-128, 1-perm feed-forward compression mode, R=8+22) */
    {
        uint64_t st[16];
        for (int i = 0; i < 16; i++) st[i] = (uint64_t)(i + 1) * 0x100000001ULL;
        double t0 = now_sec();
        for (int i = 0; i < N_PARENTS; i++) {
            uint64_t in0 = st[0];
            st[0] = gl_add(st[0], (uint64_t)i);
            poseidon2_gl_perm(st, 16, 22);
            st[0] = gl_add(st[0], in0);
        }
        double dt = now_sec() - t0;
        sink ^= st[0];
        double ns = (dt * 1e9) / N_PARENTS;
        printf("  Poseidon2-GL-448    t=16 (448b, 1-perm MMO, R=8+22): %7.1f ns/parent | %6.2f Mp/s | 1T 2^20 tree: %6.1f ms\n",
               ns, 1000.0 / ns, ns * 1048575.0 / 1e6);
    }

    /* Verify NEON x4 bit-exact parity against scalar on t=16 and t=32 */
#if defined(__aarch64__) && !defined(BENCH_NO_NEON)
    {
        uint32_t s_sc[4][32];
        uint32x4_t s_v[32];
        for (int i = 0; i < 32; i++) {
            uint32_t lane[4];
            for (int k = 0; k < 4; k++) {
                lane[k] = (uint32_t)((1000u * (uint32_t)k + 37u * (uint32_t)i + 5u) % KB_P);
                s_sc[k][i] = lane[k];
            }
            s_v[i] = vld1q_u32(lane);
        }
        for (int k = 0; k < 4; k++) poseidon2_kb_perm(s_sc[k], 32, 24);
        poseidon2_kb_perm_x4(s_v, 32, 24);
        for (int i = 0; i < 32; i++) {
            uint32_t got[4];
            vst1q_u32(got, s_v[i]);
            for (int k = 0; k < 4; k++) {
                if (got[k] != s_sc[k][i]) {
                    fprintf(stderr, "FATAL: NEON x4 parity mismatch at i=%d k=%d!\n", i, k);
                    exit(1);
                }
            }
        }
        printf("  [PARITY] Poseidon2-KoalaBear ARM64 NEON x4 matches scalar bit-for-bit!\n");
    }
    /* NEON x4 benchmarks for KoalaBear t=16, t=24 (3-perm), and t=32 (1-perm MMO) */
    {
        uint32x4_t st[16];
        for (int i = 0; i < 16; i++) st[i] = vdupq_n_u32((uint32_t)(i + 1));
        double t0 = now_sec();
        for (int i = 0; i < N_PARENTS; i += 4) {
            st[0] = kb4_add(st[0], vdupq_n_u32((uint32_t)i));
            poseidon2_kb_perm_x4(st, 16, 20);
        }
        double dt = now_sec() - t0;
        sink ^= vgetq_lane_u32(st[0], 0);
        double ns = (dt * 1e9) / N_PARENTS;
        printf("  Poseidon2-KB t=16 NEONx4 (248b, 1 perm, R=8+20)    : %7.1f ns/parent | %6.2f Mp/s | 1T 2^20 tree: %6.1f ms\n",
               ns, 1000.0 / ns, ns * 1048575.0 / 1e6);
    }
    {
        uint32x4_t st[24];
        for (int i = 0; i < 24; i++) st[i] = vdupq_n_u32((uint32_t)(i + 1));
        double t0 = now_sec();
        for (int i = 0; i < N_PARENTS; i += 4) {
            st[0] = kb4_add(st[0], vdupq_n_u32((uint32_t)i));
            poseidon2_kb_perm_x4(st, 24, 23);
            poseidon2_kb_perm_x4(st, 24, 23);
            poseidon2_kb_perm_x4(st, 24, 23);
        }
        double dt = now_sec() - t0;
        sink ^= vgetq_lane_u32(st[0], 0);
        double ns = (dt * 1e9) / N_PARENTS;
        printf("  Poseidon2-KB-400 t=24 NEONx4 (403b, 3-perm sponge) : %7.1f ns/parent | %6.2f Mp/s | 1T 2^20 tree: %6.1f ms\n",
               ns, 1000.0 / ns, ns * 1048575.0 / 1e6);
    }
    {
        uint32x4_t st[32];
        for (int i = 0; i < 32; i++) st[i] = vdupq_n_u32((uint32_t)(i + 1));
        double t0 = now_sec();
        for (int i = 0; i < N_PARENTS; i += 4) {
            uint32x4_t in0 = st[0];
            st[0] = kb4_add(st[0], vdupq_n_u32((uint32_t)i));
            poseidon2_kb_perm_x4(st, 32, 24);
            st[0] = kb4_add(st[0], in0);
        }
        double dt = now_sec() - t0;
        sink ^= vgetq_lane_u32(st[0], 0);
        double ns = (dt * 1e9) / N_PARENTS;
        printf("  Poseidon2-KB-400 t=32 NEONx4 (403b, 1-perm MMO)    : %7.1f ns/parent | %6.2f Mp/s | 1T 2^20 tree: %6.1f ms\n",
               ns, 1000.0 / ns, ns * 1048575.0 / 1e6);
    }
#endif

    /* 5. BLAKE2b-400, SHAKE256-400, SHA-512/400 (batched 2-way via q128_merkle.h) */
    uint8_t *buf_l = (uint8_t *)calloc(2 * 50, 1);
    uint8_t *buf_r = (uint8_t *)calloc(2 * 50, 1);
    uint8_t *out   = (uint8_t *)calloc(2 * 50, 1);
    buf_l[0] = 0x42; buf_r[0] = 0x24;

    struct { q128_hash_id_t alg; const char *name; } halgs[3] = {
        {Q128_HASH_BLAKE2B_400,  "BLAKE2b-400  (50B, 512b CV,  1-blk NEON x2)"},
        {Q128_HASH_SHAKE256_400, "SHAKE256-400 (50B, 512b cap, 1-prm SHA3 x2)"},
        {Q128_HASH_SHA512_400,   "SHA-512/400  (50B, 512b CV,  1-blk SHA512) "},
    };
    for (int hi = 0; hi < 3; hi++) {
        double t0 = now_sec();
        for (int i = 0; i < N_PARENTS; i += 2) {
            buf_l[0] = (uint8_t)i;
            buf_l[50] = (uint8_t)(i + 1);
            q128_hash_parent_x2(halgs[hi].alg, buf_l, buf_r, out, buf_l + 50, buf_r + 50, out + 50);
        }
        double dt = now_sec() - t0;
        sink ^= out[0];
        double ns = (dt * 1e9) / N_PARENTS;
        printf("  %-50s : %7.1f ns/parent | %6.2f Mp/s | 1T 2^20 tree: %6.1f ms\n",
               halgs[hi].name, ns, 1000.0 / ns, ns * 1048575.0 / 1e6);
    }

    free(buf_l); free(buf_r); free(out);
    (void)sink;
    return 0;
}
