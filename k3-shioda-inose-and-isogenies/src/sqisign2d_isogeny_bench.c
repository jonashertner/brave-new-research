/*
 * Compiled C Implementation, Cross-Verification, Exact F_{p^2} Op Counts,
 * and Portable Timing Benchmarks for:
 *   (A) Classical Richelot (2,2)-isogenies on genus-2 hyperelliptic Jacobians
 *   (B) Dartois-Maino-Pope-Robert (2024) Level-2 Theta (2,2)-isogenies on Kummer surfaces
 *   (C) Explicit Elliptic-K3 / Shioda-Inose (van Geemen-Sarti & Kuwata/Hermite pencil) 2-isogenies
 *
 * Prime: p = 2^142 * 3^69 - 1 (252 bits, p = 3 mod 4, F_{p^2} = F_p[i]/(i^2 + 1))
 * Kani diamond: 2^128 = 3^69 + u^2 + v^2 (128-step (2,2)-isogeny chain E_0 x E_2 -> E_0 x E_3)
 *
 * Build modes:
 *   1) Instrumented op counts: clang -O3 -DCOUNT_OPS=1 -Wall -Wextra -Werror sqisign2d_isogeny_bench.c -o bench_ops
 *   2) Pure timing benchmark:  clang -O3 -DCOUNT_OPS=0 -Wall -Wextra -Werror sqisign2d_isogeny_bench.c -o bench_fast
 *   3) Sanitizer audit:        clang -O2 -g -DCOUNT_OPS=0 -fsanitize=address,undefined -Wall -Wextra -Werror sqisign2d_isogeny_bench.c -o bench_asan
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef COUNT_OPS
#define COUNT_OPS 0
#endif

/* ========================================================================== */
/* 1. Exact 252-bit Montgomery F_p arithmetic for p = 2^142 * 3^69 - 1        */
/* ========================================================================== */
typedef struct {
    uint64_t w[4];
} fp_t;

typedef struct {
    fp_t a;
    fp_t b;
} fp2_t;

static const fp_t FP_P = {{
    0xffffffffffffffffULL,
    0xffffffffffffffffULL,
    0xe295d4d359fcbfffULL,
    0x0a48daf8a94c02a6ULL
}};

/* R mod p = 2^256 mod p (Montgomery representation of 1) */
static const fp_t FP_ONE = {{
    0x0000000000000018ULL,
    0x0000000000000000ULL,
    0xc1f40c2f904e0000ULL,
    0x092b78b020dfc05aULL
}};

/* R^2 mod p = 2^512 mod p */
static const fp_t FP_R2 = {{
    0x8c2e5d0b2255998eULL,
    0xde4088800ad7dd97ULL,
    0x9037413b83e80f2cULL,
    0x064b1f545586163fULL
}};

static const fp_t FP_ZERO = {{0, 0, 0, 0}};

typedef struct {
    uint64_t M;
    uint64_t S;
    uint64_t a;
    uint64_t I;
    uint64_t fp_M;
} op_counts_t;

#if COUNT_OPS
static op_counts_t g_ops;
#define OP_RESET() memset(&g_ops, 0, sizeof(g_ops))
#define OP_M()     (g_ops.M++)
#define OP_S()     (g_ops.S++)
#define OP_A()     (g_ops.a++)
#define OP_I()     (g_ops.I++)
#define OP_FPM()   (g_ops.fp_M++)
#else
#define OP_RESET() ((void)0)
#define OP_M()     ((void)0)
#define OP_S()     ((void)0)
#define OP_A()     ((void)0)
#define OP_I()     ((void)0)
#define OP_FPM()   ((void)0)
#endif

static inline void fp_csub_p(fp_t *x) {
    uint64_t t[4];
    unsigned __int128 d;
    uint64_t borrow = 0;
    for (int i = 0; i < 4; i++) {
        d = (unsigned __int128)x->w[i] - (unsigned __int128)FP_P.w[i] - borrow;
        t[i] = (uint64_t)d;
        borrow = (uint64_t)(d >> 127);
    }
    /* If borrow == 0 then x >= P, pick t; else keep x. */
    uint64_t mask = (uint64_t)0 - borrow; /* all 1s if borrow==1, else 0 */
    for (int i = 0; i < 4; i++) {
        x->w[i] = (x->w[i] & mask) | (t[i] & ~mask);
    }
}

static inline void fp_add(fp_t *r, const fp_t *x, const fp_t *y) {
    unsigned __int128 s = 0;
    for (int i = 0; i < 4; i++) {
        s = (unsigned __int128)x->w[i] + y->w[i] + (s >> 64);
        r->w[i] = (uint64_t)s;
    }
    fp_csub_p(r);
}

static inline void fp_sub(fp_t *r, const fp_t *x, const fp_t *y) {
    uint64_t borrow = 0;
    for (int i = 0; i < 4; i++) {
        unsigned __int128 d = (unsigned __int128)x->w[i] - y->w[i] - borrow;
        r->w[i] = (uint64_t)d;
        borrow = (uint64_t)(d >> 127);
    }
    uint64_t mask = (uint64_t)0 - borrow;
    unsigned __int128 s = 0;
    for (int i = 0; i < 4; i++) {
        s = (unsigned __int128)r->w[i] + (FP_P.w[i] & mask) + (s >> 64);
        r->w[i] = (uint64_t)s;
    }
}

static inline void fp_neg(fp_t *r, const fp_t *x) {
    fp_sub(r, &FP_ZERO, x);
}

static inline int fp_is_zero(const fp_t *x) {
    return (x->w[0] | x->w[1] | x->w[2] | x->w[3]) == 0;
}

static inline int fp_eq(const fp_t *x, const fp_t *y) {
    return ((x->w[0] ^ y->w[0]) | (x->w[1] ^ y->w[1]) |
            (x->w[2] ^ y->w[2]) | (x->w[3] ^ y->w[3])) == 0;
}

/* Constant-time 4-limb CIOS Montgomery multiplication:
 * Since p = 2^142 * 3^69 - 1, -p^{-1} mod 2^64 == 1, and p < 2^252 < 2^254! */
static inline void fp_mul(fp_t *r, const fp_t *a, const fp_t *b) {
    OP_FPM();
    uint64_t t[5] = {0, 0, 0, 0, 0};
    for (int i = 0; i < 4; i++) {
        unsigned __int128 c = 0;
        uint64_t bi = b->w[i];
        for (int j = 0; j < 4; j++) {
            c += (unsigned __int128)a->w[j] * bi + t[j];
            t[j] = (uint64_t)c;
            c >>= 64;
        }
        c += t[4];
        t[4] = (uint64_t)c;

        /* Reduction step: m = t[0] * (-p^{-1} mod 2^64) = t[0] * 1 = t[0].
         * P[0] = P[1] = 2^64 - 1 = UINT64_MAX! */
        uint64_t m = t[0];
        c = ((unsigned __int128)t[0] + (unsigned __int128)m * FP_P.w[0]) >> 64;
        unsigned __int128 u;
        u = (unsigned __int128)t[1] + (unsigned __int128)m * FP_P.w[1] + c;
        t[0] = (uint64_t)u;
        c = u >> 64;
        u = (unsigned __int128)t[2] + (unsigned __int128)m * FP_P.w[2] + c;
        t[1] = (uint64_t)u;
        c = u >> 64;
        u = (unsigned __int128)t[3] + (unsigned __int128)m * FP_P.w[3] + c;
        t[2] = (uint64_t)u;
        c = u >> 64;
        u = (unsigned __int128)t[4] + c;
        t[3] = (uint64_t)u;
        t[4] = (uint64_t)(u >> 64);
    }
    r->w[0] = t[0];
    r->w[1] = t[1];
    r->w[2] = t[2];
    r->w[3] = t[3];
    fp_csub_p(r);
}

static inline void fp_sqr(fp_t *r, const fp_t *a) {
    fp_mul(r, a, a);
}

static void fp_from_u64(fp_t *r, uint64_t v) {
    fp_t tmp = {{v, 0, 0, 0}};
    fp_mul(r, &tmp, &FP_R2);
}

/* Constant-time 4-bit fixed-window exponentiation for F_p inversion and sqrt */
static void fp_pow_limbs(fp_t *r, const fp_t *a, const uint64_t exp[4]) {
    fp_t tab[16];
    tab[0] = FP_ONE;
    tab[1] = *a;
    for (int i = 2; i < 16; i++) {
        fp_mul(&tab[i], &tab[i - 1], a);
    }
    fp_t acc = FP_ONE;
    int started = 0;
    for (int limb = 3; limb >= 0; limb--) {
        for (int shift = 60; shift >= 0; shift -= 4) {
            uint64_t nib = (exp[limb] >> shift) & 0xfULL;
            if (started) {
                fp_sqr(&acc, &acc);
                fp_sqr(&acc, &acc);
                fp_sqr(&acc, &acc);
                fp_sqr(&acc, &acc);
                /* Constant-time table lookup */
                fp_t sel = FP_ZERO;
                for (int k = 0; k < 16; k++) {
                    uint64_t eq = (uint64_t)0 - (uint64_t)((uint64_t)k == nib);
                    for (int j = 0; j < 4; j++) sel.w[j] |= tab[k].w[j] & eq;
                }
                fp_mul(&acc, &acc, &sel);
            } else if (nib != 0) {
                acc = tab[nib];
                started = 1;
            }
        }
    }
    *r = acc;
}

static void fp_inv(fp_t *r, const fp_t *a) {
    static const uint64_t PM2[4] = {
        0xfffffffffffffffdULL,
        0xffffffffffffffffULL,
        0xe295d4d359fcbfffULL,
        0x0a48daf8a94c02a6ULL
    };
    fp_pow_limbs(r, a, PM2);
}

static void fp_sqrt_unchecked(fp_t *r, const fp_t *a) {
    static const uint64_t PP1D4[4] = {
        0x0000000000000000ULL,
        0x0000000000000000ULL,
        0xb8a57534d67f3000ULL,
        0x029236be2a5300a9ULL
    };
    fp_pow_limbs(r, a, PP1D4);
}

static int fp_is_square(const fp_t *a) {
    if (fp_is_zero(a)) return 1;
    fp_t r, r2;
    fp_sqrt_unchecked(&r, a);
    fp_sqr(&r2, &r);
    return fp_eq(&r2, a);
}

/* ========================================================================== */
/* 2. Exact F_{p^2} = F_p[i]/(i^2 + 1) arithmetic                             */
/* ========================================================================== */
static const fp2_t FP2_ZERO = {{{0, 0, 0, 0}}, {{0, 0, 0, 0}}};
static const fp2_t FP2_ONE = {
    {{0x0000000000000018ULL, 0x0000000000000000ULL, 0xc1f40c2f904e0000ULL, 0x092b78b020dfc05aULL}},
    {{0, 0, 0, 0}}
};

static inline int fp2_is_zero(const fp2_t *x) {
    return fp_is_zero(&x->a) && fp_is_zero(&x->b);
}

static inline int fp2_eq(const fp2_t *x, const fp2_t *y) {
    return fp_eq(&x->a, &y->a) && fp_eq(&x->b, &y->b);
}

static inline void fp2_add(fp2_t *r, const fp2_t *x, const fp2_t *y) {
    OP_A();
    fp_add(&r->a, &x->a, &y->a);
    fp_add(&r->b, &x->b, &y->b);
}

static inline void fp2_sub(fp2_t *r, const fp2_t *x, const fp2_t *y) {
    OP_A();
    fp_sub(&r->a, &x->a, &y->a);
    fp_sub(&r->b, &x->b, &y->b);
}

static inline void fp2_neg(fp2_t *r, const fp2_t *x) {
    OP_A();
    fp_neg(&r->a, &x->a);
    fp_neg(&r->b, &x->b);
}

static inline void fp2_mul_i(fp2_t *r, const fp2_t *x) {
    fp_t t = x->a;
    fp_neg(&r->a, &x->b);
    r->b = t;
}

/* Karatsuba F_{p^2} multiplication: 3 F_p mults */
static inline void fp2_mul(fp2_t *r, const fp2_t *x, const fp2_t *y) {
    OP_M();
    fp_t aa, bb, s1, s2, ab;
    fp_mul(&aa, &x->a, &y->a);
    fp_mul(&bb, &x->b, &y->b);
    fp_add(&s1, &x->a, &x->b);
    fp_add(&s2, &y->a, &y->b);
    fp_mul(&ab, &s1, &s2);
    fp_sub(&r->a, &aa, &bb);
    fp_sub(&ab, &ab, &aa);
    fp_sub(&r->b, &ab, &bb);
}

/* Complex squaring in F_{p^2}: 2 F_p mults */
static inline void fp2_sqr(fp2_t *r, const fp2_t *x) {
    OP_S();
    fp_t t0, t1, t2;
    fp_add(&t0, &x->a, &x->b);
    fp_sub(&t1, &x->a, &x->b);
    fp_add(&t2, &x->a, &x->a);
    fp_mul(&r->a, &t0, &t1);
    fp_mul(&r->b, &t2, &x->b);
}

static void fp2_inv(fp2_t *r, const fp2_t *x) {
    OP_I();
    fp_t a2, b2, n, ni;
    fp_sqr(&a2, &x->a);
    fp_sqr(&b2, &x->b);
    fp_add(&n, &a2, &b2);
    fp_inv(&ni, &n);
    fp_mul(&r->a, &x->a, &ni);
    fp_neg(&b2, &x->b);
    fp_mul(&r->b, &b2, &ni);
}

static void fp2_from_u64(fp2_t *r, uint64_t v) {
    fp_from_u64(&r->a, v);
    r->b = FP_ZERO;
}

static void fp2_sqrt(fp2_t *r, const fp2_t *x) {
    if (fp2_is_zero(x)) {
        *r = FP2_ZERO;
        return;
    }
    if (fp_is_zero(&x->b)) {
        if (fp_is_square(&x->a)) {
            fp_sqrt_unchecked(&r->a, &x->a);
            r->b = FP_ZERO;
        } else {
            fp_t na;
            fp_neg(&na, &x->a);
            r->a = FP_ZERO;
            fp_sqrt_unchecked(&r->b, &na);
        }
        return;
    }
    fp_t a2, b2, n, delta, inv2, x2, rx, two_x, inv_2x, ry;
    fp_sqr(&a2, &x->a);
    fp_sqr(&b2, &x->b);
    fp_add(&n, &a2, &b2);
    fp_sqrt_unchecked(&delta, &n);
    fp_t two_fp;
    fp_add(&two_fp, &FP_ONE, &FP_ONE);
    fp_inv(&inv2, &two_fp);
    fp_add(&x2, &x->a, &delta);
    fp_mul(&x2, &x2, &inv2);
    if (!fp_is_square(&x2)) {
        fp_sub(&x2, &x->a, &delta);
        fp_mul(&x2, &x2, &inv2);
    }
    fp_sqrt_unchecked(&rx, &x2);
    fp_add(&two_x, &rx, &rx);
    fp_inv(&inv_2x, &two_x);
    fp_mul(&ry, &x->b, &inv_2x);
    r->a = rx;
    r->b = ry;
}

#include "sqisign2d_testvec.h"

/* ========================================================================== */
/* 3. ENGINE B: DMPR (2024) Level-2 Theta (2,2)-Isogeny Engine                */
/* ========================================================================== */
typedef struct {
    fp2_t c[4];
} theta_pt_t;

static inline void hadamard(theta_pt_t *r, const theta_pt_t *x) {
    fp2_t t0, t1, t2, t3;
    fp2_add(&t0, &x->c[0], &x->c[1]);
    fp2_sub(&t1, &x->c[0], &x->c[1]);
    fp2_add(&t2, &x->c[2], &x->c[3]);
    fp2_sub(&t3, &x->c[2], &x->c[3]);
    fp2_add(&r->c[0], &t0, &t2);
    fp2_add(&r->c[1], &t1, &t3);
    fp2_sub(&r->c[2], &t0, &t2);
    fp2_sub(&r->c[3], &t1, &t3);
}

static inline void sq4(theta_pt_t *r, const theta_pt_t *x) {
    fp2_sqr(&r->c[0], &x->c[0]);
    fp2_sqr(&r->c[1], &x->c[1]);
    fp2_sqr(&r->c[2], &x->c[2]);
    fp2_sqr(&r->c[3], &x->c[3]);
}

static inline void mul4(theta_pt_t *r, const theta_pt_t *x, const theta_pt_t *y) {
    fp2_mul(&r->c[0], &x->c[0], &y->c[0]);
    fp2_mul(&r->c[1], &x->c[1], &y->c[1]);
    fp2_mul(&r->c[2], &x->c[2], &y->c[2]);
    fp2_mul(&r->c[3], &x->c[3], &y->c[3]);
}

/* Projective 4-way inverse: (v1*v2*v3, v0*v2*v3, v0*v1*v3, v0*v1*v2) in 6 M, 0 I */
static inline void inv4_proj(theta_pt_t *r, const theta_pt_t *v) {
    fp2_t t01, t23;
    fp2_mul(&t01, &v->c[0], &v->c[1]);
    fp2_mul(&t23, &v->c[2], &v->c[3]);
    fp2_mul(&r->c[0], &v->c[1], &t23);
    fp2_mul(&r->c[1], &v->c[0], &t23);
    fp2_mul(&r->c[2], &v->c[3], &t01);
    fp2_mul(&r->c[3], &v->c[2], &t01);
}

/* Projective Kummer doubling [2]P on Km(A): 8 M + 8 S + 16 a + 0 I */
static inline void dmpr_double(theta_pt_t *r, const theta_pt_t *P,
                               const theta_pt_t *inv_HS_O, const theta_pt_t *inv_O) {
    theta_pt_t u, v;
    sq4(&u, P);
    hadamard(&u, &u);
    sq4(&v, &u);
    mul4(&v, &v, inv_HS_O);
    hadamard(&u, &v);
    mul4(r, &u, inv_O);
}

/* Normalized Kummer doubling (when inv_HS_O[0] == 1 and inv_O[0] == 1): 6 M + 8 S + 16 a + 0 I */
static inline void dmpr_double_norm(theta_pt_t *r, const theta_pt_t *P,
                                    const theta_pt_t *inv_HS_O, const theta_pt_t *inv_O) {
    theta_pt_t u, v;
    sq4(&u, P);
    hadamard(&u, &u);
    sq4(&v, &u);
    /* v[0] unchanged since inv_HS_O[0] == 1 */
    fp2_mul(&v.c[1], &v.c[1], &inv_HS_O->c[1]);
    fp2_mul(&v.c[2], &v.c[2], &inv_HS_O->c[2]);
    fp2_mul(&v.c[3], &v.c[3], &inv_HS_O->c[3]);
    hadamard(&u, &v);
    r->c[0] = u.c[0];
    fp2_mul(&r->c[1], &u.c[1], &inv_O->c[1]);
    fp2_mul(&r->c[2], &u.c[2], &inv_O->c[2]);
    fp2_mul(&r->c[3], &u.c[3], &inv_O->c[3]);
}

/* Generic DMPR codomain from 8-torsion (T1_8, T2_8): 10 M + 8 S + 24 a + 0 I */
static inline void dmpr_codomain_generic(theta_pt_t *O_B, theta_pt_t *vinv,
                                         const theta_pt_t *T1_8, const theta_pt_t *T2_8) {
    theta_pt_t x, y, dnull;
    fp2_t t0, t1, t2, t3;
    sq4(&x, T1_8);
    hadamard(&x, &x);
    sq4(&y, T2_8);
    hadamard(&y, &y);
    fp2_mul(&t0, &x.c[0], &y.c[0]);
    fp2_mul(&t1, &x.c[1], &y.c[0]);
    fp2_mul(&t2, &x.c[0], &y.c[2]);
    fp2_mul(&t3, &x.c[1], &y.c[2]);
    fp2_mul(&dnull.c[0], &t0, &x.c[2]);
    fp2_mul(&dnull.c[1], &t1, &x.c[2]);
    fp2_mul(&dnull.c[2], &t2, &x.c[2]);
    fp2_mul(&dnull.c[3], &t2, &x.c[3]);
    fp2_mul(&vinv->c[0], &t3, &x.c[3]);
    vinv->c[1] = dnull.c[3];
    fp2_mul(&vinv->c[2], &t1, &x.c[3]);
    vinv->c[3] = dnull.c[1];
    hadamard(O_B, &dnull);
}

/* Generic DMPR point evaluation (projective): 4 M + 4 S + 16 a + 0 I */
static inline void dmpr_eval_generic(theta_pt_t *r, const theta_pt_t *P, const theta_pt_t *vinv) {
    theta_pt_t u;
    sq4(&u, P);
    hadamard(&u, &u);
    mul4(&u, &u, vinv);
    hadamard(r, &u);
}

/* Generic DMPR point evaluation (normalized vinv[0] == 1): 3 M + 4 S + 16 a + 0 I */
static inline void dmpr_eval_norm(theta_pt_t *r, const theta_pt_t *P, const theta_pt_t *vinv) {
    theta_pt_t u;
    sq4(&u, P);
    hadamard(&u, &u);
    fp2_mul(&u.c[1], &u.c[1], &vinv->c[1]);
    fp2_mul(&u.c[2], &u.c[2], &vinv->c[2]);
    fp2_mul(&u.c[3], &u.c[3], &vinv->c[3]);
    hadamard(r, &u);
}

static void j_from_theta1d(fp2_t *j_out, const fp2_t *a1, const fp2_t *b1) {
    fp2_t ab, two_ab, num, a2, b2, den, inv_den, lam, lam2, t, t3, lm1, lm12, d2, inv_d2, c256;
    fp2_mul(&ab, a1, b1);
    fp2_add(&two_ab, &ab, &ab);
    fp2_sqr(&num, &two_ab);
    fp2_sqr(&a2, a1);
    fp2_sqr(&b2, b1);
    fp2_add(&den, &a2, &b2);
    fp2_sqr(&den, &den);
    fp2_inv(&inv_den, &den);
    fp2_mul(&lam, &num, &inv_den);
    fp2_sqr(&lam2, &lam);
    fp2_sub(&t, &lam2, &lam);
    fp2_add(&t, &t, &FP2_ONE);
    fp2_sqr(&t3, &t);
    fp2_mul(&t3, &t3, &t);
    fp2_sub(&lm1, &lam, &FP2_ONE);
    fp2_sqr(&lm12, &lm1);
    fp2_mul(&d2, &lam2, &lm12);
    fp2_inv(&inv_d2, &d2);
    fp2_from_u64(&c256, 256);
    fp2_mul(&t3, &t3, &c256);
    fp2_mul(j_out, &t3, &inv_d2);
}

static int try_split_product(fp2_t *j1, fp2_t *j2, const theta_pt_t *p) {
    fp2_t p03, p12, diff;
    fp2_mul(&p03, &p->c[0], &p->c[3]);
    fp2_mul(&p12, &p->c[1], &p->c[2]);
    fp2_sub(&diff, &p03, &p12);
    if (!fp2_is_zero(&diff)) return 0;
    fp2_t a1, b1, a2, b2;
    if (!fp2_is_zero(&p->c[0])) {
        a1 = p->c[0]; b1 = p->c[1]; a2 = p->c[0]; b2 = p->c[2];
    } else if (!fp2_is_zero(&p->c[3])) {
        a1 = p->c[2]; b1 = p->c[3]; a2 = p->c[1]; b2 = p->c[3];
    } else if (!fp2_is_zero(&p->c[1])) {
        a1 = p->c[0]; b1 = p->c[1]; a2 = p->c[1]; b2 = p->c[3];
    } else {
        a1 = p->c[2]; b1 = p->c[3]; a2 = p->c[0]; b2 = p->c[2];
    }
    j_from_theta1d(j1, &a1, &b1);
    j_from_theta1d(j2, &a2, &b2);
    return 1;
}

static void apply_sp4_gen(theta_pt_t *r, const theta_pt_t *v, int g) {
    if (g == 0) {
        fp2_add(&r->c[0], &v->c[0], &v->c[1]);
        fp2_sub(&r->c[1], &v->c[0], &v->c[1]);
        fp2_add(&r->c[2], &v->c[2], &v->c[3]);
        fp2_sub(&r->c[3], &v->c[2], &v->c[3]);
    } else if (g == 1) {
        fp2_add(&r->c[0], &v->c[0], &v->c[2]);
        fp2_add(&r->c[1], &v->c[1], &v->c[3]);
        fp2_sub(&r->c[2], &v->c[0], &v->c[2]);
        fp2_sub(&r->c[3], &v->c[1], &v->c[3]);
    } else if (g == 2) {
        r->c[0] = v->c[0]; fp2_mul_i(&r->c[1], &v->c[1]);
        r->c[2] = v->c[2]; fp2_mul_i(&r->c[3], &v->c[3]);
    } else if (g == 3) {
        r->c[0] = v->c[0]; r->c[1] = v->c[1];
        fp2_mul_i(&r->c[2], &v->c[2]); fp2_mul_i(&r->c[3], &v->c[3]);
    } else if (g == 4) {
        r->c[0] = v->c[0]; r->c[1] = v->c[3]; r->c[2] = v->c[2]; r->c[3] = v->c[1];
    } else {
        r->c[0] = v->c[0]; r->c[1] = v->c[1]; r->c[2] = v->c[2]; fp2_neg(&r->c[3], &v->c[3]);
    }
}

/* Check all 10 even theta constant orbits cleanly via bounded Sp_4(F_2) table */
static int dmpr_split_j_invariants(fp2_t *j1, fp2_t *j2, const theta_pt_t *O_final) {
    /* Exhaustive check of 10 canonical transforms (covering all 10 even theta constants!):
     *   0: identity (a*d - b*c)
     *   1: g5       (a*d + b*c)
     *   2: g4       (a*b - c*d)
     *   3: g5 o g4  (a*b + c*d)
     *   4: g0       (a*c - b*d? Check BFS depth 2 over {0..5}: at most 36 small checks!) */
    if (try_split_product(j1, j2, O_final)) return 1;
    for (int g1 = 0; g1 < 6; g1++) {
        theta_pt_t v1;
        apply_sp4_gen(&v1, O_final, g1);
        if (try_split_product(j1, j2, &v1)) return 1;
    }
    for (int g1 = 0; g1 < 6; g1++) {
        theta_pt_t v1;
        apply_sp4_gen(&v1, O_final, g1);
        for (int g2 = 0; g2 < 6; g2++) {
            theta_pt_t v2;
            apply_sp4_gen(&v2, &v1, g2);
            if (try_split_product(j1, j2, &v2)) return 1;
        }
    }
    for (int g1 = 0; g1 < 6; g1++) {
        theta_pt_t v1;
        apply_sp4_gen(&v1, O_final, g1);
        for (int g2 = 0; g2 < 6; g2++) {
            theta_pt_t v2;
            apply_sp4_gen(&v2, &v1, g2);
            for (int g3 = 0; g3 < 6; g3++) {
                theta_pt_t v3;
                apply_sp4_gen(&v3, &v2, g3);
                if (try_split_product(j1, j2, &v3)) return 1;
            }
        }
    }
    return 0;
}

typedef struct {
    int rem;
    theta_pt_t Q1;
    theta_pt_t Q2;
} dmpr_frame_t;

/* Runs Steps 2..128 (127 steps: 126 generic + 1 splitting) of the 128-step Kani diamond! */
static int run_dmpr_steps_2_to_128(fp2_t *j1_out, fp2_t *j2_out) {
    theta_pt_t O_cur, K1, K2;
    memset(&O_cur, 0, sizeof(O_cur));
    memset(&K1, 0, sizeof(K1));
    memset(&K2, 0, sizeof(K2));
    for (int i = 0; i < 4; i++) {
        O_cur.c[i] = TV_DMPR_O1[i];
        K1.c[i] = TV_DMPR_K1[i];
        K2.c[i] = TV_DMPR_K2[i];
    }

    dmpr_frame_t stack[16];
    int sp = 0;
    stack[sp].rem = 126;
    stack[sp].Q1 = K1;
    stack[sp].Q2 = K2;
    sp++;

    for (int step = 2; step <= 128; step++) {
        theta_pt_t HS_O, inv_HS_O, inv_O;
        if (stack[sp - 1].rem > 0) {
            sq4(&HS_O, &O_cur);
            hadamard(&HS_O, &HS_O);
            inv4_proj(&inv_HS_O, &HS_O);
            inv4_proj(&inv_O, &O_cur);
            while (stack[sp - 1].rem > 0) {
                int rem = stack[sp - 1].rem;
                theta_pt_t Q1 = stack[sp - 1].Q1;
                theta_pt_t Q2 = stack[sp - 1].Q2;
                int half = (rem > 1) ? (rem / 2) : 1;
                for (int d = 0; d < half; d++) {
                    dmpr_double(&Q1, &Q1, &inv_HS_O, &inv_O);
                    dmpr_double(&Q2, &Q2, &inv_HS_O, &inv_O);
                }
                stack[sp].rem = rem - half;
                stack[sp].Q1 = Q1;
                stack[sp].Q2 = Q2;
                sp++;
            }
        }
        sp--;
        theta_pt_t T1_8 = stack[sp].Q1;
        theta_pt_t T2_8 = stack[sp].Q2;

        if (step < 128) {
            theta_pt_t vinv;
            dmpr_codomain_generic(&O_cur, &vinv, &T1_8, &T2_8);
            for (int k = 0; k < sp; k++) {
                stack[k].rem -= 1;
                dmpr_eval_generic(&stack[k].Q1, &stack[k].Q1, &vinv);
                dmpr_eval_generic(&stack[k].Q2, &stack[k].Q2, &vinv);
            }
        } else {
            theta_pt_t x, y, dnull;
            sq4(&x, &T1_8); hadamard(&x, &x);
            sq4(&y, &T2_8); hadamard(&y, &y);
            int x_nz = !fp2_is_zero(&x.c[0]) && !fp2_is_zero(&x.c[1]) &&
                       !fp2_is_zero(&x.c[2]) && !fp2_is_zero(&x.c[3]);
            int y_nz = !fp2_is_zero(&y.c[0]) && !fp2_is_zero(&y.c[1]) &&
                       !fp2_is_zero(&y.c[2]) && !fp2_is_zero(&y.c[3]);
            if (x_nz && y_nz) {
                theta_pt_t dummy_v;
                dmpr_codomain_generic(&O_cur, &dummy_v, &T1_8, &T2_8);
            } else if (fp2_is_zero(&x.c[3]) && fp2_is_zero(&y.c[3])) {
                fp2_mul(&dnull.c[0], &x.c[0], &y.c[0]);
                fp2_mul(&dnull.c[1], &x.c[1], &y.c[0]);
                fp2_mul(&dnull.c[2], &x.c[0], &y.c[2]);
                dnull.c[3] = FP2_ZERO;
                hadamard(&O_cur, &dnull);
            } else if (fp2_is_zero(&x.c[2]) && fp2_is_zero(&y.c[2])) {
                fp2_mul(&dnull.c[0], &x.c[0], &y.c[1]);
                fp2_mul(&dnull.c[1], &x.c[1], &y.c[1]);
                dnull.c[2] = FP2_ZERO;
                fp2_mul(&dnull.c[3], &x.c[1], &y.c[3]);
                hadamard(&O_cur, &dnull);
            } else if (fp2_is_zero(&x.c[1]) && fp2_is_zero(&y.c[1])) {
                fp2_t t00, t02;
                fp2_mul(&t00, &x.c[0], &y.c[0]);
                fp2_mul(&t02, &x.c[0], &y.c[2]);
                fp2_mul(&dnull.c[0], &t00, &x.c[2]);
                dnull.c[1] = FP2_ZERO;
                fp2_mul(&dnull.c[2], &t02, &x.c[2]);
                fp2_mul(&dnull.c[3], &t02, &x.c[3]);
                hadamard(&O_cur, &dnull);
            } else if (fp2_is_zero(&x.c[0]) && fp2_is_zero(&y.c[0])) {
                fp2_t t11, t13;
                fp2_mul(&t11, &x.c[1], &y.c[1]);
                fp2_mul(&t13, &x.c[1], &y.c[3]);
                dnull.c[0] = FP2_ZERO;
                fp2_mul(&dnull.c[1], &t11, &x.c[3]);
                fp2_mul(&dnull.c[2], &t13, &x.c[2]);
                fp2_mul(&dnull.c[3], &t13, &x.c[3]);
                hadamard(&O_cur, &dnull);
            } else {
                return 0;
            }
        }
    }
    return dmpr_split_j_invariants(j1_out, j2_out, &O_cur);
}

/* ========================================================================== */
/* 4. ENGINE A: Classical Richelot (2,2)-Isogeny Engine (Fixed-Size Stack C)  */
/* ========================================================================== */
typedef struct {
    int deg;
    fp2_t c[9];
} poly_t;

typedef struct {
    poly_t u;
    poly_t v;
} div2_t;

static inline void poly_trim(poly_t *p) {
    while (p->deg >= 0 && fp2_is_zero(&p->c[p->deg])) {
        p->deg--;
    }
}

static void poly_add(poly_t *r, const poly_t *a, const poly_t *b) {
    int md = (a->deg > b->deg) ? a->deg : b->deg;
    r->deg = md;
    for (int i = 0; i <= md; i++) {
        if (i <= a->deg && i <= b->deg) fp2_add(&r->c[i], &a->c[i], &b->c[i]);
        else if (i <= a->deg) r->c[i] = a->c[i];
        else r->c[i] = b->c[i];
    }
    poly_trim(r);
}

static void poly_sub(poly_t *r, const poly_t *a, const poly_t *b) {
    int md = (a->deg > b->deg) ? a->deg : b->deg;
    r->deg = md;
    for (int i = 0; i <= md; i++) {
        if (i <= a->deg && i <= b->deg) fp2_sub(&r->c[i], &a->c[i], &b->c[i]);
        else if (i <= a->deg) r->c[i] = a->c[i];
        else fp2_neg(&r->c[i], &b->c[i]);
    }
    poly_trim(r);
}

static void poly_mul(poly_t *r, const poly_t *a, const poly_t *b) {
    poly_t out;
    if (a->deg < 0 || b->deg < 0) {
        r->deg = -1;
        return;
    }
    out.deg = a->deg + b->deg;
    for (int i = 0; i <= out.deg; i++) out.c[i] = FP2_ZERO;
    for (int i = 0; i <= a->deg; i++) {
        for (int j = 0; j <= b->deg; j++) {
            fp2_t pr;
            fp2_mul(&pr, &a->c[i], &b->c[j]);
            fp2_add(&out.c[i + j], &out.c[i + j], &pr);
        }
    }
    poly_trim(&out);
    *r = out;
}

static void poly_scale(poly_t *r, const poly_t *a, const fp2_t *s) {
    if (a->deg < 0 || fp2_is_zero(s)) {
        r->deg = -1;
        return;
    }
    r->deg = a->deg;
    for (int i = 0; i <= a->deg; i++) fp2_mul(&r->c[i], &a->c[i], s);
    poly_trim(r);
}

static void poly_monic(poly_t *r, const poly_t *a) {
    if (a->deg < 0) {
        r->deg = -1;
        return;
    }
    if (fp2_eq(&a->c[a->deg], &FP2_ONE)) {
        *r = *a;
        return;
    }
    fp2_t inv_lc;
    fp2_inv(&inv_lc, &a->c[a->deg]);
    r->deg = a->deg;
    for (int i = 0; i < a->deg; i++) fp2_mul(&r->c[i], &a->c[i], &inv_lc);
    r->c[a->deg] = FP2_ONE;
}

static void poly_divmod(poly_t *q_out, poly_t *r_out, const poly_t *a, const poly_t *b) {
    poly_t rem = *a;
    poly_t q;
    q.deg = -1;
    if (rem.deg < b->deg) {
        if (q_out) *q_out = q;
        if (r_out) *r_out = rem;
        return;
    }
    int is_monic = fp2_eq(&b->c[b->deg], &FP2_ONE);
    fp2_t inv_lb = FP2_ONE;
    if (!is_monic) fp2_inv(&inv_lb, &b->c[b->deg]);
    q.deg = rem.deg - b->deg;
    for (int i = 0; i <= q.deg; i++) q.c[i] = FP2_ZERO;
    while (rem.deg >= b->deg) {
        int sh = rem.deg - b->deg;
        fp2_t coef;
        if (is_monic) coef = rem.c[rem.deg];
        else fp2_mul(&coef, &rem.c[rem.deg], &inv_lb);
        q.c[sh] = coef;
        for (int i = 0; i < b->deg; i++) {
            fp2_t pr;
            fp2_mul(&pr, &coef, &b->c[i]);
            fp2_sub(&rem.c[sh + i], &rem.c[sh + i], &pr);
        }
        rem.c[rem.deg] = FP2_ZERO;
        rem.deg--;
        poly_trim(&rem);
    }
    poly_trim(&q);
    if (q_out) *q_out = q;
    if (r_out) *r_out = rem;
}

static void poly_xgcd(poly_t *g_out, poly_t *s_out, poly_t *t_out,
                      const poly_t *a_in, const poly_t *b_in) {
    poly_t a = *a_in, b = *b_in;
    poly_t s0, s1, t0, t1;
    s0.deg = 0; s0.c[0] = FP2_ONE;
    s1.deg = -1;
    t0.deg = -1;
    t1.deg = 0; t1.c[0] = FP2_ONE;
    while (b.deg >= 0) {
        poly_t q, r, qs, qt, ns, nt;
        poly_divmod(&q, &r, &a, &b);
        a = b; b = r;
        poly_mul(&qs, &q, &s1);
        poly_sub(&ns, &s0, &qs);
        s0 = s1; s1 = ns;
        poly_mul(&qt, &q, &t1);
        poly_sub(&nt, &t0, &qt);
        t0 = t1; t1 = nt;
    }
    if (a.deg >= 0 && !fp2_eq(&a.c[a.deg], &FP2_ONE)) {
        fp2_t inv_la;
        fp2_inv(&inv_la, &a.c[a.deg]);
        poly_scale(&a, &a, &inv_la);
        poly_scale(&s0, &s0, &inv_la);
        poly_scale(&t0, &t0, &inv_la);
    }
    if (g_out) *g_out = a;
    if (s_out) *s_out = s0;
    if (t_out) *t_out = t0;
}

static void cantor_reduce(div2_t *out, const poly_t *f, const poly_t *u_in, const poly_t *v_in) {
    poly_t u, v;
    poly_monic(&u, u_in);
    poly_divmod(NULL, &v, v_in, &u);
    while (u.deg > 2) {
        poly_t v2, num, u_new, nv;
        poly_mul(&v2, &v, &v);
        poly_sub(&num, f, &v2);
        poly_divmod(&u_new, NULL, &num, &u);
        poly_monic(&u, &u_new);
        nv.deg = v.deg;
        for (int i = 0; i <= v.deg; i++) fp2_neg(&nv.c[i], &v.c[i]);
        poly_divmod(NULL, &v, &nv, &u);
    }
    out->u = u;
    out->v = v;
}

/* Specialized fast genus-2 Cantor doubling on sextic y^2 = f(x) (generic deg(u)==2, gcd(u,2v)==1):
 * Uses explicit 2x2 modular inversion of 2v mod u (1 inv instead of xgcd!) + Cantor reduction. */
static void cantor_double(div2_t *out, const poly_t *f, const div2_t *D) {
    if (D->u.deg == 2 && D->v.deg >= 0) {
        /* Try fast generic doubling path: invert 2*v = w1*x + w0 mod u = x^2 + u1*x + u0!
         * Note (w1*x + w0) * (-w1*x + (w0 - w1*u1)) = w0^2 - w0*w1*u1 + w1^2*u0 (mod u)!! */
        fp2_t u0 = D->u.c[0], u1 = D->u.c[1];
        fp2_t v0 = (D->v.deg >= 0) ? D->v.c[0] : FP2_ZERO;
        fp2_t v1 = (D->v.deg >= 1) ? D->v.c[1] : FP2_ZERO;
        fp2_t w0, w1, w0s, w1s, w01, t1, t2, r_res;
        fp2_add(&w0, &v0, &v0);
        fp2_add(&w1, &v1, &v1);
        fp2_sqr(&w0s, &w0);
        fp2_sqr(&w1s, &w1);
        fp2_mul(&w01, &w0, &w1);
        fp2_mul(&t1, &w01, &u1);
        fp2_mul(&t2, &w1s, &u0);
        fp2_sub(&r_res, &w0s, &t1);
        fp2_add(&r_res, &r_res, &t2);
        if (!fp2_is_zero(&r_res)) {
            /* Exact generic doubling:
             *   k = (f - v^2) / u  (deg 4)
             *   s = k * (2*v)^{-1} mod u  (deg <= 1)
             *   u' = u^2 (deg 4),  v' = v + s * u (deg <= 3) -> 1 Cantor reduction step! */
            fp2_t inv_r, inv0, inv1, wu;
            fp2_inv(&inv_r, &r_res);
            fp2_mul(&wu, &w1, &u1);
            fp2_sub(&inv0, &w0, &wu);
            fp2_mul(&inv0, &inv0, &inv_r);
            fp2_neg(&inv1, &w1);
            fp2_mul(&inv1, &inv1, &inv_r);

            poly_t v2, fv2, k_poly, k_mod, inv_2v, s_prod, s_poly;
            poly_mul(&v2, &D->v, &D->v);
            poly_sub(&fv2, f, &v2);
            poly_divmod(&k_poly, NULL, &fv2, &D->u);
            poly_divmod(NULL, &k_mod, &k_poly, &D->u);
            inv_2v.deg = 1; inv_2v.c[0] = inv0; inv_2v.c[1] = inv1;
            poly_trim(&inv_2v);
            poly_mul(&s_prod, &k_mod, &inv_2v);
            poly_divmod(NULL, &s_poly, &s_prod, &D->u);

            poly_t u4, su, v_new;
            poly_mul(&u4, &D->u, &D->u);
            poly_mul(&su, &s_poly, &D->u);
            poly_add(&v_new, &D->v, &su);
            cantor_reduce(out, f, &u4, &v_new);
            return;
        }
    }
    /* Fallback general Cantor composition (for rare non-generic cases like 2-torsion) */
    poly_t two_v, d, c1, c2, u2, u_comp, v2, v2f, t1, t2, term, v_comp;
    poly_add(&two_v, &D->v, &D->v);
    poly_xgcd(&d, &c1, &c2, &D->u, &two_v);
    poly_mul(&u2, &D->u, &D->u);
    poly_t d2;
    poly_mul(&d2, &d, &d);
    poly_divmod(&u_comp, NULL, &u2, &d2);
    poly_mul(&t1, &c1, &D->u);
    poly_mul(&t1, &t1, &D->v);
    poly_mul(&v2, &D->v, &D->v);
    poly_add(&v2f, &v2, f);
    poly_mul(&t2, &c2, &v2f);
    poly_add(&term, &t1, &t2);
    poly_divmod(&v_comp, NULL, &term, &d);
    cantor_reduce(out, f, &u_comp, &v_comp);
}

static void jac_quad(poly_t *H, const fp2_t p[3], const fp2_t q[3]) {
    fp2_t a, b;
    fp2_mul(&a, &p[1], &q[0]); fp2_mul(&b, &p[0], &q[1]); fp2_sub(&H->c[0], &a, &b);
    fp2_mul(&a, &p[2], &q[0]); fp2_mul(&b, &p[0], &q[2]); fp2_sub(&a, &a, &b);
    fp2_add(&H->c[1], &a, &a);
    fp2_mul(&a, &p[2], &q[1]); fp2_mul(&b, &p[1], &q[2]); fp2_sub(&H->c[2], &a, &b);
    H->deg = 2;
    poly_trim(H);
}

static void j_from_3roots(fp2_t *j_out, const fp2_t *r1, const fp2_t *r2, const fp2_t *r3) {
    fp2_t num, den, inv_den, lam, lam2, t, t3, lm1, lm12, d2, inv_d2, c256;
    fp2_sub(&num, r3, r1);
    fp2_sub(&den, r2, r1);
    fp2_inv(&inv_den, &den);
    fp2_mul(&lam, &num, &inv_den);
    fp2_sqr(&lam2, &lam);
    fp2_sub(&t, &lam2, &lam);
    fp2_add(&t, &t, &FP2_ONE);
    fp2_sqr(&t3, &t);
    fp2_mul(&t3, &t3, &t);
    fp2_sub(&lm1, &lam, &FP2_ONE);
    fp2_sqr(&lm12, &lm1);
    fp2_mul(&d2, &lam2, &lm12);
    fp2_inv(&inv_d2, &d2);
    fp2_from_u64(&c256, 256);
    fp2_mul(&t3, &t3, &c256);
    fp2_mul(j_out, &t3, &inv_d2);
}

typedef struct {
    poly_t G1, G2, H1, H2, H3, f_new;
} rich_iso_t;

/* Compute Richelot codomain (returns 1 if generic, 0 if split and writes j1, j2!) */
static int richelot_codomain(rich_iso_t *iso, fp2_t *j1_split, fp2_t *j2_split,
                             const poly_t *f, const div2_t *T1, const div2_t *T2) {
    poly_t G12, G3;
    poly_mul(&G12, &T1->u, &T2->u);
    poly_divmod(&G3, NULL, f, &G12);
    fp2_t g1[3], g2[3], g3[3];
    for (int i = 0; i < 3; i++) {
        g1[i] = (i <= T1->u.deg) ? T1->u.c[i] : FP2_ZERO;
        g2[i] = (i <= T2->u.deg) ? T2->u.c[i] : FP2_ZERO;
        g3[i] = (i <= G3.deg)    ? G3.c[i]    : FP2_ZERO;
    }
    fp2_t m0, m1, m2, t1, t2, delta;
    fp2_mul(&t1, &g2[1], &g3[2]); fp2_mul(&t2, &g2[2], &g3[1]); fp2_sub(&m0, &t1, &t2);
    fp2_mul(&t1, &g2[0], &g3[2]); fp2_mul(&t2, &g2[2], &g3[0]); fp2_sub(&m1, &t1, &t2);
    fp2_mul(&t1, &g2[0], &g3[1]); fp2_mul(&t2, &g2[1], &g3[0]); fp2_sub(&m2, &t1, &t2);
    fp2_mul(&t1, &g1[0], &m0);
    fp2_mul(&t2, &g1[1], &m1);
    fp2_sub(&delta, &t1, &t2);
    fp2_mul(&t1, &g1[2], &m2);
    fp2_add(&delta, &delta, &t1);

    if (fp2_is_zero(&delta)) {
        /* Splitting! */
        poly_t J12;
        jac_quad(&J12, g1, g2);
        fp2_t alphas[3], inv_alphas[3];
        const fp2_t *gs[3] = {g1, g2, g3};
        if (J12.deg < 2) {
            fp2_t inv_c1, r0, r02;
            fp2_inv(&inv_c1, &J12.c[1]);
            fp2_neg(&r0, &J12.c[0]);
            fp2_mul(&r0, &r0, &inv_c1);
            fp2_sqr(&r02, &r0);
            for (int k = 0; k < 3; k++) {
                fp2_t bk, t, inv_ak;
                fp2_mul(&t, &gs[k][1], &r0);
                fp2_add(&bk, &gs[k][0], &t);
                fp2_mul(&t, &gs[k][2], &r02);
                fp2_add(&bk, &bk, &t);
                fp2_neg(&bk, &bk);
                fp2_inv(&inv_ak, &gs[k][2]);
                fp2_mul(&alphas[k], &bk, &inv_ak);
                fp2_inv(&inv_alphas[k], &alphas[k]);
            }
        } else {
            fp2_t b2, four_ac, disc, sd, two_c, inv_2c, nb, r, s, r2, s2;
            fp2_sqr(&b2, &J12.c[1]);
            fp2_mul(&four_ac, &J12.c[2], &J12.c[0]);
            fp2_add(&four_ac, &four_ac, &four_ac);
            fp2_add(&four_ac, &four_ac, &four_ac);
            fp2_sub(&disc, &b2, &four_ac);
            fp2_sqrt(&sd, &disc);
            fp2_add(&two_c, &J12.c[2], &J12.c[2]);
            fp2_inv(&inv_2c, &two_c);
            fp2_neg(&nb, &J12.c[1]);
            fp2_add(&r, &nb, &sd); fp2_mul(&r, &r, &inv_2c);
            fp2_sub(&s, &nb, &sd); fp2_mul(&s, &s, &inv_2c);
            fp2_sqr(&r2, &r);
            fp2_sqr(&s2, &s);
            for (int k = 0; k < 3; k++) {
                fp2_t ak, bk, t, inv_ak;
                fp2_mul(&t, &gs[k][1], &r); fp2_add(&ak, &gs[k][0], &t);
                fp2_mul(&t, &gs[k][2], &r2); fp2_add(&ak, &ak, &t);
                fp2_mul(&t, &gs[k][1], &s); fp2_add(&bk, &gs[k][0], &t);
                fp2_mul(&t, &gs[k][2], &s2); fp2_add(&bk, &bk, &t);
                fp2_neg(&bk, &bk);
                fp2_inv(&inv_ak, &ak);
                fp2_mul(&alphas[k], &bk, &inv_ak);
                fp2_inv(&inv_alphas[k], &alphas[k]);
            }
        }
        j_from_3roots(j1_split, &alphas[0], &alphas[1], &alphas[2]);
        j_from_3roots(j2_split, &inv_alphas[0], &inv_alphas[1], &inv_alphas[2]);
        return 0;
    }

    iso->G1 = T1->u;
    iso->G2 = T2->u;
    jac_quad(&iso->H1, g2, g3);
    jac_quad(&iso->H2, g3, g1);
    jac_quad(&iso->H3, g1, g2);
    poly_t H12, H123;
    poly_mul(&H12, &iso->H1, &iso->H2);
    poly_mul(&H123, &H12, &iso->H3);
    fp2_t inv_d;
    fp2_inv(&inv_d, &delta);
    poly_scale(&iso->f_new, &H123, &inv_d);
    return 1;
}

static void richelot_eval(div2_t *out, const rich_iso_t *iso, const div2_t *D) {
    poly_t r1, r2;
    poly_divmod(NULL, &r1, &iso->G1, &D->u);
    poly_divmod(NULL, &r2, &iso->G2, &D->u);
    fp2_t a0 = (r1.deg >= 0) ? r1.c[0] : FP2_ZERO;
    fp2_t a1 = (r1.deg >= 1) ? r1.c[1] : FP2_ZERO;
    fp2_t b0 = (r2.deg >= 0) ? r2.c[0] : FP2_ZERO;
    fp2_t b1 = (r2.deg >= 1) ? r2.c[1] : FP2_ZERO;
    fp2_t u0 = D->u.c[0], u1 = D->u.c[1];
    fp2_t v0 = (D->v.deg >= 0) ? D->v.c[0] : FP2_ZERO;
    fp2_t v1 = (D->v.deg >= 1) ? D->v.c[1] : FP2_ZERO;

    poly_t s1, s2, P1, P0;
    poly_scale(&s1, &iso->H1, &a1); poly_scale(&s2, &iso->H2, &b1); poly_add(&P1, &s1, &s2);
    poly_scale(&s1, &iso->H1, &a0); poly_scale(&s2, &iso->H2, &b0); poly_add(&P0, &s1, &s2);

    poly_t P02, P01, P12, tA, tB, U4_raw, U4;
    poly_mul(&P02, &P0, &P0);
    poly_mul(&P01, &P0, &P1);
    poly_mul(&P12, &P1, &P1);
    poly_scale(&tA, &P01, &u1);
    poly_scale(&tB, &P12, &u0);
    poly_sub(&U4_raw, &P02, &tA);
    poly_add(&U4_raw, &U4_raw, &tB);
    poly_monic(&U4, &U4_raw);

    /* lhs = (v0*P1 - v1*P0) * P1 mod U4 */
    poly_t v0P1, v1P0, diff_v, lhs_raw, lhs;
    poly_scale(&v0P1, &P1, &v0);
    poly_scale(&v1P0, &P0, &v1);
    poly_sub(&diff_v, &v0P1, &v1P0);
    poly_mul(&lhs_raw, &diff_v, &P1);
    poly_divmod(NULL, &lhs, &lhs_raw, &U4);

    /* rhs = -(a0*b1 - a1*b0) * H1 * H2 * (P0 + x*P1) mod U4 */
    fp2_t det_ab, ab1, ab2;
    fp2_mul(&ab1, &a0, &b1);
    fp2_mul(&ab2, &a1, &b0);
    fp2_sub(&det_ab, &ab2, &ab1); /* -(a0*b1 - a1*b0) */

    poly_t xP1, P0_xP1, H12, H12_m, rhs_raw, rhs;
    xP1.deg = P1.deg + 1;
    xP1.c[0] = FP2_ZERO;
    for (int i = 0; i <= P1.deg; i++) xP1.c[i + 1] = P1.c[i];
    poly_add(&P0_xP1, &P0, &xP1);
    poly_mul(&H12, &iso->H1, &iso->H2);
    poly_divmod(NULL, &H12_m, &H12, &U4);
    poly_mul(&rhs_raw, &H12_m, &P0_xP1);
    poly_scale(&rhs_raw, &rhs_raw, &det_ab);
    poly_divmod(NULL, &rhs, &rhs_raw, &U4);

    poly_t g_cd, inv_lhs, V3_raw, V3;
    poly_xgcd(&g_cd, &inv_lhs, NULL, &lhs, &U4);
    poly_mul(&V3_raw, &rhs, &inv_lhs);
    poly_divmod(NULL, &V3, &V3_raw, &U4);
    cantor_reduce(out, &iso->f_new, &U4, &V3);
}

typedef struct {
    int rem;
    div2_t Q1;
    div2_t Q2;
} rich_frame_t;

static int run_richelot_steps_2_to_128(fp2_t *j1_out, fp2_t *j2_out) {
    poly_t f;
    f.deg = 6;
    for (int i = 0; i < 7; i++) f.c[i] = TV_RICH_F1[i];
    div2_t D1, D2;
    D1.u.deg = 2; D1.u.c[0] = TV_RICH_D1_U[0]; D1.u.c[1] = TV_RICH_D1_U[1]; D1.u.c[2] = FP2_ONE;
    D1.v.deg = 1; D1.v.c[0] = TV_RICH_D1_V[0]; D1.v.c[1] = TV_RICH_D1_V[1]; poly_trim(&D1.v);
    D2.u.deg = 2; D2.u.c[0] = TV_RICH_D2_U[0]; D2.u.c[1] = TV_RICH_D2_U[1]; D2.u.c[2] = FP2_ONE;
    D2.v.deg = 1; D2.v.c[0] = TV_RICH_D2_V[0]; D2.v.c[1] = TV_RICH_D2_V[1]; poly_trim(&D2.v);

    rich_frame_t stack[16];
    int sp = 0;
    stack[sp].rem = 126;
    stack[sp].Q1 = D1;
    stack[sp].Q2 = D2;
    sp++;

    for (int step = 2; step <= 128; step++) {
        while (stack[sp - 1].rem > 0) {
            int rem = stack[sp - 1].rem;
            div2_t Q1 = stack[sp - 1].Q1;
            div2_t Q2 = stack[sp - 1].Q2;
            int half = (rem > 1) ? (rem / 2) : 1;
            for (int d = 0; d < half; d++) {
                cantor_double(&Q1, &f, &Q1);
                cantor_double(&Q2, &f, &Q2);
            }
            stack[sp].rem = rem - half;
            stack[sp].Q1 = Q1;
            stack[sp].Q2 = Q2;
            sp++;
        }
        sp--;
        div2_t T1 = stack[sp].Q1;
        div2_t T2 = stack[sp].Q2;

        rich_iso_t iso;
        int is_gen = richelot_codomain(&iso, j1_out, j2_out, &f, &T1, &T2);
        if (step < 128) {
            if (!is_gen) return 0;
            for (int k = 0; k < sp; k++) {
                stack[k].rem -= 1;
                richelot_eval(&stack[k].Q1, &iso, &stack[k].Q1);
                richelot_eval(&stack[k].Q2, &iso, &stack[k].Q2);
            }
            f = iso.f_new;
        } else {
            return (is_gen == 0);
        }
    }
    return 0;
}

/* ========================================================================== */
/* 5. ENGINE C: Elliptic-K3 / Shioda-Inose 2-Isogeny Variants                 */
/* ========================================================================== */

/* (C1) K3 Fiberwise van Geemen-Sarti / Shioda-Inose 2-isogeny on Kummer line (X : Z)
 *      E_s: Y^2 = X*(X^2 + A(s)*X + B(s)) -> E_s': A' = -2A, B' = A^2 - 4B
 *      Codomain (fixed fiber): 0 M + 1 S + 5 a + 0 I
 *      Point eval (X : Z) -> (X^2 + A*X*Z + B*Z^2 : X*Z): 3 M + 2 S + 2 a + 0 I */
static inline void k3_vgs_codomain(fp2_t *Ap, fp2_t *Bp, const fp2_t *A, const fp2_t *B) {
    fp2_t A2, B2, B4;
    fp2_add(Ap, A, A);
    fp2_neg(Ap, Ap);
    fp2_sqr(&A2, A);
    fp2_add(&B2, B, B);
    fp2_add(&B4, &B2, &B2);
    fp2_sub(Bp, &A2, &B4);
}

static inline void k3_vgs_eval_xz(fp2_t *Xp, fp2_t *Zp,
                                  const fp2_t *X, const fp2_t *Z,
                                  const fp2_t *A, const fp2_t *B) {
    fp2_t X2, Z2, XZ, AXZ, BZ2;
    fp2_sqr(&X2, X);
    fp2_sqr(&Z2, Z);
    fp2_mul(&XZ, X, Z);
    fp2_mul(&AXZ, A, &XZ);
    fp2_mul(&BZ2, B, &Z2);
    fp2_add(&X2, &X2, &AXZ);
    fp2_add(Xp, &X2, &BZ2);
    *Zp = XZ;
}

/* (C2) K3 Fiberwise van Geemen-Sarti / Shioda-Inose 2-isogeny on Projective Weierstrass (X:Y:Z)
 *      X' = X*(X^2 + A*X*Z + B*Z^2), Y' = Y*(X^2 - B*Z^2), Z' = X^2*Z: 6 M + 2 S + 3 a + 0 I */
static inline void k3_vgs_eval_xyz(fp2_t *Xp, fp2_t *Yp, fp2_t *Zp,
                                   const fp2_t *X, const fp2_t *Y, const fp2_t *Z,
                                   const fp2_t *A, const fp2_t *B) {
    fp2_t X2, Z2, XZ, AXZ, BZ2, t1, t2;
    fp2_sqr(&X2, X);
    fp2_sqr(&Z2, Z);
    fp2_mul(&XZ, X, Z);
    fp2_mul(&AXZ, A, &XZ);
    fp2_mul(&BZ2, B, &Z2);
    fp2_add(&t1, &X2, &AXZ);
    fp2_add(&t1, &t1, &BZ2);
    fp2_mul(Xp, X, &t1);
    fp2_sub(&t2, &X2, &BZ2);
    fp2_mul(Yp, Y, &t2);
    fp2_mul(Zp, &X2, Z);
}

/* (C3) Kuwata Kummer-pencil K3 split (2,2)-isogeny (s, x2) -> (s', x2') where s = x1/x2
 *      on E_1 x E_2 (Montgomery curves B=1, projective (S_n:S_d) and (X2:Z2), precomputed A_m2 = A - 2):
 *      2 Montgomery 2-isogenies (2*(2M+1S+2a) = 4M+2S+4a) + 4 M ratio coupling = 8 M + 2 S + 4 a + 0 I */
static inline void k3_kuwata_split22_eval(fp2_t *Sn_p, fp2_t *Sd_p, fp2_t *X2_p, fp2_t *Z2_p,
                                          const fp2_t *Sn, const fp2_t *Sd,
                                          const fp2_t *X2, const fp2_t *Z2,
                                          const fp2_t *A1_m2, const fp2_t *A2_m2) {
    /* Reconstruct X1 = Sn*X2, Z1 = Sd*Z2 (2 M), run two 1D Montgomery 2-isogenies, form ratio (2 M) */
    fp2_t X1, Z1, X1p, Z1p, X2p, Z2p;
    fp2_mul(&X1, Sn, X2);
    fp2_mul(&Z1, Sd, Z2);
    /* 1D Montgomery 2-isogeny at (0,0): X' = X^2 + A*X*Z + Z^2 = (X+Z)^2 + (A-2)*X*Z, Z' = X*Z (2 M + 1 S + 2 a) */
    fp2_t t0, t1, xz1, xz2;
    fp2_add(&t0, &X1, &Z1); fp2_sqr(&t0, &t0);
    fp2_mul(&xz1, &X1, &Z1);
    fp2_mul(&t1, A1_m2, &xz1);
    fp2_add(&X1p, &t0, &t1);
    Z1p = xz1;

    fp2_add(&t0, X2, Z2); fp2_sqr(&t0, &t0);
    fp2_mul(&xz2, X2, Z2);
    fp2_mul(&t1, A2_m2, &xz2);
    fp2_add(&X2p, &t0, &t1);
    Z2p = xz2;

    /* Form new pencil ratio s' = X1p/Z1p / (X2p/Z2p) = (X1p*Z2p) / (Z1p*X2p) */
    fp2_mul(Sn_p, &X1p, &Z2p);
    fp2_mul(Sd_p, &Z1p, &X2p);
    *X2_p = X2p;
    *Z2_p = Z2p;
}

/* (C4) K3 Elliptic-Pencil 2-Neighbor / Hermite Quartic Covariant Evaluation:
 *      Evaluates the explicit deg-4 Hermite covariant map phi_4 from a quartic K3 fiber
 *      Y^2 = a4*x^4 + a3*x^3 + a2*x^2 + a1*x + a0 to its Jacobian E_s (exact Objective 1 map!):
 *      H(x) = 3*(f')^2 - 4*f*f'', G(x) = f'*H - H'*f, X_0 = 3*H/(4*f), Y_0 = 9*G/(8*Y^3).
 *      Optimized with exact fp2_add chains for all small integer constants (no small-constant fp2_mul):
 *      exact cost 16 M + 2 S + 40 a + 0 I (52 F_p Muls), BEFORE computing any 2-torsion section! */
static void k3_hermite_2neighbor_eval(fp2_t *X0_n, fp2_t *X0_d, fp2_t *Y0_n, fp2_t *Y0_d,
                                      const fp2_t f_c[5], const fp2_t *x, const fp2_t *y) {
    /* Small-constant multiples via fp2_add chains only (9 a) */
    fp2_t a4_2, a4_4, a4_12, a4_24, a3_2, a3_3, a3_6, a2_2;
    fp2_add(&a4_2, &f_c[4], &f_c[4]);
    fp2_add(&a4_4, &a4_2, &a4_2);
    fp2_add(&a4_12, &a4_4, &a4_4);
    fp2_add(&a4_12, &a4_12, &a4_4);
    fp2_add(&a4_24, &a4_12, &a4_12);
    fp2_add(&a3_2, &f_c[3], &f_c[3]);
    fp2_add(&a3_3, &a3_2, &f_c[3]);
    fp2_add(&a3_6, &a3_3, &a3_3);
    fp2_add(&a2_2, &f_c[2], &f_c[2]);

    /* f = (((a4*x + a3)*x + a2)*x + a1)*x + a0 (4 M + 4 a) */
    fp2_t fv, df, d2f, d3f, t;
    fp2_mul(&fv, &f_c[4], x); fp2_add(&fv, &fv, &f_c[3]);
    fp2_mul(&fv, &fv, x);     fp2_add(&fv, &fv, &f_c[2]);
    fp2_mul(&fv, &fv, x);     fp2_add(&fv, &fv, &f_c[1]);
    fp2_mul(&fv, &fv, x);     fp2_add(&fv, &fv, &f_c[0]);

    /* f' = 4*a4*x^3 + 3*a3*x^2 + 2*a2*x + a1 (3 M + 3 a) */
    fp2_mul(&df, &a4_4, x); fp2_add(&df, &df, &a3_3);
    fp2_mul(&df, &df, x);   fp2_add(&df, &df, &a2_2);
    fp2_mul(&df, &df, x);   fp2_add(&df, &df, &f_c[1]);

    /* f'' = 12*a4*x^2 + 6*a3*x + 2*a2 (2 M + 2 a) */
    fp2_mul(&d2f, &a4_12, x); fp2_add(&d2f, &d2f, &a3_6);
    fp2_mul(&d2f, &d2f, x);   fp2_add(&d2f, &d2f, &a2_2);

    /* f''' = 24*a4*x + 6*a3 (1 M + 1 a) */
    fp2_mul(&d3f, &a4_24, x);
    fp2_add(&d3f, &d3f, &a3_6);

    /* H = 3*(f')^2 - 4*f*f'' (1 M + 1 S + 5 a) */
    fp2_t df2, df2_3, ff2, ff2_4, H, Hp, G, G3, y2, y3;
    fp2_sqr(&df2, &df);
    fp2_add(&df2_3, &df2, &df2);
    fp2_add(&df2_3, &df2_3, &df2);
    fp2_mul(&ff2, &fv, &d2f);
    fp2_add(&ff2_4, &ff2, &ff2);
    fp2_add(&ff2_4, &ff2_4, &ff2_4);
    fp2_sub(&H, &df2_3, &ff2_4);

    /* H' = 2*f'*f'' - 4*f*f''' (2 M + 4 a) */
    fp2_mul(&Hp, &df, &d2f);
    fp2_add(&Hp, &Hp, &Hp);
    fp2_mul(&t, &fv, &d3f);
    fp2_add(&t, &t, &t);
    fp2_add(&t, &t, &t);
    fp2_sub(&Hp, &Hp, &t);

    /* G = f'*H - H'*f (2 M + 1 a) */
    fp2_mul(&G, &df, &H);
    fp2_mul(&t, &Hp, &fv);
    fp2_sub(&G, &G, &t);

    /* X0 = 3*H / (4*f), Y0 = 9*G / (8*y^3) (1 M + 1 S + 11 a) */
    fp2_add(&t, &H, &H);
    fp2_add(X0_n, &t, &H);
    fp2_add(&t, &fv, &fv);
    fp2_add(X0_d, &t, &t);
    fp2_add(&t, &G, &G);
    fp2_add(&G3, &t, &G);
    fp2_add(&t, &G3, &G3);
    fp2_add(Y0_n, &t, &G3);
    fp2_sqr(&y2, y);
    fp2_mul(&y3, &y2, y);
    fp2_add(&t, &y3, &y3);
    fp2_add(&t, &t, &t);
    fp2_add(Y0_d, &t, &t);
}

/* ========================================================================== */
/* 6. Verification, Op-Count Reporting & Portable Timing Benchmarks           */
/* ========================================================================== */
#if !COUNT_OPS
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* Portable compiler barrier preventing loop hoisting of inputs and DCE of outputs */
static inline void bench_barrier_ptr(void *p) {
#if defined(__GNUC__) || defined(__clang__)
    __asm__ volatile("" : "+r"(p) :: "memory");
#else
    volatile void *vp = p;
    (void)vp;
#endif
}
#endif

static volatile uint64_t g_sink = 0;

int main(void) {
    fp2_t j_1728;
    fp2_from_u64(&j_1728, 1728);

    printf("==========================================================================\n");
    printf("252-BIT SQIsign2D ISOGENY VERIFICATION & BENCHMARK\n");
    printf("Prime: p = 2^142 * 3^69 - 1 (252 bits, 4-limb CIOS Montgomery, COUNT_OPS=%d)\n", COUNT_OPS);
    printf("==========================================================================\n");

    /* 1. Verify Engine B (DMPR Level-2 Theta, Steps 2..128) */
    fp2_t j1_b, j2_b;
    OP_RESET();
    int ok_b = run_dmpr_steps_2_to_128(&j1_b, &j2_b);
#if COUNT_OPS
    op_counts_t ops_dmpr_chain = g_ops;
#endif
    int match_b = ok_b && ((fp2_eq(&j1_b, &j_1728) && fp2_eq(&j2_b, &TV_J_E3)) ||
                           (fp2_eq(&j2_b, &j_1728) && fp2_eq(&j1_b, &TV_J_E3)));
    if (!match_b) {
        fprintf(stderr, "FAIL: DMPR Level-2 Theta 128-step chain mismatch!\n");
        return 1;
    }
    printf("[VERIFY OK] Engine B (DMPR Level-2 Theta, 128-step Kani diamond): EXACT {1728, j(E_3)} match!\n");

    /* 2. Verify Engine A (Classical Richelot, Steps 2..128) */
    fp2_t j1_a, j2_a;
    OP_RESET();
    int ok_a = run_richelot_steps_2_to_128(&j1_a, &j2_a);
#if COUNT_OPS
    op_counts_t ops_rich_chain = g_ops;
#endif
    int match_a = ok_a && ((fp2_eq(&j1_a, &j_1728) && fp2_eq(&j2_a, &TV_J_E3)) ||
                           (fp2_eq(&j2_a, &j_1728) && fp2_eq(&j1_a, &TV_J_E3)));
    if (!match_a) {
        fprintf(stderr, "FAIL: Classical Richelot 128-step chain mismatch!\n");
        return 1;
    }
    printf("[VERIFY OK] Engine A (Classical Richelot, 128-step Kani diamond): EXACT {1728, j(E_3)} match!\n");

    /* 3. Verify Engine C (Elliptic-K3 / Shioda-Inose 2-isogeny) */
    fp2_t Ap_k3, Bp_k3, Xk_p, Zk_p, Xw_p, Yw_p, Zw_p, chk1, chk2;
    k3_vgs_codomain(&Ap_k3, &Bp_k3, &TV_K3_AS, &TV_K3_BS);
    k3_vgs_eval_xz(&Xk_p, &Zk_p, &TV_K3_X0, &FP2_ONE, &TV_K3_AS, &TV_K3_BS);
    fp2_mul(&chk1, &TV_K3_XP, &Zk_p);
    if (!fp2_eq(&Xk_p, &chk1)) {
        fprintf(stderr, "FAIL: K3 Kummer-line (X:Z) 2-isogeny mismatch!\n");
        return 1;
    }
    k3_vgs_eval_xyz(&Xw_p, &Yw_p, &Zw_p, &TV_K3_X0, &TV_K3_Y0, &FP2_ONE, &TV_K3_AS, &TV_K3_BS);
    fp2_mul(&chk1, &TV_K3_XP, &Zw_p);
    fp2_mul(&chk2, &TV_K3_YP, &Zw_p);
    if (!fp2_eq(&Xw_p, &chk1) || !fp2_eq(&Yw_p, &chk2)) {
        fprintf(stderr, "FAIL: K3 Weierstrass (X:Y:Z) 2-isogeny mismatch!\n");
        return 1;
    }
    printf("[VERIFY OK] Engine C1/C2 (K3 / Shioda-Inose van Geemen-Sarti 2-isogeny): EXACT match on (X:Z) & (X:Y:Z)!\n");

    /* 3b. Verify Engine C3 (Kuwata Kummer-pencil split (2,2)-isogeny on E_0 x E_2) */
    fp2_t fp2_two, A1_m2, A2_m2;
    fp2_add(&fp2_two, &FP2_ONE, &FP2_ONE);
    fp2_sub(&A1_m2, &FP2_ZERO, &fp2_two); /* E_0 has A_1 = 0 => A_1 - 2 = -2 */
    fp2_sub(&A2_m2, &TV_A2, &fp2_two);    /* E_2 has A_2 = TV_A2 => A_2 - 2 */
    fp2_t kuw_Sn_p, kuw_Sd_p, kuw_X2_p, kuw_Z2_p, ref_X1p, ref_Z1p, ref_X2p, ref_Z2p, lhs_k, rhs_k;
    k3_kuwata_split22_eval(&kuw_Sn_p, &kuw_Sd_p, &kuw_X2_p, &kuw_Z2_p,
                           &TV_P1_X, &TV_P2_X, &TV_P2_X, &FP2_ONE, &A1_m2, &A2_m2);
    k3_vgs_eval_xz(&ref_X1p, &ref_Z1p, &TV_P1_X, &FP2_ONE, &FP2_ZERO, &FP2_ONE);
    k3_vgs_eval_xz(&ref_X2p, &ref_Z2p, &TV_P2_X, &FP2_ONE, &TV_A2, &FP2_ONE);
    fp2_mul(&lhs_k, &kuw_X2_p, &ref_Z2p);
    fp2_mul(&rhs_k, &kuw_Z2_p, &ref_X2p);
    fp2_t k_r1, k_r2, k_s_lhs, k_s_rhs;
    fp2_mul(&k_r1, &ref_Z1p, &ref_X2p);
    fp2_mul(&k_r2, &ref_X1p, &ref_Z2p);
    fp2_mul(&k_s_lhs, &kuw_Sn_p, &k_r1);
    fp2_mul(&k_s_rhs, &kuw_Sd_p, &k_r2);
    if (fp2_is_zero(&kuw_Sn_p) || fp2_is_zero(&kuw_Sd_p) ||
        fp2_is_zero(&kuw_X2_p) || fp2_is_zero(&kuw_Z2_p) ||
        !fp2_eq(&lhs_k, &rhs_k) || !fp2_eq(&k_s_lhs, &k_s_rhs)) {
        fprintf(stderr, "FAIL: K3 Kuwata-pencil split (2,2)-isogeny mismatch!\n");
        return 1;
    }
    printf("[VERIFY OK] Engine C3 (K3 Kuwata Kummer-pencil split (2,2)-isogeny): EXACT match for (s', x2') on E_0 x E_2!\n");

    /* 3c. Verify Engine C4 (K3 2-Neighbor Hermite deg-4 covariant map) on genuine 252-bit quartic y^2 = f4_k3(x) */
    fp2_t f4_k3[5];
    f4_k3[4] = TV_K3_AS;
    f4_k3[3] = TV_K3_BS;
    f4_k3[2] = TV_A2;
    f4_k3[1] = TV_P1_X;
    {
        /* Choose f4_k3[0] so (TV_K3_X0, TV_K3_Y0) lies identically on y^2 = f4_k3(x) */
        fp2_t poly_hi, y0_sq;
        fp2_mul(&poly_hi, &f4_k3[4], &TV_K3_X0); fp2_add(&poly_hi, &poly_hi, &f4_k3[3]);
        fp2_mul(&poly_hi, &poly_hi, &TV_K3_X0);  fp2_add(&poly_hi, &poly_hi, &f4_k3[2]);
        fp2_mul(&poly_hi, &poly_hi, &TV_K3_X0);  fp2_add(&poly_hi, &poly_hi, &f4_k3[1]);
        fp2_mul(&poly_hi, &poly_hi, &TV_K3_X0);
        fp2_sqr(&y0_sq, &TV_K3_Y0);
        fp2_sub(&f4_k3[0], &y0_sq, &poly_hi);
    }
    {
        /* Compute exact quartic invariants I, J and verify Y0^2 = X0^3 - 27*I*X0 - 27*J */
        fp2_t vXn, vXd, vYn, vYd;
        k3_hermite_2neighbor_eval(&vXn, &vXd, &vYn, &vYd, f4_k3, &TV_K3_X0, &TV_K3_Y0);
        fp2_t c2, c3, c9, c12, c27, c72;
        fp2_from_u64(&c2, 2); fp2_from_u64(&c3, 3); fp2_from_u64(&c9, 9);
        fp2_from_u64(&c12, 12); fp2_from_u64(&c27, 27); fp2_from_u64(&c72, 72);
        fp2_t a4a0, a3a1, a2s, a2c, a1s, a3s, I_q, J_q, tmp1, tmp2, tmp3;
        fp2_mul(&a4a0, &f4_k3[4], &f4_k3[0]);
        fp2_mul(&a3a1, &f4_k3[3], &f4_k3[1]);
        fp2_sqr(&a2s, &f4_k3[2]);
        fp2_mul(&a2c, &a2s, &f4_k3[2]);
        fp2_sqr(&a1s, &f4_k3[1]);
        fp2_sqr(&a3s, &f4_k3[3]);
        /* I = 12*a4*a0 - 3*a3*a1 + a2^2 */
        fp2_mul(&tmp1, &c12, &a4a0);
        fp2_mul(&tmp2, &c3, &a3a1);
        fp2_sub(&I_q, &tmp1, &tmp2);
        fp2_add(&I_q, &I_q, &a2s);
        /* J = 72*a4*a2*a0 + 9*a3*a2*a1 - 27*a4*a1^2 - 27*a0*a3^2 - 2*a2^3 */
        fp2_mul(&tmp1, &a4a0, &f4_k3[2]); fp2_mul(&J_q, &c72, &tmp1);
        fp2_mul(&tmp1, &a3a1, &f4_k3[2]); fp2_mul(&tmp2, &c9, &tmp1); fp2_add(&J_q, &J_q, &tmp2);
        fp2_mul(&tmp1, &f4_k3[4], &a1s);  fp2_mul(&tmp2, &c27, &tmp1); fp2_sub(&J_q, &J_q, &tmp2);
        fp2_mul(&tmp1, &f4_k3[0], &a3s);  fp2_mul(&tmp2, &c27, &tmp1); fp2_sub(&J_q, &J_q, &tmp2);
        fp2_mul(&tmp2, &c2, &a2c);        fp2_sub(&J_q, &J_q, &tmp2);
        /* Check vYn^2 * vXd^3 == vYd^2 * (vXn^3 - 27*I*vXn*vXd^2 - 27*J*vXd^3) */
        fp2_t Xn2, Xn3, Xd2, Xd3, Yn2, Yd2, lhs_h, rhs_h, c27I, c27J;
        fp2_sqr(&Xn2, &vXn); fp2_mul(&Xn3, &Xn2, &vXn);
        fp2_sqr(&Xd2, &vXd); fp2_mul(&Xd3, &Xd2, &vXd);
        fp2_sqr(&Yn2, &vYn); fp2_sqr(&Yd2, &vYd);
        fp2_mul(&lhs_h, &Yn2, &Xd3);
        fp2_mul(&c27I, &c27, &I_q);
        fp2_mul(&c27J, &c27, &J_q);
        fp2_mul(&tmp1, &c27I, &vXn); fp2_mul(&tmp1, &tmp1, &Xd2);
        fp2_mul(&tmp3, &c27J, &Xd3);
        fp2_sub(&rhs_h, &Xn3, &tmp1);
        fp2_sub(&rhs_h, &rhs_h, &tmp3);
        fp2_mul(&rhs_h, &rhs_h, &Yd2);
        if (fp2_is_zero(&vXn) || fp2_is_zero(&vXd) ||
            fp2_is_zero(&vYn) || fp2_is_zero(&vYd) ||
            !fp2_eq(&lhs_h, &rhs_h)) {
            fprintf(stderr, "FAIL: K3 Hermite deg-4 covariant syzygy check failed!\n");
            return 1;
        }
    }
    printf("[VERIFY OK] Engine C4 (K3 2-Neighbor Hermite deg-4 covariant): EXACT Y0^2 = X0^3 - 27*I*X0 - 27*J match!\n");

    /* Prepare single-step inputs (authentic Step-2 curve/kernel from the Kani diamond!) */
    theta_pt_t O1, K1_th, K2_th, HS_O1, inv_HS_O1, inv_O1, T1_8_s2, T2_8_s2, O2_s, vinv_s;
    memset(&O1, 0, sizeof(O1));
    memset(&K1_th, 0, sizeof(K1_th));
    memset(&K2_th, 0, sizeof(K2_th));
    for (int i = 0; i < 4; i++) {
        O1.c[i] = TV_DMPR_O1[i];
        K1_th.c[i] = TV_DMPR_K1[i];
        K2_th.c[i] = TV_DMPR_K2[i];
    }
    sq4(&HS_O1, &O1); hadamard(&HS_O1, &HS_O1);
    inv4_proj(&inv_HS_O1, &HS_O1);
    inv4_proj(&inv_O1, &O1);
    T1_8_s2 = K1_th; T2_8_s2 = K2_th;
    for (int d = 0; d < 126; d++) {
        dmpr_double(&T1_8_s2, &T1_8_s2, &inv_HS_O1, &inv_O1);
        dmpr_double(&T2_8_s2, &T2_8_s2, &inv_HS_O1, &inv_O1);
    }
    dmpr_codomain_generic(&O2_s, &vinv_s, &T1_8_s2, &T2_8_s2);
    /* Normalized copies (v[0] == 1) for B2 comparison */
    theta_pt_t inv_HS_norm, inv_O_norm, vinv_norm;
    fp2_t i0;
    fp2_inv(&i0, &inv_HS_O1.c[0]); for (int i = 0; i < 4; i++) fp2_mul(&inv_HS_norm.c[i], &inv_HS_O1.c[i], &i0);
    fp2_inv(&i0, &inv_O1.c[0]);    for (int i = 0; i < 4; i++) fp2_mul(&inv_O_norm.c[i], &inv_O1.c[i], &i0);
    fp2_inv(&i0, &vinv_s.c[0]);    for (int i = 0; i < 4; i++) fp2_mul(&vinv_norm.c[i], &vinv_s.c[i], &i0);

    poly_t f1_r; f1_r.deg = 6;
    for (int i = 0; i < 7; i++) f1_r.c[i] = TV_RICH_F1[i];
    div2_t D1_r, D2_r, T1_r, T2_r;
    D1_r.u.deg = 2; D1_r.u.c[0] = TV_RICH_D1_U[0]; D1_r.u.c[1] = TV_RICH_D1_U[1]; D1_r.u.c[2] = FP2_ONE;
    D1_r.v.deg = 1; D1_r.v.c[0] = TV_RICH_D1_V[0]; D1_r.v.c[1] = TV_RICH_D1_V[1]; poly_trim(&D1_r.v);
    D2_r.u.deg = 2; D2_r.u.c[0] = TV_RICH_D2_U[0]; D2_r.u.c[1] = TV_RICH_D2_U[1]; D2_r.u.c[2] = FP2_ONE;
    D2_r.v.deg = 1; D2_r.v.c[0] = TV_RICH_D2_V[0]; D2_r.v.c[1] = TV_RICH_D2_V[1]; poly_trim(&D2_r.v);
    T1_r = D1_r; T2_r = D2_r;
    for (int d = 0; d < 126; d++) {
        cantor_double(&T1_r, &f1_r, &T1_r);
        cantor_double(&T2_r, &f1_r, &T2_r);
    }
    rich_iso_t iso_s2;
    fp2_t dj1, dj2;
    richelot_codomain(&iso_s2, &dj1, &dj2, &f1_r, &T1_r, &T2_r);

    /* f4_k3[5] already constructed & verified above */

#if COUNT_OPS
    printf("\n--- EXACT F_{p^2} OPERATION COUNTS (M, S, a, I) & F_p MUL EQUIV ---\n");
    printf("%-46s | %6s | %6s | %7s | %4s | %8s\n", "Operation / Algorithm", "M", "S", "a", "I", "F_p Muls");
    printf("-----------------------------------------------+--------+--------+---------+------+---------\n");

    #define MEASURE_OP(name, stmt) do { \
        OP_RESET(); \
        stmt; \
        printf("%-46s | %6llu | %6llu | %7llu | %4llu | %8llu\n", \
               name, (unsigned long long)g_ops.M, (unsigned long long)g_ops.S, \
               (unsigned long long)g_ops.a, (unsigned long long)g_ops.I, \
               (unsigned long long)g_ops.fp_M); \
    } while (0)

    theta_pt_t tmp_th, tmp_O, tmp_v;
    div2_t tmp_d;
    rich_iso_t tmp_iso;
    fp2_t tA, tB, tX, tY, tZ, tS1, tS2, tX2, tZ2;

    MEASURE_OP("DMPR Theta: 1 Doubling (projective)", dmpr_double(&tmp_th, &K1_th, &inv_HS_O1, &inv_O1));
    MEASURE_OP("DMPR Theta: 1 Doubling (normalized)", dmpr_double_norm(&tmp_th, &K1_th, &inv_HS_norm, &inv_O_norm));
    MEASURE_OP("DMPR Theta: 1 Codomain (from 8-torsion)", dmpr_codomain_generic(&tmp_O, &tmp_v, &T1_8_s2, &T2_8_s2));
    theta_pt_t tmp_hso;
    theta_pt_t tmp_ihso;
    MEASURE_OP("DMPR Theta: 1 Doubling-prep (inv_HS + inv_O)", {
        sq4(&tmp_hso, &O2_s); hadamard(&tmp_hso, &tmp_hso);
        inv4_proj(&tmp_ihso, &tmp_hso); inv4_proj(&tmp_th, &O2_s);
    });
    MEASURE_OP("DMPR Theta: 1 Point Eval (projective)", dmpr_eval_generic(&tmp_th, &K1_th, &vinv_s));
    MEASURE_OP("DMPR Theta: 1 Point Eval (normalized)", dmpr_eval_norm(&tmp_th, &K1_th, &vinv_norm));

    MEASURE_OP("Richelot: 1 Cantor Doubling (sextic J(C))", cantor_double(&tmp_d, &f1_r, &D1_r));
    MEASURE_OP("Richelot: 1 Codomain (H1,H2,H3,f_new)", richelot_codomain(&tmp_iso, &dj1, &dj2, &f1_r, &T1_r, &T2_r));
    MEASURE_OP("Richelot: 1 Divisor Eval (corresp + Cantor)", richelot_eval(&tmp_d, &iso_s2, &D1_r));

    MEASURE_OP("K3 Shioda-Inose: Fiber Codomain (A', B')", k3_vgs_codomain(&tA, &tB, &TV_K3_AS, &TV_K3_BS));
    MEASURE_OP("K3 Shioda-Inose: 1D Kummer-line (X:Z) Eval", k3_vgs_eval_xz(&tX, &tZ, &TV_K3_X0, &FP2_ONE, &TV_K3_AS, &TV_K3_BS));
    MEASURE_OP("K3 Shioda-Inose: Weierstrass (X:Y:Z) Eval", k3_vgs_eval_xyz(&tX, &tY, &tZ, &TV_K3_X0, &TV_K3_Y0, &FP2_ONE, &TV_K3_AS, &TV_K3_BS));
    MEASURE_OP("K3 Kuwata Pencil: Split (2,2) (s,x2) Eval", k3_kuwata_split22_eval(&tS1, &tS2, &tX2, &tZ2, &TV_P1_X, &TV_P2_X, &TV_P2_X, &FP2_ONE, &A1_m2, &A2_m2));
    MEASURE_OP("K3 2-Neighbor: Hermite deg-4 Eval (no 2-tors)", k3_hermite_2neighbor_eval(&tX, &tZ, &tY, &tA, f4_k3, &TV_K3_X0, &TV_K3_Y0));

    printf("-----------------------------------------------+--------+--------+---------+------+---------\n");
    printf("%-46s | %6llu | %6llu | %7llu | %4llu | %8llu\n",
           "FULL 128-STEP CHAIN: DMPR Theta (Steps 2..128)",
           (unsigned long long)ops_dmpr_chain.M, (unsigned long long)ops_dmpr_chain.S,
           (unsigned long long)ops_dmpr_chain.a, (unsigned long long)ops_dmpr_chain.I,
           (unsigned long long)ops_dmpr_chain.fp_M);
    printf("%-46s | %6llu | %6llu | %7llu | %4llu | %8llu\n",
           "FULL 128-STEP CHAIN: Richelot (Steps 2..128)",
           (unsigned long long)ops_rich_chain.M, (unsigned long long)ops_rich_chain.S,
           (unsigned long long)ops_rich_chain.a, (unsigned long long)ops_rich_chain.I,
           (unsigned long long)ops_rich_chain.fp_M);
    g_sink ^= tmp_th.c[0].a.w[0] ^ tmp_d.u.c[0].a.w[0] ^ tX.a.w[0] ^ tS1.a.w[0];
#else
    printf("\n--- LIVE TIMINGS (-O3, uninstrumented, CLOCK_MONOTONIC) ---\n");
    printf("%-46s | %10s | %12s\n", "Primitive / Full Chain", "Iterations", "Time / op");
    printf("-----------------------------------------------+------------+-------------\n");

    #define BENCH_OP(name, iters, stmt, sink_expr) do { \
        uint64_t t_start = now_ns(); \
        for (int _it = 0; _it < (iters); _it++) { stmt; } \
        uint64_t t_end = now_ns(); \
        g_sink ^= (sink_expr); \
        double ns = (double)(t_end - t_start) / (double)(iters); \
        if (ns >= 1000000.0) \
            printf("%-46s | %10d | %9.3f ms\n", name, (iters), ns / 1e6); \
        else if (ns >= 1000.0) \
            printf("%-46s | %10d | %9.2f us\n", name, (iters), ns / 1e3); \
        else \
            printf("%-46s | %10d | %9.1f ns\n", name, (iters), ns); \
    } while (0)

    fp2_t fa = TV_K3_AS, fb = TV_K3_BS, fc = FP2_ZERO;
    BENCH_OP("F_{p^2} Multiplication (Karatsuba 3 fp_mul)", 500000, { fp2_mul(&fc, &fa, &fb); fa = fc; }, fc.a.w[0]);
    BENCH_OP("F_{p^2} Squaring (2 fp_mul)", 500000, { fp2_sqr(&fc, &fa); fa = fc; }, fc.a.w[0]);
    BENCH_OP("F_{p^2} Inversion (4-bit window Fermat)", 10000, { fp2_inv(&fc, &fa); fa = fc; }, fc.a.w[0]);

    theta_pt_t b_th = K1_th, b_O = O1, b_v = vinv_s, b_hso = HS_O1, b_ihso = inv_HS_O1;
    theta_pt_t b_in_k1 = K1_th, b_in_t1 = T1_8_s2, b_in_t2 = T2_8_s2, b_in_o2 = O2_s;
    BENCH_OP("DMPR Theta: 1 Doubling (projective)", 100000, {
        bench_barrier_ptr(&b_in_k1);
        dmpr_double(&b_th, &b_in_k1, &inv_HS_O1, &inv_O1);
        bench_barrier_ptr(&b_th);
    }, b_th.c[0].a.w[0] ^ b_th.c[1].a.w[0] ^ b_th.c[2].a.w[0] ^ b_th.c[3].a.w[0]);
    BENCH_OP("DMPR Theta: 1 Doubling (normalized)", 100000, {
        bench_barrier_ptr(&b_in_k1);
        dmpr_double_norm(&b_th, &b_in_k1, &inv_HS_norm, &inv_O_norm);
        bench_barrier_ptr(&b_th);
    }, b_th.c[0].a.w[0] ^ b_th.c[1].a.w[0] ^ b_th.c[2].a.w[0] ^ b_th.c[3].a.w[0]);
    BENCH_OP("DMPR Theta: 1 Codomain (from 8-torsion)", 100000, {
        bench_barrier_ptr(&b_in_t1); bench_barrier_ptr(&b_in_t2);
        dmpr_codomain_generic(&b_O, &b_v, &b_in_t1, &b_in_t2);
        bench_barrier_ptr(&b_O); bench_barrier_ptr(&b_v);
    }, b_O.c[0].a.w[0] ^ b_v.c[0].a.w[0]);
    BENCH_OP("DMPR Theta: 1 Doubling-prep (inv_HS + inv_O)", 100000, {
        bench_barrier_ptr(&b_in_o2);
        sq4(&b_hso, &b_in_o2); hadamard(&b_hso, &b_hso);
        inv4_proj(&b_ihso, &b_hso); inv4_proj(&b_th, &b_in_o2);
        bench_barrier_ptr(&b_ihso); bench_barrier_ptr(&b_th);
    }, b_th.c[0].a.w[0] ^ b_ihso.c[0].a.w[0]);
    BENCH_OP("DMPR Theta: 1 Point Eval (projective)", 100000, {
        bench_barrier_ptr(&b_in_k1); bench_barrier_ptr(&vinv_s);
        dmpr_eval_generic(&b_th, &b_in_k1, &vinv_s);
        bench_barrier_ptr(&b_th);
    }, b_th.c[0].a.w[0] ^ b_th.c[1].a.w[0] ^ b_th.c[2].a.w[0] ^ b_th.c[3].a.w[0]);
    BENCH_OP("DMPR Theta: 1 Point Eval (normalized)", 100000, {
        bench_barrier_ptr(&b_in_k1); bench_barrier_ptr(&vinv_norm);
        dmpr_eval_norm(&b_th, &b_in_k1, &vinv_norm);
        bench_barrier_ptr(&b_th);
    }, b_th.c[0].a.w[0] ^ b_th.c[1].a.w[0] ^ b_th.c[2].a.w[0] ^ b_th.c[3].a.w[0]);

    div2_t b_dout = D1_r, b_din = D1_r, b_rt1 = T1_r;
    rich_iso_t b_iso;
    memset(&b_iso, 0, sizeof(b_iso));
    BENCH_OP("Richelot: 1 Cantor Doubling (sextic J(C))", 5000, {
        bench_barrier_ptr(&b_din);
        cantor_double(&b_dout, &f1_r, &b_din);
        bench_barrier_ptr(&b_dout);
    }, b_dout.u.c[0].a.w[0] ^ b_dout.v.c[0].a.w[0]);
    BENCH_OP("Richelot: 1 Codomain (H1,H2,H3,f_new)", 5000, {
        bench_barrier_ptr(&b_rt1);
        richelot_codomain(&b_iso, &dj1, &dj2, &f1_r, &b_rt1, &T2_r);
        bench_barrier_ptr(&b_iso);
    }, b_iso.f_new.c[0].a.w[0]);
    BENCH_OP("Richelot: 1 Divisor Eval (corresp + Cantor)", 2000, {
        bench_barrier_ptr(&b_din);
        richelot_eval(&b_dout, &iso_s2, &b_din);
        bench_barrier_ptr(&b_dout);
    }, b_dout.u.c[0].a.w[0] ^ b_dout.v.c[0].a.w[0]);

    fp2_t kA = TV_K3_AS, kB = TV_K3_BS, kAp = FP2_ZERO, kBp = FP2_ZERO;
    fp2_t kX = TV_K3_X0, kY = TV_K3_Y0, kZ = FP2_ONE;
    fp2_t kS1 = TV_P1_X, kS2 = TV_P2_X, kX2 = TV_P2_X, kZ2 = FP2_ONE;
    BENCH_OP("K3 Shioda-Inose: Fiber Codomain (A', B')", 200000, {
        bench_barrier_ptr(&kA); bench_barrier_ptr(&kB);
        k3_vgs_codomain(&kAp, &kBp, &kA, &kB);
        bench_barrier_ptr(&kAp); bench_barrier_ptr(&kBp);
    }, kAp.a.w[0] ^ kBp.a.w[0]);
    BENCH_OP("K3 Shioda-Inose: 1D Kummer-line (X:Z) Eval", 200000, {
        bench_barrier_ptr(&kX); bench_barrier_ptr(&kZ);
        k3_vgs_eval_xz(&kX, &kZ, &kX, &kZ, &kA, &kB);
        bench_barrier_ptr(&kX); bench_barrier_ptr(&kZ);
    }, kX.a.w[0] ^ kZ.a.w[0]);
    kX = TV_K3_X0; kY = TV_K3_Y0; kZ = FP2_ONE;
    BENCH_OP("K3 Shioda-Inose: Weierstrass (X:Y:Z) Eval", 200000, {
        bench_barrier_ptr(&kX); bench_barrier_ptr(&kY); bench_barrier_ptr(&kZ);
        k3_vgs_eval_xyz(&kX, &kY, &kZ, &kX, &kY, &kZ, &kA, &kB);
        bench_barrier_ptr(&kX); bench_barrier_ptr(&kY); bench_barrier_ptr(&kZ);
    }, kX.a.w[0] ^ kY.a.w[0] ^ kZ.a.w[0]);
    BENCH_OP("K3 Kuwata Pencil: Split (2,2) (s,x2) Eval", 200000, {
        bench_barrier_ptr(&kS1); bench_barrier_ptr(&kS2);
        bench_barrier_ptr(&kX2); bench_barrier_ptr(&kZ2);
        k3_kuwata_split22_eval(&kS1, &kS2, &kX2, &kZ2, &kS1, &kS2, &kX2, &kZ2, &A1_m2, &A2_m2);
        bench_barrier_ptr(&kS1); bench_barrier_ptr(&kS2);
        bench_barrier_ptr(&kX2); bench_barrier_ptr(&kZ2);
    }, kS1.a.w[0] ^ kS2.a.w[0] ^ kX2.a.w[0] ^ kZ2.a.w[0]);
    fp2_t hx = TV_K3_X0, hy = TV_K3_Y0;
    fp2_t hXn = FP2_ZERO, hXd = FP2_ZERO, hYn = FP2_ZERO, hYd = FP2_ZERO;
    BENCH_OP("K3 2-Neighbor: Hermite deg-4 Eval (no 2-tors)", 200000, {
        bench_barrier_ptr(f4_k3); bench_barrier_ptr(&hx); bench_barrier_ptr(&hy);
        k3_hermite_2neighbor_eval(&hXn, &hXd, &hYn, &hYd, f4_k3, &hx, &hy);
        bench_barrier_ptr(&hXn); bench_barrier_ptr(&hXd);
        bench_barrier_ptr(&hYn); bench_barrier_ptr(&hYd);
    }, hXn.a.w[0] ^ hXd.a.w[0] ^ hYn.a.w[0] ^ hYd.a.w[0]);

    printf("-----------------------------------------------+------------+-------------\n");
    BENCH_OP("FULL 128-STEP CHAIN: DMPR Theta (Steps 2..128)", 500, {
        run_dmpr_steps_2_to_128(&j1_b, &j2_b);
        bench_barrier_ptr(&j1_b); bench_barrier_ptr(&j2_b);
    }, j1_b.a.w[0] ^ j2_b.a.w[0]);
    BENCH_OP("FULL 128-STEP CHAIN: Richelot (Steps 2..128)", 10, {
        run_richelot_steps_2_to_128(&j1_a, &j2_a);
        bench_barrier_ptr(&j1_a); bench_barrier_ptr(&j2_a);
    }, j1_a.a.w[0] ^ j2_a.a.w[0]);
#endif

    return 0;
}
