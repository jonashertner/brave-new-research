/*
 * exp_fgab_rank_mca.c
 * Live compiled-C verification engine for Objective 1:
 *   1. Exact Moore-Matrix Rank & Block-Moore Minimal-Support Equivalence over GF(2^8, 2^12, 2^16)
 *   2. Linear-algebraic list decoding of gamma-Folded Gabidulin codes past unique (1-R)/2
 *      AND strictly past Johnson 1-sqrt(R) over GF(2^8), GF(2^12), GF(2^16), GF(2^24), GF(2^32)
 *      (dense full-Hamming-weight column-rank errors + adversarial r=1 collisions!)
 *   3. Obstruction 1A (Frobenius-shift q^k subfield-subcode commutator kernel)
 *   4. Obstruction 1C (exact 2^e / 2^m extension-field lower bound & 100% base-field rotation)
 *   5. EXHAUSTIVE Polynomial-Ring Weighted-Degree Skew-Cramer Line MCA over GF(2^12)[Z]
 *      checked across ALL 4,096/4,096 elements of GF(2^12) (both far & correlated lines)!
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -o exp_fgab_rank_mca exp_fgab_rank_mca.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <math.h>

/* ---------------- Exact carryless GF(2^m) arithmetic for ANY m <= 32 ---------------- */
typedef struct {
    int m;
    uint64_t mod; /* degree-m primitive polynomial (bit m set) */
    uint32_t mask;
    /* Optional tables for m <= 16 */
    int use_tab;
    uint16_t *exp;
    uint16_t *log;
    uint16_t *sq;
} GF2m;

static uint32_t gf_mul_raw(uint32_t a, uint32_t b, int m, uint64_t mod) {
    uint64_t res = 0;
    uint64_t aa = a;
    uint32_t bb = b;
    while (bb) {
        if (bb & 1U) res ^= aa;
        aa <<= 1;
        if (aa & (1ULL << m)) aa ^= mod;
        bb >>= 1;
    }
    return (uint32_t)res;
}

static uint32_t gf_pow_raw(uint32_t a, uint64_t e, int m, uint64_t mod) {
    uint32_t res = 1;
    uint32_t b = a;
    while (e) {
        if (e & 1ULL) res = gf_mul_raw(res, b, m, mod);
        b = gf_mul_raw(b, b, m, mod);
        e >>= 1;
    }
    return res;
}

static void gf_init(GF2m *F, int m, uint64_t mod) {
    F->m = m;
    F->mod = mod;
    F->mask = (m == 32) ? 0xFFFFFFFFU : ((1U << m) - 1U);
    F->use_tab = (m <= 16);
    F->exp = NULL; F->log = NULL; F->sq = NULL;
    if (F->use_tab) {
        int sz = 1 << m;
        if (sz <= 0) exit(1);
        F->exp = (uint16_t *)malloc(sizeof(uint16_t) * (size_t)(2 * sz));
        F->log = (uint16_t *)malloc(sizeof(uint16_t) * (size_t)sz);
        F->sq  = (uint16_t *)malloc(sizeof(uint16_t) * (size_t)sz);
        if (!F->exp || !F->log || !F->sq) exit(1);
        uint32_t v = 1;
        for (int i = 0; i < sz - 1; i++) {
            F->exp[i] = (uint16_t)v;
            F->exp[i + sz - 1] = (uint16_t)v;
            F->log[v] = (uint16_t)i;
            v <<= 1;
            if (v & (uint32_t)sz) v ^= (uint32_t)mod;
        }
        F->log[0] = 0;
        F->sq[0] = 0;
        for (int i = 1; i < sz; i++) {
            F->sq[i] = F->exp[(uint32_t)F->log[i] + (uint32_t)F->log[i]];
        }
    }
}

static void gf_free(GF2m *F) { free(F->exp); free(F->log); free(F->sq); }

static inline uint32_t gmul(const GF2m *F, uint32_t a, uint32_t b) {
    if (a == 0 || b == 0) return 0;
    if (F->use_tab) return F->exp[(uint32_t)F->log[a] + (uint32_t)F->log[b]];
    return gf_mul_raw(a, b, F->m, F->mod);
}

static inline uint32_t gsq(const GF2m *F, uint32_t a) {
    if (F->use_tab) return F->sq[a];
    return gf_mul_raw(a, a, F->m, F->mod);
}

static inline uint32_t ginv(const GF2m *F, uint32_t a) {
    if (a == 0) { fprintf(stderr, "Division by zero!\n"); exit(1); }
    if (F->use_tab) return F->exp[(uint32_t)((1 << F->m) - 1) - (uint32_t)F->log[a]];
    /* Extended Euclidean or Fermat a^{2^m - 2} */
    uint64_t e = ((F->m == 32) ? 0xFFFFFFFFULL : ((1ULL << F->m) - 1ULL)) - 1ULL;
    return gf_pow_raw(a, e, F->m, F->mod);
}

static inline uint32_t gfrob(const GF2m *F, uint32_t a, int t) {
    t = ((t % F->m) + F->m) % F->m;
    uint32_t x = a;
    for (int i = 0; i < t; i++) x = gsq(F, x);
    return x;
}

static uint32_t eval_lin(const GF2m *F, const uint32_t *f, int k, uint32_t x) {
    uint32_t res = 0, xp = x;
    for (int d = 0; d < k; d++) {
        if (f[d]) res ^= gmul(F, f[d], xp);
        xp = gsq(F, xp);
    }
    return res;
}

/* PRNG */
static uint64_t rng_s = 0xCAFEBABE13572468ULL;
static inline uint64_t rnd64(void) {
    uint64_t x = rng_s;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_s = x;
    return x * 2685821657736338717ULL;
}

/* F_2 rank of a list of bitvectors packed as arrays of uint64_t words (nwords <= 8) */
static int f2_rank_words(uint64_t vecs[][8], int nvecs, int nwords) {
    uint64_t basis[64][8];
    int nb = 0;
    for (int i = 0; i < nvecs; i++) {
        uint64_t x[8];
        memcpy(x, vecs[i], sizeof(uint64_t) * (size_t)nwords);
        for (int b = 0; b < nb; b++) {
            /* Find highest set bit of basis[b] */
            int hb_w = -1, hb_bit = -1;
            for (int w = nwords - 1; w >= 0; w--) {
                if (basis[b][w]) {
                    hb_w = w;
                    hb_bit = 63 - __builtin_clzll(basis[b][w]);
                    break;
                }
            }
            if (hb_w >= 0 && ((x[hb_w] >> hb_bit) & 1ULL)) {
                for (int w = 0; w < nwords; w++) x[w] ^= basis[b][w];
            }
        }
        int nz = 0;
        for (int w = 0; w < nwords; w++) if (x[w]) { nz = 1; break; }
        if (nz) {
            memcpy(basis[nb], x, sizeof(uint64_t) * (size_t)nwords);
            nb++;
        }
    }
    return nb;
}

/* Exact F_2 column rank of s x n matrix E over GF(2^m) (s*m <= 512) */
static int col_rank_f2(const GF2m *F, uint32_t E[16][16], int s, int n) {
    uint64_t cols[16][8];
    int nwords = (s * F->m + 63) / 64;
    for (int i = 0; i < n; i++) {
        memset(cols[i], 0, sizeof(cols[i]));
        for (int j = 0; j < s; j++) {
            int bit_off = j * F->m;
            int w = bit_off / 64;
            int b = bit_off % 64;
            uint64_t val = E[j][i];
            cols[i][w] |= (val << b);
            if (b + F->m > 64) cols[i][w + 1] |= (val >> (64 - b));
        }
    }
    return f2_rank_words(cols, n, nwords);
}

/* Matrix rank over GF(2^m) */
static int mat_rank_gf(const GF2m *F, uint32_t *A, int nrows, int ncols) {
    if (nrows <= 0 || ncols <= 0) return 0;
    uint32_t *M = (uint32_t *)malloc(sizeof(uint32_t) * (size_t)nrows * (size_t)ncols);
    if (!M) exit(1);
    memcpy(M, A, sizeof(uint32_t) * (size_t)nrows * (size_t)ncols);
    int rk = 0;
    for (int c = 0; c < ncols && rk < nrows; c++) {
        int piv = -1;
        for (int r = rk; r < nrows; r++) if (M[r * ncols + c] != 0) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int j = c; j < ncols; j++) {
                uint32_t tmp = M[rk * ncols + j];
                M[rk * ncols + j] = M[piv * ncols + j];
                M[piv * ncols + j] = tmp;
            }
        }
        uint32_t invp = ginv(F, M[rk * ncols + c]);
        for (int r = rk + 1; r < nrows; r++) {
            if (M[r * ncols + c] != 0) {
                uint32_t fac = gmul(F, M[r * ncols + c], invp);
                for (int j = c; j < ncols; j++) {
                    M[r * ncols + j] ^= gmul(F, fac, M[rk * ncols + j]);
                }
            }
        }
        rk++;
    }
    free(M);
    return rk;
}

/* Right nullspace of nrows x ncols matrix over GF(2^m); returns nullity, fills first basis vec in sol */
static int nullspace_one_gf(const GF2m *F, const uint32_t *A, int nrows, int ncols, uint32_t *sol) {
    if (nrows <= 0 || ncols <= 0) exit(1);
    uint32_t *M = (uint32_t *)malloc(sizeof(uint32_t) * (size_t)nrows * (size_t)ncols);
    if (!M) exit(1);
    memcpy(M, A, sizeof(uint32_t) * (size_t)nrows * (size_t)ncols);
    int *piv_col = (int *)malloc(sizeof(int) * (size_t)nrows);
    int *is_piv = (int *)calloc((size_t)ncols, sizeof(int));
    if (!piv_col || !is_piv) exit(1);
    int rk = 0;
    for (int c = 0; c < ncols && rk < nrows; c++) {
        int piv = -1;
        for (int r = rk; r < nrows; r++) if (M[r * ncols + c] != 0) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int j = 0; j < ncols; j++) {
                uint32_t tmp = M[rk * ncols + j];
                M[rk * ncols + j] = M[piv * ncols + j];
                M[piv * ncols + j] = tmp;
            }
        }
        uint32_t invp = ginv(F, M[rk * ncols + c]);
        for (int j = 0; j < ncols; j++) M[rk * ncols + j] = gmul(F, M[rk * ncols + j], invp);
        for (int r = 0; r < nrows; r++) {
            if (r != rk && M[r * ncols + c] != 0) {
                uint32_t fac = M[r * ncols + c];
                for (int j = 0; j < ncols; j++) M[r * ncols + j] ^= gmul(F, fac, M[rk * ncols + j]);
            }
        }
        piv_col[rk] = c;
        is_piv[c] = 1;
        rk++;
    }
    int nullity = ncols - rk;
    if (nullity > 0 && sol != NULL) {
        int fc = -1;
        for (int c = 0; c < ncols; c++) if (!is_piv[c]) { fc = c; break; }
        memset(sol, 0, sizeof(uint32_t) * (size_t)ncols);
        sol[fc] = 1;
        for (int r = 0; r < rk; r++) sol[piv_col[r]] = M[r * ncols + fc];
    }
    free(M); free(piv_col); free(is_piv);
    return nullity;
}

/* ============================================================================
 * CHECK 1: Block-Moore Minimal-Support Rank Equivalence across 600 random dense matrices
 * ============================================================================ */
static void check1_block_moore_equivalence(void) {
    int ms[3] = {8, 12, 16};
    uint64_t mods[3] = {0x11d, 0x1053, 0x1100b};
    int total = 0, mismatches = 0;
    for (int fi = 0; fi < 3; fi++) {
        GF2m F;
        gf_init(&F, ms[fi], mods[fi]);
        int s = 4, n = 6;
        for (int tr = 0; tr < 200; tr++) {
            int true_r = 1 + (int)(rnd64() % 4); /* rank 1..4 */
            uint32_t A[4][4], E[16][16];
            uint8_t B[4][6];
            for (int j = 0; j < s; j++)
                for (int r = 0; r < true_r; r++)
                    A[j][r] = (uint32_t)(rnd64() & F.mask);
            for (int r = 0; r < true_r; r++)
                for (int i = 0; i < n; i++)
                    B[r][i] = (uint8_t)(rnd64() & 1U);
            for (int j = 0; j < s; j++)
                for (int i = 0; i < n; i++) {
                    uint32_t v = 0;
                    for (int r = 0; r < true_r; r++) if (B[r][i]) v ^= A[j][r];
                    E[j][i] = v;
                }
            int rk_f2 = col_rank_f2(&F, E, s, n);
            /* Test threshold t = 1, 2, 3: rk_f2 <= t <==> rk_GF(M_{t+1}(E)) <= t */
            for (int t = 1; t <= 3; t++) {
                int nrows = s * (t + 1);
                if (nrows <= 0 || n <= 0) exit(1);
                uint32_t *BM = (uint32_t *)malloc(sizeof(uint32_t) * (size_t)nrows * (size_t)n);
                if (!BM) exit(1);
                for (int u = 0; u <= t; u++)
                    for (int j = 0; j < s; j++)
                        for (int i = 0; i < n; i++)
                            BM[(u * s + j) * n + i] = gfrob(&F, E[j][i], u);
                int rk_bm = mat_rank_gf(&F, BM, nrows, n);
                free(BM);
                total++;
                if ((rk_f2 <= t) != (rk_bm <= t)) mismatches++;
            }
        }
        gf_free(&F);
    }
    printf("[CHECK 1: Block-Moore Minimal-Support Equivalence] Tested %d dense rank matrices across GF(2^8,2^12,2^16): mismatches=%d\n",
           total, mismatches);
    if (mismatches != 0) exit(1);
}

/* ============================================================================
 * CHECK 2: Live Folded Gabidulin Linear-Algebraic List Decoding Past (1-R)/2 AND 1-sqrt(R)
 * ============================================================================ */
static void check2_fgab_decoding(int m, uint64_t mod, int n, int s, int k, int mint, int err_rk, int trials) {
    GF2m F;
    gf_init(&F, m, mod);
    uint32_t gamma = 2; /* root of primitive poly */
    uint32_t pts[16][16]; /* pts[i][j] = gamma^{i*s + j} */
    uint32_t gp = 1;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < s; j++) {
            pts[i][j] = gp;
            gp = gmul(&F, gp, gamma);
        }
    }
    int t_min = n - err_rk;
    int M_eq = n * (s - mint + 1);
    int D = t_min * (s - mint + 1) - (k - 1);
    int M_var = (mint + 1) * D + (k - 1);
    if (D < 1 || M_var <= M_eq) { fprintf(stderr, "Infeasible params!\n"); exit(1); }

    int exact_rec = 0, contained = 0, r0_cnt = 0;
    for (int tr = 0; tr < trials; tr++) {
        uint32_t f_true[32];
        for (int d = 0; d < k; d++) f_true[d] = (uint32_t)(rnd64() & F.mask);

        uint32_t C[16][16], E[16][16], U[16][16];
        for (int j = 0; j < s; j++)
            for (int i = 0; i < n; i++)
                C[j][i] = eval_lin(&F, f_true, k, pts[i][j]);

        /* Generate dense rank-err_rk error E = A*B with exact F_2 column rank err_rk */
        for (;;) {
            uint32_t A[16][8];
            uint8_t B[8][16];
            for (int j = 0; j < s; j++)
                for (int r = 0; r < err_rk; r++)
                    A[j][r] = (uint32_t)(rnd64() & F.mask);
            for (int r = 0; r < err_rk; r++)
                for (int i = 0; i < n; i++)
                    B[r][i] = (uint8_t)(rnd64() & 1U);
            for (int j = 0; j < s; j++)
                for (int i = 0; i < n; i++) {
                    uint32_t v = 0;
                    for (int r = 0; r < err_rk; r++) if (B[r][i]) v ^= A[j][r];
                    E[j][i] = v;
                }
            if (col_rank_f2(&F, E, s, n) == err_rk) break;
        }
        for (int j = 0; j < s; j++)
            for (int i = 0; i < n; i++)
                U[j][i] = C[j][i] ^ E[j][i];

        /* Build Mahdavifar-Vardy interpolation matrix */
        if (M_eq <= 0 || M_var <= 0) exit(1);
        uint32_t *mat = (uint32_t *)calloc((size_t)M_eq * (size_t)M_var, sizeof(uint32_t));
        if (!mat) exit(1);
        int row = 0;
        for (int i = 0; i < n; i++) {
            for (int j = 0; j <= s - mint; j++) {
                uint32_t xp = pts[i][j];
                for (int t = 0; t < D + k - 1; t++) {
                    mat[row * M_var + t] = xp;
                    xp = gsq(&F, xp);
                }
                int off = D + k - 1;
                for (int r = 0; r < mint; r++) {
                    uint32_t yp = U[j + r][i];
                    for (int t = 0; t < D; t++) {
                        mat[row * M_var + off + r * D + t] = yp;
                        yp = gsq(&F, yp);
                    }
                }
                row++;
            }
        }
        uint32_t *sol = (uint32_t *)malloc(sizeof(uint32_t) * (size_t)M_var);
        int nullity = nullspace_one_gf(&F, mat, M_eq, M_var, sol);
        free(mat);
        if (nullity < 1) { fprintf(stderr, "No interpolation solution!\n"); exit(1); }

        uint32_t A0[64], Ar[12][64];
        for (int t = 0; t < D + k - 1; t++) A0[t] = sol[t];
        for (int r = 0; r < mint; r++)
            for (int t = 0; t < D; t++)
                Ar[r][t] = sol[D + k - 1 + r * D + t];
        free(sol);

        /* Left sigma^e stripping */
        int e = 0;
        while (e < D) {
            int nz = 0;
            for (int r = 0; r < mint; r++) if (Ar[r][e]) { nz = 1; break; }
            if (nz) break;
            e++;
        }
        int D_eff = D - e;
        int len0 = D + k - 1 - e;
        for (int t = 0; t < len0; t++) A0[t] = gfrob(&F, A0[t + e], -e);
        for (int r = 0; r < mint; r++)
            for (int t = 0; t < D_eff; t++)
                Ar[r][t] = gfrob(&F, Ar[r][t + e], -e);

        /* Check B_d = P_0(gamma^{2^d}) and verify f_true lies in solution space */
        uint32_t Bs[32];
        int r_free = 0;
        for (int d = 0; d < k; d++) {
            uint32_t gd = gfrob(&F, gamma, d);
            uint32_t val = 0, p = 1;
            for (int r = 0; r < mint; r++) {
                val ^= gmul(&F, Ar[r][0], p);
                p = gmul(&F, p, gd);
            }
            Bs[d] = val;
            if (val == 0) r_free++;
        }
        int ok_true = 1;
        for (int d = 0; d < k; d++) {
            uint32_t lhs = (d < len0) ? A0[d] : 0;
            lhs ^= gmul(&F, Bs[d], f_true[d]);
            uint32_t gd = gfrob(&F, gamma, d);
            for (int j = 0; j < d; j++) {
                if (d - j < D_eff) {
                    uint32_t cdj = 0, p = 1;
                    for (int r = 0; r < mint; r++) {
                        cdj ^= gmul(&F, Ar[r][d - j], p);
                        p = gmul(&F, p, gd);
                    }
                    lhs ^= gmul(&F, cdj, gfrob(&F, f_true[j], d - j));
                }
            }
            if (lhs != 0) ok_true = 0;
        }
        if (ok_true) contained++;
        if (r_free == 0) {
            r0_cnt++;
            uint32_t f_rec[32];
            for (int d = 0; d < k; d++) {
                uint32_t rhs = (d < len0) ? A0[d] : 0;
                uint32_t gd = gfrob(&F, gamma, d);
                for (int j = 0; j < d; j++) {
                    if (d - j < D_eff) {
                        uint32_t cdj = 0, p = 1;
                        for (int r = 0; r < mint; r++) {
                            cdj ^= gmul(&F, Ar[r][d - j], p);
                            p = gmul(&F, p, gd);
                        }
                        rhs ^= gmul(&F, cdj, gfrob(&F, f_rec[j], d - j));
                    }
                }
                f_rec[d] = gmul(&F, rhs, ginv(&F, Bs[d]));
            }
            if (memcmp(f_rec, f_true, sizeof(uint32_t) * (size_t)k) == 0) exact_rec++;
        }
    }
    double R = (double)k / (double)(s * n);
    double uniq = 0.5 * (1.0 - R);
    double john = 1.0 - sqrt(R);
    double delta = (double)err_rk / (double)n;
    printf("[CHECK 2: GF(2^%2d)] n=%d, s=%2d, N=%2d, k=%d (R=%.4f, uniq=%.4f, J=%.4f, delta=%.4f%s, m=%d, D=%d, Del=%d): "
           "contained=%d/%d, r=0=%d/%d, exact_rec=%d/%d\n",
           m, n, s, s * n, k, R, uniq, john, delta,
           (delta > john + 1e-9) ? " >J!" : ((delta >= john - 1e-9) ? " =J" : " >U"),
           mint, D, M_var - M_eq, contained, trials, r0_cnt, trials, exact_rec, trials);
    if (contained != trials) exit(1);
    gf_free(&F);
}

/* ============================================================================
 * CHECK 2B: Live Adversarial r = 1 Two-Codeword Collision in GF(2^16)
 *   n=2, s=7, N=14, k=4, R=0.2857, J=0.4655, delta=0.5000 > J, m_int=3, D=2, Delta=1
 *   U matches C(f1) on col 0 and C(f2) on col 1 (two distinct codewords at rank dist 1!).
 *   Verifies r_free == 1, BOTH f1 and f2 satisfy all k root-finding equations, AND
 *   single-column restriction (b = 1, since s = 7 >= k = 4) has ker(eval_{col i}) = {0}!
 * ============================================================================ */
static void check2b_adversarial_r1_collision(void) {
    GF2m F;
    gf_init(&F, 16, 0x1100bULL);
    const int n = 2, s = 7, k = 4, mint = 3;
    const uint32_t gamma = 2;
    uint32_t pts[2][7];
    uint32_t gp = 1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < s; j++) { pts[i][j] = gp; gp = gmul(&F, gp, gamma); }

    uint32_t f1[4] = {0x1111, 0x2222, 0x3333, 0x4444};
    uint32_t f2[4] = {0x5555, 0x6666, 0x7777, 0x8888};
    uint32_t U[16][16], E1[16][16], E2[16][16];
    memset(U, 0, sizeof(U)); memset(E1, 0, sizeof(E1)); memset(E2, 0, sizeof(E2));
    for (int j = 0; j < s; j++) {
        uint32_t c10 = eval_lin(&F, f1, k, pts[0][j]);
        uint32_t c11 = eval_lin(&F, f1, k, pts[1][j]);
        uint32_t c20 = eval_lin(&F, f2, k, pts[0][j]);
        uint32_t c21 = eval_lin(&F, f2, k, pts[1][j]);
        U[j][0] = c10;
        U[j][1] = c21;
        E1[j][0] = U[j][0] ^ c10; E1[j][1] = U[j][1] ^ c11;
        E2[j][0] = U[j][0] ^ c20; E2[j][1] = U[j][1] ^ c21;
    }
    int rk1 = col_rank_f2(&F, E1, s, n);
    int rk2 = col_rank_f2(&F, E2, s, n);
    if (rk1 != 1 || rk2 != 1) { fprintf(stderr, "Collision rank mismatch!\n"); exit(1); }

    int t_min = 1;
    int M_eq = n * (s - mint + 1);           /* 10 */
    int D = t_min * (s - mint + 1) - (k - 1); /* 2 */
    int M_var = (mint + 1) * D + (k - 1);     /* 11 */
    uint32_t *mat = (uint32_t *)calloc((size_t)(M_eq * M_var), sizeof(uint32_t));
    int row = 0;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j <= s - mint; j++) {
            uint32_t xp = pts[i][j];
            for (int t = 0; t < D + k - 1; t++) {
                mat[row * M_var + t] = xp;
                xp = gsq(&F, xp);
            }
            int off = D + k - 1;
            for (int r = 0; r < mint; r++) {
                uint32_t yp = U[j + r][i];
                for (int t = 0; t < D; t++) {
                    mat[row * M_var + off + r * D + t] = yp;
                    yp = gsq(&F, yp);
                }
            }
            row++;
        }
    }
    uint32_t sol[32];
    int nullity = nullspace_one_gf(&F, mat, M_eq, M_var, sol);
    free(mat);
    if (nullity < 1) { fprintf(stderr, "No collision interpolator!\n"); exit(1); }

    uint32_t A0[32], Ar[8][32];
    for (int t = 0; t < D + k - 1; t++) A0[t] = sol[t];
    for (int r = 0; r < mint; r++)
        for (int t = 0; t < D; t++)
            Ar[r][t] = sol[D + k - 1 + r * D + t];

    int e = 0;
    while (e < D) {
        int nz = 0;
        for (int r = 0; r < mint; r++) if (Ar[r][e]) { nz = 1; break; }
        if (nz) break;
        e++;
    }
    int D_eff = D - e;
    int len0 = D + k - 1 - e;
    for (int t = 0; t < len0; t++) A0[t] = gfrob(&F, A0[t + e], -e);
    for (int r = 0; r < mint; r++)
        for (int t = 0; t < D_eff; t++)
            Ar[r][t] = gfrob(&F, Ar[r][t + e], -e);

    uint32_t Bs[8];
    int r_free = 0;
    for (int d = 0; d < k; d++) {
        uint32_t gd = gfrob(&F, gamma, d);
        uint32_t val = 0, p = 1;
        for (int r = 0; r < mint; r++) {
            val ^= gmul(&F, Ar[r][0], p);
            p = gmul(&F, p, gd);
        }
        Bs[d] = val;
        if (val == 0) r_free++;
    }

    int both_ok = 0;
    const uint32_t *f_list[2] = { f1, f2 };
    for (int fi = 0; fi < 2; fi++) {
        const uint32_t *fc = f_list[fi];
        int ok = 1;
        for (int d = 0; d < k; d++) {
            uint32_t lhs = (d < len0) ? A0[d] : 0;
            lhs ^= gmul(&F, Bs[d], fc[d]);
            uint32_t gd = gfrob(&F, gamma, d);
            for (int j = 0; j < d; j++) {
                if (d - j < D_eff) {
                    uint32_t cdj = 0, p = 1;
                    for (int r = 0; r < mint; r++) {
                        cdj ^= gmul(&F, Ar[r][d - j], p);
                        p = gmul(&F, p, gd);
                    }
                    lhs ^= gmul(&F, cdj, gfrob(&F, fc[j], d - j));
                }
            }
            if (lhs != 0) ok = 0;
        }
        if (ok) both_ok++;
    }

    /* Verify single-column uniqueness (b = 1 unconditionally since s = 7 >= k = 4):
       evaluating f on col 0 or col 1 alone has full rank k (kernel dim = 0)! */
    int col_ker[2];
    for (int i = 0; i < n; i++) {
        uint32_t Mcol[7 * 4];
        for (int j = 0; j < s; j++)
            for (int d = 0; d < k; d++)
                Mcol[j * k + d] = gfrob(&F, pts[i][j], d);
        col_ker[i] = k - mat_rank_gf(&F, Mcol, s, k);
    }

    printf("[CHECK 2B: Adversarial r=1 Collision GF(2^16)] n=2, s=7, k=4 (delta=0.5000 > J=0.4655): "
           "r_free=%d, both_codewords_contained=%d/2, ker(eval_col0)=%d, ker(eval_col1)=%d (b=1 exact for s>=k!)\n",
           r_free, both_ok, col_ker[0], col_ker[1]);
    if (r_free != 1 || both_ok != 2 || col_ker[0] != 0 || col_ker[1] != 0) exit(1);
    gf_free(&F);
}

/* ============================================================================
 * CHECK 3: Obstructions 1A & 1C Exhaustively Verified!
 * ============================================================================ */
static void check3_obstructions(void) {
    /* 1A: Frobenius-shift subfield-subcode commutator wall over GF(2^8) */
    GF2m F8, F12;
    gf_init(&F8, 8, 0x11d);
    gf_init(&F12, 12, 0x1053);
    int k = 4, sub_vanish = 0;
    for (int mask = 0; mask < (1 << k); mask++) {
        uint32_t f[4] = { (uint32_t)(mask&1), (uint32_t)((mask>>1)&1), (uint32_t)((mask>>2)&1), (uint32_t)((mask>>3)&1) };
        int ok = 1;
        for (int x = 0; x < 256; x++) {
            uint32_t y0 = eval_lin(&F8, f, k, (uint32_t)x);
            uint32_t y1 = eval_lin(&F8, f, k, gsq(&F8, (uint32_t)x));
            if (gsq(&F8, y0) != y1) { ok = 0; break; }
        }
        if (ok) sub_vanish++;
    }
    printf("[CHECK 3A: Obstruction 1A (Frobenius-Shift Wall)] GF(2^8), k=4: %d/%d subfield q-polys satisfy Y_0^2 + Y_1 == 0 identically!\n",
           sub_vanish, 1 << k);
    if (sub_vanish != (1 << k)) exit(1);

    /* 1C: Exact 2^e / 2^m extension-field lower bound over ALL 4096 elements of GF(2^12), e=1,2,3 */
    for (int e = 1; e <= 3; e++) {
        uint32_t u0[8] = {0}, u1[8] = {0};
        for (int i = 0; i < e; i++) u0[i] = 1U << i; /* F_2-independent */
        u1[e] = 1;
        int bad_z = 0;
        for (int z = 0; z < 4096; z++) {
            uint32_t E[16][16];
            memset(E, 0, sizeof(E));
            for (int i = 0; i < 8; i++) E[0][i] = u0[i] ^ gmul(&F12, (uint32_t)z, u1[i]);
            if (col_rank_f2(&F12, E, 1, 8) <= e) bad_z++;
        }
        printf("[CHECK 3C: Obstruction 1C (2^e/2^m Lower Bound)] GF(2^12), e=%d: EXHAUSTIVE bad z = %d/4096 (exact 2^%d = %d!)\n",
               e, bad_z, e, 1 << e);
        if (bad_z != (1 << e)) exit(1);
    }

    /* 1C-base: Base-field right-kernel rotation: GF(2^4) inside GF(2^12), 16/16 = 100% bad!
       Compute ACTUAL GF(2^4)-column rank via exact GF(2^4)-basis {1, w, w^2} of GF(2^12)! */
    uint32_t f16[16];
    f16[0] = 0;
    for (int i = 1; i < 16; i++) f16[i] = F12.exp[(273 * (i - 1)) % 4095]; /* 4095/15 = 273 */
    for (int i = 0; i < 16; i++) {
        if (gfrob(&F12, f16[i], 4) != f16[i]) { fprintf(stderr, "Bad GF(2^4) subfield element!\n"); exit(1); }
    }
    uint32_t coord_f16[4096][3];
    uint8_t seen_f12[4096];
    memset(seen_f12, 0, sizeof(seen_f12));
    uint32_t w = 2, w2 = gsq(&F12, w);
    int mapped = 0;
    for (int i0 = 0; i0 < 16; i0++)
        for (int i1 = 0; i1 < 16; i1++)
            for (int i2 = 0; i2 < 16; i2++) {
                uint32_t val = f16[i0] ^ gmul(&F12, f16[i1], w) ^ gmul(&F12, f16[i2], w2);
                if (!seen_f12[val]) { seen_f12[val] = 1; mapped++; }
                coord_f16[val][0] = f16[i0];
                coord_f16[val][1] = f16[i1];
                coord_f16[val][2] = f16[i2];
            }
    if (mapped != 4096) { fprintf(stderr, "GF(2^4)-basis bijection failed!\n"); exit(1); }

    /* u^(0) = (w, 0), u^(1) = (0, w): for every z in GF(2^4), u(z) = (w, z*w) has GF(2^4)-col-rank 1,
       while the stacked 2x2 matrix [[w, 0], [0, w]] has GF(2^4)-col-rank 2! */
    int bad_base = 0;
    for (int i = 0; i < 16; i++) {
        uint32_t z = f16[i];
        uint32_t c0 = w, c1 = gmul(&F12, z, w);
        uint32_t M[3 * 2];
        for (int r = 0; r < 3; r++) {
            M[r * 2 + 0] = coord_f16[c0][r];
            M[r * 2 + 1] = coord_f16[c1][r];
        }
        /* Entries lie in subfield GF(2^4) <= GF(2^12), so rank over GF(2^12) == exact GF(2^4)-rank! */
        if (mat_rank_gf(&F12, M, 3, 2) == 1) bad_base++;
    }
    uint32_t M_joint[6 * 2];
    memset(M_joint, 0, sizeof(M_joint));
    for (int r = 0; r < 3; r++) {
        M_joint[r * 2 + 0] = coord_f16[w][r];
        M_joint[(3 + r) * 2 + 1] = coord_f16[w][r];
    }
    int joint_f16_rk = mat_rank_gf(&F12, M_joint, 6, 2);
    printf("[CHECK 3C-Base: Base-Field Rotation Wall] GF(2^4) subset GF(2^12): %d/16 (100%%) challenges have ACTUAL GF(2^4)-col-rank=1 while joint GF(2^4)-rank=%d!\n",
           bad_base, joint_f16_rk);
    if (bad_base != 16 || joint_f16_rk != 2) exit(1);

    gf_free(&F8); gf_free(&F12);
}

/* ============================================================================
 * CHECK 4: EXHAUSTIVE Polynomial-Ring Weighted-Degree Skew-Cramer Line MCA over GF(2^12)[Z]!
 * Parameters: GF(2^12), n=2, s=6, N=12, k=3 (R=0.25, unique=0.375, Johnson=0.50),
 *   delta=0.50 (t=1, t_min=1), m_int=3, ell=1 (line u(Z) = u0 + Z*u1)!
 *   M_eq = 2*(6-3+1) = 8, D = 1*4 - 2 = 2, M_var = 4*2 + 2 = 10, Delta = 2!
 *   Weighted Z-degree budget: T = floor(3 * 1 * (2^2 - 1) / (2 * 1)) = floor(9/2) = 4!
 *   Unknowns: A_0 has (D+k-1)*(T+1) = 4*5 = 20; A_1,A_2,A_3 each have (T+1-1)+(T+1-2) = 4+3 = 7 -> 3*7 = 21!
 *   Total unknowns = 41 > Equations = M_eq * (T+1) = 8 * 5 = 40! (Exact excess = 1!!)
 *   Denominator degree: deg_Z(D_{k-1}) <= T*(2^3 - 1) = 4*7 = 28!
 *   Block-Moore 2x2 minor degree: <= (t+1)*2^t*(deg_sol + ell) = 2*2*(28+1) = 116 << 4096!
 * ============================================================================ */

typedef struct {
    int deg; /* -1 for zero */
    uint32_t c[256];
} Poly12;

static void p_trim(Poly12 *P) {
    while (P->deg >= 0 && P->c[P->deg] == 0) P->deg--;
}

static Poly12 p_zero(void) { Poly12 P; P.deg = -1; memset(P.c, 0, sizeof(P.c)); return P; }

static Poly12 p_add(const Poly12 *A, const Poly12 *B) {
    Poly12 R = p_zero();
    int d = (A->deg > B->deg) ? A->deg : B->deg;
    R.deg = d;
    for (int i = 0; i <= d; i++) {
        uint32_t a = (i <= A->deg) ? A->c[i] : 0;
        uint32_t b = (i <= B->deg) ? B->c[i] : 0;
        R.c[i] = a ^ b;
    }
    p_trim(&R);
    return R;
}

static Poly12 p_mul(const GF2m *F, const Poly12 *A, const Poly12 *B) {
    Poly12 R = p_zero();
    if (A->deg < 0 || B->deg < 0) return R;
    R.deg = A->deg + B->deg;
    for (int i = 0; i <= A->deg; i++) if (A->c[i]) {
        for (int j = 0; j <= B->deg; j++) if (B->c[j]) {
            R.c[i + j] ^= gmul(F, A->c[i], B->c[j]);
        }
    }
    p_trim(&R);
    return R;
}

static Poly12 p_sq(const GF2m *F, const Poly12 *A) {
    /* In char 2: (sum c_i Z^i)^2 = sum c_i^2 Z^{2i}!! */
    Poly12 R = p_zero();
    if (A->deg < 0) return R;
    R.deg = 2 * A->deg;
    for (int i = 0; i <= A->deg; i++) {
        R.c[2 * i] = gsq(F, A->c[i]);
    }
    p_trim(&R);
    return R;
}

static Poly12 p_scale(const GF2m *F, const Poly12 *A, uint32_t s) {
    Poly12 R = p_zero();
    if (A->deg < 0 || s == 0) return R;
    R.deg = A->deg;
    for (int i = 0; i <= A->deg; i++) R.c[i] = gmul(F, A->c[i], s);
    p_trim(&R);
    return R;
}

static uint32_t p_eval(const GF2m *F, const Poly12 *A, uint32_t z) {
    uint32_t res = 0;
    for (int i = A->deg; i >= 0; i--) res = gmul(F, res, z) ^ A->c[i];
    return res;
}

static void check4_skew_cramer_mca_gf12(int correlated_mode) {
    GF2m F;
    gf_init(&F, 12, 0x1053);
    const int n = 2, s = 6, k = 3, mint = 3, D = 2, T = 4;
    const uint32_t gamma = 2;
    uint32_t pts[2][6];
    uint32_t gp = 1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < s; j++) { pts[i][j] = gp; gp = gmul(&F, gp, gamma); }

    uint32_t u0[6][2], u1[6][2];
    if (!correlated_mode) {
        /* Far line: random u0, u1 (with rank distance > 1 from FGab generically!) */
        for (int j = 0; j < s; j++)
            for (int i = 0; i < n; i++) {
                u0[j][i] = (uint32_t)(rnd64() & F.mask);
                u1[j][i] = (uint32_t)(rnd64() & F.mask);
            }
    } else {
        /* Correlated line: u0 = C(f0) + e0, u1 = C(f1) + e1 sharing constant rank-1 kernel (col 0 clean, col 1 noisy)! */
        uint32_t f0[3] = {0x123, 0x456, 0x789}, f1[3] = {0xabc, 0xdef, 0x321};
        for (int j = 0; j < s; j++)
            for (int i = 0; i < n; i++) {
                u0[j][i] = eval_lin(&F, f0, k, pts[i][j]);
                u1[j][i] = eval_lin(&F, f1, k, pts[i][j]);
            }
        /* Add dense rank-1 noise sharing the SAME right-kernel vector (1, 1) -> col0 + col1 = 0 in error! */
        for (int j = 0; j < s; j++) {
            uint32_t e0 = (uint32_t)(rnd64() & F.mask);
            uint32_t e1 = (uint32_t)(rnd64() & F.mask);
            u0[j][0] ^= e0; u0[j][1] ^= e0;
            u1[j][0] ^= e1; u1[j][1] ^= e1;
        }
    }

    /* Build 40 x 41 weighted-degree interpolation matrix over GF(2^12)!
       Unknown layout (41 cols):
         A_0[t=0..3]: deg <= 4 (5 coeffs each -> 20 cols: 0..19)
         A_r[r=0..2]: t=0 has deg <= T-1=3 (4 coeffs), t=1 has deg <= T-2=2 (3 coeffs) -> 7 cols each -> 21 cols: 20..40!
       Equations: 8 pairs (i, j) * 5 powers Z^0..Z^4 = 40 rows! */
    int nrows = 40, ncols = 41;
    uint32_t *mat = (uint32_t *)calloc((size_t)(nrows * ncols), sizeof(uint32_t));
    int eq = 0;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j <= s - mint; j++) {
            /* A_0(pts[i][j], Z) */
            uint32_t xp = pts[i][j];
            for (int t = 0; t < D + k - 1; t++) {
                for (int d = 0; d <= T; d++) {
                    mat[(eq * (T + 1) + d) * ncols + (t * (T + 1) + d)] ^= xp;
                }
                xp = gsq(&F, xp);
            }
            /* A_r(u_{i, j+r}(Z), Z) */
            for (int r = 0; r < mint; r++) {
                int base = 20 + r * 7;
                /* t = 0: a_{r,0}(Z) * (u0 + Z*u1), deg a_{r,0} <= 3 */
                uint32_t y0 = u0[j + r][i], y1 = u1[j + r][i];
                for (int d = 0; d <= 3; d++) {
                    mat[(eq * (T + 1) + d) * ncols + (base + d)] ^= y0;
                    mat[(eq * (T + 1) + d + 1) * ncols + (base + d)] ^= y1;
                }
                /* t = 1: a_{r,1}(Z) * (u0^2 + Z^2*u1^2), deg a_{r,1} <= 2 */
                uint32_t y0sq = gsq(&F, y0), y1sq = gsq(&F, y1);
                for (int d = 0; d <= 2; d++) {
                    mat[(eq * (T + 1) + d) * ncols + (base + 4 + d)] ^= y0sq;
                    mat[(eq * (T + 1) + d + 2) * ncols + (base + 4 + d)] ^= y1sq;
                }
            }
            eq++;
        }
    }

    uint32_t sol[41];
    int nullity = nullspace_one_gf(&F, mat, nrows, ncols, sol);
    free(mat);
    if (nullity < 1) { fprintf(stderr, "No weighted-degree Z-interpolator!\n"); exit(1); }

    Poly12 A0[4], Ar[3][2];
    for (int t = 0; t < 4; t++) {
        A0[t] = p_zero(); A0[t].deg = 4;
        for (int d = 0; d <= 4; d++) A0[t].c[d] = sol[t * 5 + d];
        p_trim(&A0[t]);
    }
    for (int r = 0; r < 3; r++) {
        int base = 20 + r * 7;
        Ar[r][0] = p_zero(); Ar[r][0].deg = 3;
        for (int d = 0; d <= 3; d++) Ar[r][0].c[d] = sol[base + d];
        p_trim(&Ar[r][0]);
        Ar[r][1] = p_zero(); Ar[r][1].deg = 2;
        for (int d = 0; d <= 2; d++) Ar[r][1].c[d] = sol[base + 4 + d];
        p_trim(&Ar[r][1]);
    }

    /* Compute B_d(Z) = sum_r Ar[r][0](Z) * (gamma^{2^d})^r and c_{d, d-1}(Z) = sum_r Ar[r][1](Z) * (gamma^{2^d})^r */
    Poly12 B[3], C1[3];
    for (int d = 0; d < 3; d++) {
        uint32_t gd = gfrob(&F, gamma, d);
        B[d] = p_zero(); C1[d] = p_zero();
        uint32_t p = 1;
        for (int r = 0; r < 3; r++) {
            Poly12 tB = p_scale(&F, &Ar[r][0], p);
            Poly12 tC = p_scale(&F, &Ar[r][1], p);
            B[d] = p_add(&B[d], &tB);
            C1[d] = p_add(&C1[d], &tC);
            p = gmul(&F, p, gd);
        }
    }
    if (B[0].deg < 0 || B[1].deg < 0 || B[2].deg < 0) {
        printf("[CHECK 4 (%s)] Hit r>=1 (unexpected for generic)!\n", correlated_mode ? "CORR" : "FAR");
        exit(1);
    }

    /* Exact polynomial-ring back-substitution over GF(2^12)[Z]!
       f0 = A0[0] / B[0]
       f1 = (A0[1]*B[0]^2 + C1[1]*A0[0]^2) / (B[1]*B[0]^2)
       f2 = (A0[2]*B[1]^2*B[0]^4 + C1[2]*(A0[1]*B[0]^2 + C1[1]*A0[0]^2)^2) / (B[2]*B[1]^2*B[0]^4)
       Put all on common denominator D2 = B[2] * B[1]^2 * B[0]^4! */
    Poly12 B0_sq = p_sq(&F, &B[0]);
    Poly12 B0_4  = p_sq(&F, &B0_sq);
    Poly12 B1_sq = p_sq(&F, &B[1]);
    Poly12 D2 = p_mul(&F, &B[2], &B1_sq);
    D2 = p_mul(&F, &D2, &B0_4);

    /* N0_raw = A0[0], N1_raw = A0[1]*B0^2 + C1[1]*A0[0]^2 */
    Poly12 A0_0_sq = p_sq(&F, &A0[0]);
    Poly12 t1 = p_mul(&F, &A0[1], &B0_sq);
    Poly12 t2 = p_mul(&F, &C1[1], &A0_0_sq);
    Poly12 N1_raw = p_add(&t1, &t2);
    Poly12 N1_raw_sq = p_sq(&F, &N1_raw);
    Poly12 t3 = p_mul(&F, &A0[2], &B1_sq);
    t3 = p_mul(&F, &t3, &B0_4);
    Poly12 t4 = p_mul(&F, &C1[2], &N1_raw_sq);
    Poly12 N2 = p_add(&t3, &t4);

    /* Scale N0, N1 to common denominator D2:
       N0 = A0[0] * B[2] * B[1]^2 * B[0]^3  (wait: D2 / B[0] = B[2]*B[1]^2*B[0]^3!)
       N1 = N1_raw * B[2] * B[1] * B[0]^2   (D2 / D1 = B[2]*B[1]*B[0]^2!) */
    Poly12 B0_3 = p_mul(&F, &B0_sq, &B[0]);
    Poly12 N0 = p_mul(&F, &A0[0], &B[2]);
    N0 = p_mul(&F, &N0, &B1_sq);
    N0 = p_mul(&F, &N0, &B0_3);

    Poly12 N1 = p_mul(&F, &N1_raw, &B[2]);
    N1 = p_mul(&F, &N1, &B[1]);
    N1 = p_mul(&F, &N1, &B0_sq);

    /* Residual polynomial matrix E[j][i](Z) = N0*pt + N1*pt^2 + N2*pt^4 + D2*(u0 + Z*u1) */
    Poly12 E[6][2];
    int max_deg_E = -1;
    for (int j = 0; j < s; j++) {
        for (int i = 0; i < n; i++) {
            uint32_t x = pts[i][j], x2 = gsq(&F, x), x4 = gsq(&F, x2);
            Poly12 c0 = p_scale(&F, &N0, x);
            Poly12 c1 = p_scale(&F, &N1, x2);
            Poly12 c2 = p_scale(&F, &N2, x4);
            Poly12 cf = p_add(&c0, &c1);
            cf = p_add(&cf, &c2);
            Poly12 uz = p_zero(); uz.deg = 1; uz.c[0] = u0[j][i]; uz.c[1] = u1[j][i]; p_trim(&uz);
            Poly12 du = p_mul(&F, &D2, &uz);
            E[j][i] = p_add(&cf, &du);
            if (E[j][i].deg > max_deg_E) max_deg_E = E[j][i].deg;
        }
    }

    /* Check Block-Moore 2x2 minors M_2(E(Z)) (12 rows x 2 cols): rows 0..5 = E[j], rows 6..11 = E[j]^2! */
    int nonzero_minors = 0, max_minor_deg = -1;
    Poly12 Mrows[12][2];
    for (int j = 0; j < 6; j++) {
        Mrows[j][0] = E[j][0];     Mrows[j][1] = E[j][1];
        Mrows[j+6][0] = p_sq(&F, &E[j][0]); Mrows[j+6][1] = p_sq(&F, &E[j][1]);
    }
    Poly12 witness_minor = p_zero();
    for (int r1 = 0; r1 < 12; r1++) {
        for (int r2 = r1 + 1; r2 < 12; r2++) {
            Poly12 p1 = p_mul(&F, &Mrows[r1][0], &Mrows[r2][1]);
            Poly12 p2 = p_mul(&F, &Mrows[r1][1], &Mrows[r2][0]);
            Poly12 det = p_add(&p1, &p2);
            if (det.deg >= 0) {
                nonzero_minors++;
                if (det.deg > max_minor_deg) max_minor_deg = det.deg;
                if (witness_minor.deg < 0 || det.deg < witness_minor.deg) witness_minor = det;
            }
        }
    }

    /* EXHAUSTIVE scan across ALL 4,096 elements z in GF(2^12)!
       Check actual rank-1 proximity of u(z) to FGab (using direct Moore-syndrome / rank test)
       and compare against Theorem 1.2 polynomial-ring certificate! */
    int roots_D2 = 0, roots_minor = 0, actual_close = 0, uncovered_close = 0;
    for (int z = 0; z < 4096; z++) {
        uint32_t d2z = p_eval(&F, &D2, (uint32_t)z);
        if (d2z == 0) roots_D2++;
        if (witness_minor.deg >= 0 && p_eval(&F, &witness_minor, (uint32_t)z) == 0) roots_minor++;
        /* Check if the recovered codeword F(X, z) has rank-distance <= 1 to u(z) */
        if (d2z != 0) {
            uint32_t Ez[16][16];
            memset(Ez, 0, sizeof(Ez));
            for (int j = 0; j < s; j++)
                for (int i = 0; i < n; i++)
                    Ez[j][i] = p_eval(&F, &E[j][i], (uint32_t)z);
            int rk = col_rank_f2(&F, Ez, s, n);
            if (rk <= 1) {
                actual_close++;
                if (witness_minor.deg >= 0 && p_eval(&F, &witness_minor, (uint32_t)z) != 0) {
                    uncovered_close++;
                }
            }
        }
    }
    printf("[CHECK 4 (%s LINE, GF(2^12), ALL 4096 z)] deg(D2)=%d (<=28), deg(E)=%d (<=29), "
           "nonzero_BM_minors=%d/66, min_minor_deg=%d (<=116), roots(D2)=%d, roots(minor)=%d, "
           "actual_close(D2!=0)=%d, uncovered=%d\n",
           correlated_mode ? "CORRELATED" : "FAR       ",
           D2.deg, max_deg_E, nonzero_minors, witness_minor.deg,
           roots_D2, roots_minor, actual_close, uncovered_close);
    if (!correlated_mode) {
        if (D2.deg > 28 || max_deg_E > 29 || witness_minor.deg < 0 || witness_minor.deg > 116 || uncovered_close != 0) exit(1);
    } else {
        /* On correlated line: ALL 66 Block-Moore 2x2 minors MUST vanish identically over GF(2^12)[Z]! */
        if (nonzero_minors != 0 || actual_close != 4096 - roots_D2) exit(1);
    }
    gf_free(&F);
}

int main(void) {
    printf("========================================================================\n");
    printf("RANK-METRIC LIVE FOLDED-GABIDULIN & SKEW-CRAMER C ENGINE\n");
    printf("========================================================================\n\n");

    check1_block_moore_equivalence();
    printf("\n--- CHECK 2: Linear-Algebraic Folded Gabidulin Decoding Past (1-R)/2 & Johnson 1-sqrt(R) ---\n");
    check2_fgab_decoding( 8,       0x11dULL, 2,  4, 2, 2, 1, 100); /* delta=0.5000 = J */
    check2_fgab_decoding(12,      0x1053ULL, 2,  6, 3, 3, 1, 100); /* delta=0.5000 = J */
    check2_fgab_decoding(16,     0x1100bULL, 2,  7, 4, 3, 1, 100); /* delta=0.5000 > J=0.4655! */
    check2_fgab_decoding(24,   0x1000087ULL, 2, 10, 6, 3, 1,  50); /* delta=0.5000 > J=0.4523! (x^24+x^7+x^2+x+1 primitive!) */
    check2_fgab_decoding(24,   0x1000087ULL, 4,  6, 4, 3, 2,  50); /* delta=0.5000 > uniq=0.4167 (rank-2 error!) */
    check2_fgab_decoding(32, 0x100400007ULL, 3, 10, 4, 4, 2,  30); /* delta=0.6667 > J=0.6349! (rank-2 error out of 3!) */
    check2_fgab_decoding(32, 0x100400007ULL, 2, 14, 9, 4, 1,  30); /* delta=0.5000 > J=0.4331! (+0.0669 past J!) */
    check2b_adversarial_r1_collision();
    printf("\n--- CHECK 3: Exact Unconditional Obstructions 1A & 1C ---\n");
    check3_obstructions();
    printf("\n--- CHECK 4: EXHAUSTIVE Weighted-Degree Skew-Cramer Line MCA over GF(2^12)[Z] ---\n");
    check4_skew_cramer_mca_gf12(0); /* FAR line */
    check4_skew_cramer_mca_gf12(1); /* CORRELATED line */

    printf("\nALL OBJECTIVE 1 COMPILED-C CHECKS PASSED WITH 0 FAILURES!\n");
    return 0;
}
