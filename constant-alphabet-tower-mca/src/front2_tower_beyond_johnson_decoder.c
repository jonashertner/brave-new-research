/*
 * Front 2 Compiled-C Live Polynomial-Time Beyond-Johnson List Decoder
 * for Constant-Base-Field Unfolded GX13 Frobenius AG Subcodes on Garcia-Stichtenoth Towers:
 *
 *   Config 1: GS95 Level 3 / F_16 (GENUINE LEVEL-3 TOWER, 4-bit base field, g=57, N=240)
 *             m=16, e=118/240 (delta=0.4917 > delta_J(mu)=0.4836)
 *   Config 2: GS96 Level 2 / F_64 (6-bit base field, g=49, N=455)
 *             m=10, e=262/455 (delta=0.5758 > delta_J(mu)=0.5039) + 2-codeword adversarial injection! (Regime 1: gamma in F_64*)
 *   Config 3: GS95 Level 2 / F_64 (6-bit base field, g=28, N=511)
 *             m=10, r=73, d_H=55, e=312/511 (delta=0.6106 > delta_J(R_true)=0.5991 > delta_J(R_ag)=0.5382 > delta_J(mu)=0.4841!)
 *             STRICTLY PAST ALL THREE JOHNSON BOUNDS + 2-codeword adversarial injection!
 *   Config 4: GS95 Level 3 / F_64 (GENUINE LEVEL-3 TOWER, 6-bit base field, g=497, N=4032)
 *             m=6, e=2136/4032 (delta=0.5298 > delta_J(mu)=0.5120) + 2-codeword adversarial injection!
 *   Obstruction Check: Untwisted GS95 Level 3 / F_16 kernel explosion (dim ker(id + sigma) == K)!
 *
 * Build & run:
 *   cc -O3 -Wall -Wextra -Werror -pthread front2_tower_beyond_johnson_decoder.c -lm -o front2_tower_beyond_johnson_decoder
 *   cc -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pthread front2_tower_beyond_johnson_decoder.c -lm -o front2_tower_beyond_johnson_decoder_asan
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <assert.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
#include <arm_neon.h>
#endif

static inline size_t safe_sz(int n) {
    if (n <= 0) {
        fprintf(stderr, "FATAL: invalid allocation size %d\n", n);
        exit(1);
    }
    return (size_t)n;
}

/* ============================================================================
 * Small Base Field GF(2^b) (b = 4, 6, 8, 12, 18 -> supports up to F_{64^3}!)
 * ============================================================================ */

typedef struct {
    int m;
    int q;
    uint32_t poly;
    uint32_t *exp;
    int32_t *log;
    uint32_t *inv;
} GFSmall;

static void gf_small_init(GFSmall *F, int m) {
    static const uint32_t polys[19] = {
        [4] = 0x13u,
        [6] = 0x43u,
        [8] = 0x11Du,
        [12] = 0x1053u,
        [18] = 0x40081u /* x^18 + x^7 + 1 (primitive over F_2!) */
    };
    assert(m == 4 || m == 6 || m == 8 || m == 12 || m == 18);
    F->m = m;
    F->q = 1 << m;
    F->poly = polys[m];
    F->exp = (uint32_t *)calloc(safe_sz(2 * F->q), sizeof(uint32_t));
    F->log = (int32_t *)malloc(safe_sz(F->q) * sizeof(int32_t));
    F->inv = (uint32_t *)calloc(safe_sz(F->q), sizeof(uint32_t));
    assert(F->exp && F->log && F->inv);
    for (int i = 0; i < F->q; ++i) F->log[i] = -1;
    uint32_t x = 1;
    for (int i = 0; i < F->q - 1; ++i) {
        F->exp[i] = x;
        F->exp[i + F->q - 1] = x;
        F->log[x] = i;
        x <<= 1;
        if (x & (uint32_t)F->q) x ^= F->poly;
    }
    assert(x == 1);
    for (int a = 1; a < F->q; ++a) {
        F->inv[a] = F->exp[(F->q - 1) - F->log[a]];
    }
}

static void gf_small_free(GFSmall *F) {
    free(F->exp);
    free(F->log);
    free(F->inv);
}

static inline uint32_t gfs_mul(const GFSmall *F, uint32_t a, uint32_t b) {
    return (a == 0 || b == 0) ? 0u : F->exp[F->log[a] + F->log[b]];
}

static inline uint32_t gfs_inv(const GFSmall *F, uint32_t a) {
    assert(a != 0);
    return F->inv[a];
}

static inline uint32_t gfs_pow(const GFSmall *F, uint32_t a, int e) {
    if (e == 0) return 1u;
    if (a == 0) return 0u;
    int64_t idx = ((int64_t)F->log[a] * (int64_t)e) % (F->q - 1);
    if (idx < 0) idx += F->q - 1;
    return F->exp[idx];
}

/* ============================================================================
 * Multi-Word Binary Extension Field GF(2^B) (B <= 448, NW <= 7 uint64_t words)
 * ============================================================================ */

#define MAX_W 7

typedef struct {
    uint64_t w[MAX_W];
} BigGF;

typedef struct {
    int B;        /* total degree over F_2 */
    int nw;       /* (B + 63) / 64 <= MAX_W */
    int n_taps;   /* 2 for trinomial x^B + x^t0 + 1, 4 for pentanomial */
    int taps[4];  /* lower taps in descending order, ending with 0 */
    int b_base;   /* base field bits (4 or 6) */
    int r_ext;    /* B / b_base */
    BigGF emb[64]; /* exact embedding of F_{2^{b_base}} -> GF(2^B) */
} BigGFSpec;

static inline void bgf_zero(BigGF *a) {
    for (int i = 0; i < MAX_W; ++i) a->w[i] = 0;
}

static inline int bgf_is_zero(const BigGF *a, int nw) {
    uint64_t acc = 0;
    for (int i = 0; i < nw; ++i) acc |= a->w[i];
    return acc == 0;
}

static inline int bgf_eq(const BigGF *a, const BigGF *b, int nw) {
    uint64_t diff = 0;
    for (int i = 0; i < nw; ++i) diff |= (a->w[i] ^ b->w[i]);
    return diff == 0;
}

static inline void bgf_xor_inplace(BigGF *dst, const BigGF *src, int nw) {
    for (int i = 0; i < nw; ++i) dst->w[i] ^= src->w[i];
}

static inline void clmul64(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
#if defined(__aarch64__) && defined(__ARM_FEATURE_CRYPTO)
    poly128_t p = vmull_p64((poly64_t)a, (poly64_t)b);
    *lo = (uint64_t)p;
    *hi = (uint64_t)(p >> 64);
#else
    /* Fast portable 4-bit window carry-less multiply (no ISA extensions needed) */
    uint64_t tab[16];
    uint64_t a1 = a << 1, a2 = a << 2, a3 = a << 3;
    uint64_t h1 = a >> 63, h2 = a >> 62, h3 = a >> 61;
    uint64_t htab[16];
    tab[0] = 0; htab[0] = 0;
    tab[1] = a; htab[1] = 0;
    tab[2] = a1; htab[2] = h1;
    tab[3] = a ^ a1; htab[3] = h1;
    tab[4] = a2; htab[4] = h2;
    tab[5] = a ^ a2; htab[5] = h2;
    tab[6] = a1 ^ a2; htab[6] = h1 ^ h2;
    tab[7] = a ^ a1 ^ a2; htab[7] = h1 ^ h2;
    tab[8] = a3; htab[8] = h3;
    tab[9] = a ^ a3; htab[9] = h3;
    tab[10] = a1 ^ a3; htab[10] = h1 ^ h3;
    tab[11] = a ^ a1 ^ a3; htab[11] = h1 ^ h3;
    tab[12] = a2 ^ a3; htab[12] = h2 ^ h3;
    tab[13] = a ^ a2 ^ a3; htab[13] = h2 ^ h3;
    tab[14] = a1 ^ a2 ^ a3; htab[14] = h1 ^ h2 ^ h3;
    tab[15] = a ^ a1 ^ a2 ^ a3; htab[15] = h1 ^ h2 ^ h3;

    uint64_t l = tab[b & 15ULL];
    uint64_t h = htab[b & 15ULL];
    for (int sh = 4; sh < 64; sh += 4) {
        uint64_t nib = (b >> sh) & 15ULL;
        if (nib) {
            uint64_t tl = tab[nib];
            uint64_t th = htab[nib];
            l ^= (tl << sh);
            h ^= (tl >> (64 - sh)) ^ (th << sh);
        }
    }
    *lo = l;
    *hi = h;
#endif
}

static inline void xor_shifted_word(uint64_t *prod, uint64_t val, int bit_pos) {
    int wi = bit_pos >> 6;
    int bi = bit_pos & 63;
    prod[wi] ^= (val << bi);
    if (bi > 0) prod[wi + 1] ^= (val >> (64 - bi));
}

static void bgf_reduce(const BigGFSpec *S, uint64_t prod[2 * MAX_W + 2], BigGF *out) {
    int B = S->B;
    int nw = S->nw;
    int top_w = 2 * nw - 1;
    /* Reduce word-by-word from top_w down to nw-1 (strictly above bit B-1) */
    for (int i = top_w; i >= nw; --i) {
        uint64_t v = prod[i];
        if (!v) continue;
        prod[i] = 0;
        int base_bit = i * 64 - B;
        for (int t = 0; t < S->n_taps; ++t) {
            xor_shifted_word(prod, v, base_bit + S->taps[t]);
        }
    }
    /* Reduce the high bits of word nw-1 (bits >= B) */
    int rem_bits = B - (nw - 1) * 64;
    if (rem_bits < 64) {
        uint64_t hi = prod[nw - 1] >> rem_bits;
        if (hi) {
            prod[nw - 1] &= ((1ULL << rem_bits) - 1ULL);
            for (int t = 0; t < S->n_taps; ++t) {
                xor_shifted_word(prod, hi, S->taps[t]);
            }
            /* One more check in case tap overflowed rem_bits (never happens when tap < B - 64, safe anyway) */
            hi = prod[nw - 1] >> rem_bits;
            if (hi) {
                prod[nw - 1] &= ((1ULL << rem_bits) - 1ULL);
                for (int t = 0; t < S->n_taps; ++t) {
                    xor_shifted_word(prod, hi, S->taps[t]);
                }
            }
        }
    }
    bgf_zero(out);
    for (int i = 0; i < nw; ++i) out->w[i] = prod[i];
}

static void bgf_mul(const BigGFSpec *S, const BigGF *a, const BigGF *b, BigGF *out) {
    uint64_t prod[2 * MAX_W + 2];
    int nw = S->nw;
    for (int i = 0; i < 2 * nw + 2; ++i) prod[i] = 0;
    for (int i = 0; i < nw; ++i) {
        uint64_t ai = a->w[i];
        if (!ai) continue;
        for (int j = 0; j < nw; ++j) {
            uint64_t bj = b->w[j];
            if (!bj) continue;
            uint64_t lo, hi;
            clmul64(ai, bj, &lo, &hi);
            prod[i + j] ^= lo;
            prod[i + j + 1] ^= hi;
        }
    }
    bgf_reduce(S, prod, out);
}

static void bgf_sqr(const BigGFSpec *S, const BigGF *a, BigGF *out) {
    uint64_t prod[2 * MAX_W + 2];
    int nw = S->nw;
    for (int i = 0; i < 2 * nw + 2; ++i) prod[i] = 0;
    for (int i = 0; i < nw; ++i) {
        uint64_t ai = a->w[i];
        if (!ai) continue;
        uint64_t lo, hi;
        clmul64(ai, ai, &lo, &hi);
        prod[2 * i] ^= lo;
        prod[2 * i + 1] ^= hi;
    }
    bgf_reduce(S, prod, out);
}

static void bgf_frob(const BigGFSpec *S, const BigGF *a, int steps, BigGF *out) {
    BigGF cur = *a;
    int total_sq = (steps * S->b_base) % S->B;
    for (int i = 0; i < total_sq; ++i) {
        BigGF nxt;
        bgf_sqr(S, &cur, &nxt);
        cur = nxt;
    }
    *out = cur;
}

static int poly_deg_words(const uint64_t *p, int nw) {
    for (int i = nw - 1; i >= 0; --i) {
        if (p[i]) return i * 64 + (63 - __builtin_clzll(p[i]));
    }
    return -1;
}

static void bgf_inv(const BigGFSpec *S, const BigGF *a, BigGF *out) {
    /* Exact binary Extended Euclidean Algorithm in F_2[x] mod P_B(x) */
    int nw = S->nw + 1;
    uint64_t u[MAX_W + 1], v[MAX_W + 1], g1[MAX_W + 1], g2[MAX_W + 1];
    memset(u, 0, sizeof(u));
    memset(v, 0, sizeof(v));
    memset(g1, 0, sizeof(g1));
    memset(g2, 0, sizeof(g2));
    for (int i = 0; i < S->nw; ++i) u[i] = a->w[i];
    /* v = P_B(x) */
    v[S->B >> 6] |= (1ULL << (S->B & 63));
    for (int t = 0; t < S->n_taps; ++t) v[S->taps[t] >> 6] |= (1ULL << (S->taps[t] & 63));
    g1[0] = 1ULL;

    int du = poly_deg_words(u, nw);
    int dv = S->B;
    assert(du >= 0);

    while (du > 0) {
        if (du < dv) {
            for (int i = 0; i < nw; ++i) {
                uint64_t tmp = u[i]; u[i] = v[i]; v[i] = tmp;
                tmp = g1[i]; g1[i] = g2[i]; g2[i] = tmp;
            }
            int td = du; du = dv; dv = td;
        }
        int sh = du - dv;
        int ws = sh >> 6, bs = sh & 63;
        for (int i = nw - 1; i >= ws; --i) {
            uint64_t val_v = v[i - ws] << bs;
            uint64_t val_g = g2[i - ws] << bs;
            if (bs > 0 && i - ws - 1 >= 0) {
                val_v |= v[i - ws - 1] >> (64 - bs);
                val_g |= g2[i - ws - 1] >> (64 - bs);
            }
            u[i] ^= val_v;
            g1[i] ^= val_g;
        }
        du = poly_deg_words(u, nw);
    }
    assert(du == 0 && u[0] == 1ULL);
    /* Reduce g1 mod P_B(x) (at most 1 bit overflow) */
    uint64_t prod[2 * MAX_W + 2];
    memset(prod, 0, sizeof(prod));
    for (int i = 0; i < nw; ++i) prod[i] = g1[i];
    bgf_reduce(S, prod, out);
}

static void bgf_spec_init(BigGFSpec *S, int B, int n_taps, const int *taps, const GFSmall *Fbase) {
    memset(S, 0, sizeof(*S));
    S->B = B;
    S->nw = (B + 63) / 64;
    assert(S->nw <= MAX_W);
    S->n_taps = n_taps;
    for (int i = 0; i < n_taps; ++i) S->taps[i] = taps[i];
    S->b_base = Fbase->m;
    assert(B % Fbase->m == 0);
    S->r_ext = B / Fbase->m;

    /* Find exact subfield generator alpha in GF(2^B) satisfying Fbase->poly(alpha) == 0! */
    /* Raise candidate g to (2^B - 1) / (2^b - 1) = sum_{j=0}^{r-1} 2^{b*j} -> guaranteed in F_{2^b}! */
    BigGF alpha;
    bgf_zero(&alpha);
    int found = 0;
    for (uint64_t cand = 2; cand < 256 && !found; ++cand) {
        BigGF g;
        bgf_zero(&g);
        g.w[0] = cand;
        /* acc = prod_{j=0}^{r-1} g^{2^{b*j}} */
        BigGF acc, pwr = g;
        bgf_zero(&acc);
        acc.w[0] = 1ULL;
        for (int j = 0; j < S->r_ext; ++j) {
            BigGF tmp;
            bgf_mul(S, &acc, &pwr, &tmp);
            acc = tmp;
            bgf_frob(S, &pwr, 1, &tmp);
            pwr = tmp;
        }
        /* Check if acc has exact minimal polynomial Fbase->poly! */
        BigGF cur, eval;
        bgf_zero(&cur); cur.w[0] = 1ULL;
        bgf_zero(&eval);
        for (int deg = 0; deg <= Fbase->m; ++deg) {
            if ((Fbase->poly >> deg) & 1u) bgf_xor_inplace(&eval, &cur, S->nw);
            BigGF nxt;
            bgf_mul(S, &cur, &acc, &nxt);
            cur = nxt;
        }
        if (bgf_is_zero(&eval, S->nw)) {
            alpha = acc;
            found = 1;
        }
    }
    assert(found);

    /* Build embedding table emb[0..q-1] */
    BigGF apows[8];
    bgf_zero(&apows[0]); apows[0].w[0] = 1ULL;
    for (int j = 1; j < Fbase->m; ++j) bgf_mul(S, &apows[j - 1], &alpha, &apows[j]);
    for (int x = 0; x < Fbase->q; ++x) {
        bgf_zero(&S->emb[x]);
        for (int bit = 0; bit < Fbase->m; ++bit) {
            if ((x >> bit) & 1) bgf_xor_inplace(&S->emb[x], &apows[bit], S->nw);
        }
    }
    /* Verify embedding is a field homomorphism & fixed by Frobenius sigma! */
    for (int a = 1; a < Fbase->q; a += 7) {
        BigGF f_a;
        bgf_frob(S, &S->emb[a], 1, &f_a);
        assert(bgf_eq(&f_a, &S->emb[a], S->nw));
        for (int b = 1; b < Fbase->q; b += 11) {
            BigGF prod;
            bgf_mul(S, &S->emb[a], &S->emb[b], &prod);
            assert(bgf_eq(&prod, &S->emb[gfs_mul(Fbase, (uint32_t)a, (uint32_t)b)], S->nw));
        }
    }
    /* Verify x = 2 has exact Frobenius order r_ext! */
    BigGF x_el, x_cur;
    bgf_zero(&x_el); x_el.w[0] = 2ULL;
    x_cur = x_el;
    for (int s = 1; s < S->r_ext; ++s) {
        BigGF nxt;
        bgf_frob(S, &x_cur, 1, &nxt);
        x_cur = nxt;
        assert(!bgf_eq(&x_cur, &x_el, S->nw));
    }
    BigGF x_fin;
    bgf_frob(S, &x_cur, 1, &x_fin);
    assert(bgf_eq(&x_fin, &x_el, S->nw));
}

/* ============================================================================
 * Multi-Threaded RREF Nullvector Finder over BigGF (for large N = 4032!)
 * ============================================================================ */

typedef struct {
    const BigGFSpec *S;
    BigGF *mat;
    int nrows;
    int ncols;
    int piv_row;
    int piv_col;
    int row_start;
    int row_end;
} RrefJob;

static void *rref_worker(void *arg) {
    RrefJob *job = (RrefJob *)arg;
    const BigGFSpec *S = job->S;
    int nw = S->nw;
    int ncols = job->ncols;
    int pr = job->piv_row;
    int pc = job->piv_col;
    const BigGF *row_p = &job->mat[(size_t)pr * (size_t)ncols];
    for (int i = job->row_start; i < job->row_end; ++i) {
        if (i == pr) continue;
        BigGF *row_i = &job->mat[(size_t)i * (size_t)ncols];
        BigGF fac = row_i[pc];
        if (bgf_is_zero(&fac, nw)) continue;
        bgf_zero(&row_i[pc]);
        for (int j = pc + 1; j < ncols; ++j) {
            if (!bgf_is_zero(&row_p[j], nw)) {
                BigGF prod;
                bgf_mul(S, &fac, &row_p[j], &prod);
                bgf_xor_inplace(&row_i[j], &prod, nw);
            }
        }
    }
    return NULL;
}

static int find_nullvector_biggf(const BigGFSpec *S, BigGF *mat, int nrows, int ncols, BigGF *sol_out, int n_threads) {
    int nw = S->nw;
    int *piv_cols = (int *)malloc(safe_sz(nrows) * sizeof(int));
    int *is_piv = (int *)calloc(safe_sz(ncols), sizeof(int));
    assert(piv_cols && is_piv);
    int r = 0;

    pthread_t th[8];
    RrefJob jobs[8];
    if (n_threads > 8) n_threads = 8;
    if (n_threads < 1) n_threads = 1;

    for (int c = 0; c < ncols && r < nrows; ++c) {
        int piv = -1;
        for (int i = r; i < nrows; ++i) {
            if (!bgf_is_zero(&mat[(size_t)i * (size_t)ncols + c], nw)) {
                piv = i;
                break;
            }
        }
        if (piv == -1) continue;
        if (piv != r) {
            BigGF *r1 = &mat[(size_t)r * (size_t)ncols];
            BigGF *r2 = &mat[(size_t)piv * (size_t)ncols];
            for (int j = c; j < ncols; ++j) {
                BigGF tmp = r1[j]; r1[j] = r2[j]; r2[j] = tmp;
            }
        }
        BigGF *row_r = &mat[(size_t)r * (size_t)ncols];
        BigGF inv_p;
        bgf_inv(S, &row_r[c], &inv_p);
        bgf_zero(&row_r[c]);
        row_r[c].w[0] = 1ULL;
        for (int j = c + 1; j < ncols; ++j) {
            if (!bgf_is_zero(&row_r[j], nw)) {
                BigGF tmp;
                bgf_mul(S, &row_r[j], &inv_p, &tmp);
                row_r[j] = tmp;
            }
        }
        /* Eliminate rows r+1..nrows-1 (upper-triangular first! Then back-substitute for 2x speedup!) */
        int rem_rows = nrows - (r + 1);
        if (n_threads > 1 && rem_rows >= 64) {
            int chunk = (rem_rows + n_threads - 1) / n_threads;
            int launched = 0;
            for (int t = 0; t < n_threads; ++t) {
                int rs = r + 1 + t * chunk;
                int re = rs + chunk;
                if (rs >= nrows) break;
                if (re > nrows) re = nrows;
                jobs[t] = (RrefJob){S, mat, nrows, ncols, r, c, rs, re};
                int rc = pthread_create(&th[t], NULL, rref_worker, &jobs[t]);
                assert(rc == 0);
                launched++;
            }
            for (int t = 0; t < launched; ++t) pthread_join(th[t], NULL);
        } else {
            RrefJob single = {S, mat, nrows, ncols, r, c, r + 1, nrows};
            rref_worker(&single);
        }
        piv_cols[r] = c;
        is_piv[c] = 1;
        r++;
    }

    /* Pick first free column (there must be >= 1 since ncols > nrows) */
    int free_c = -1;
    for (int c = 0; c < ncols; ++c) {
        if (!is_piv[c]) {
            free_c = c;
            break;
        }
    }
    assert(free_c != -1);

    for (int c = 0; c < ncols; ++c) bgf_zero(&sol_out[c]);
    sol_out[free_c].w[0] = 1ULL;
    /* Back-substitute from row r-1 down to 0 */
    for (int i = r - 1; i >= 0; --i) {
        int pc = piv_cols[i];
        BigGF acc;
        bgf_zero(&acc);
        const BigGF *row_i = &mat[(size_t)i * (size_t)ncols];
        for (int j = pc + 1; j < ncols; ++j) {
            if (!bgf_is_zero(&row_i[j], nw) && !bgf_is_zero(&sol_out[j], nw)) {
                BigGF prod;
                bgf_mul(S, &row_i[j], &sol_out[j], &prod);
                bgf_xor_inplace(&acc, &prod, nw);
            }
        }
        sol_out[pc] = acc;
    }

    free(piv_cols);
    free(is_piv);
    return r;
}

/* ============================================================================
 * Small-Field Linear Algebra (over F_{q_0}, for P_0 echelon, H_a design, & Step 2)
 * ============================================================================ */

static int rref_small(const GFSmall *F, uint32_t *mat, int nrows, int ncols, int *piv_cols) {
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; ++c) {
        int piv = -1;
        for (int i = r; i < nrows; ++i) {
            if (mat[i * ncols + c] != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = c; j < ncols; ++j) {
                uint32_t tmp = mat[r * ncols + j];
                mat[r * ncols + j] = mat[piv * ncols + j];
                mat[piv * ncols + j] = tmp;
            }
        }
        uint32_t inv_p = gfs_inv(F, mat[r * ncols + c]);
        for (int j = c; j < ncols; ++j) {
            if (mat[r * ncols + j]) mat[r * ncols + j] = gfs_mul(F, mat[r * ncols + j], inv_p);
        }
        for (int i = 0; i < nrows; ++i) {
            if (i != r && mat[i * ncols + c] != 0) {
                uint32_t fac = mat[i * ncols + c];
                for (int j = c; j < ncols; ++j) {
                    if (mat[r * ncols + j]) {
                        mat[i * ncols + j] ^= gfs_mul(F, fac, mat[r * ncols + j]);
                    }
                }
            }
        }
        if (piv_cols) piv_cols[r] = c;
        r++;
    }
    return r;
}

/* ============================================================================
 * Coordinate Map: GF(2^B) <-> F_{q_0}^r using F_{q_0}-basis {1, x, x^2, ..., x^{r-1}}
 * ============================================================================ */

typedef struct {
    int r;
    int B;
    /* Forward map: basis_el[u] = x^u in GF(2^B) (for u = 0..r-1) */
    BigGF *basis_el;
    /* Inverse map over F_2: B x B bitmatrix converting bit-vector of BigGF -> r coordinates in F_{q_0}!
     * Specifically, inv_bits[row] (row = 0..B-1) is a BigGF mask such that parity(a & inv_bits[row])
     * gives bit (row % b) of coordinate (row / b) in F_{q_0}! */
    BigGF *inv_bits;
} CoordMap;

static void coord_map_init(CoordMap *CM, const BigGFSpec *S, const GFSmall *Fbase) {
    int r = S->r_ext;
    int B = S->B;
    int b = Fbase->m;
    int nw = S->nw;
    CM->r = r;
    CM->B = B;
    CM->basis_el = (BigGF *)calloc(safe_sz(r), sizeof(BigGF));
    CM->inv_bits = (BigGF *)calloc(safe_sz(B), sizeof(BigGF));
    assert(CM->basis_el && CM->inv_bits);

    BigGF x_el;
    bgf_zero(&x_el); x_el.w[0] = 2ULL;
    bgf_zero(&CM->basis_el[0]); CM->basis_el[0].w[0] = 1ULL;
    for (int u = 1; u < r; ++u) bgf_mul(S, &CM->basis_el[u - 1], &x_el, &CM->basis_el[u]);

    /* Build B x B binary matrix M whose column col = u*b + bit is emb[1 << bit] * x^u! */
    /* Invert M over F_2 using Gauss-Jordan -> rows of M^{-1} are CM->inv_bits! */
    BigGF *M = (BigGF *)calloc(safe_sz(B), sizeof(BigGF));
    BigGF *Inv = (BigGF *)calloc(safe_sz(B), sizeof(BigGF));
    assert(M && Inv);

    for (int u = 0; u < r; ++u) {
        for (int bit = 0; bit < b; ++bit) {
            int col = u * b + bit;
            BigGF prod;
            bgf_mul(S, &S->emb[1 << bit], &CM->basis_el[u], &prod);
            for (int row = 0; row < B; ++row) {
                if ((prod.w[row >> 6] >> (row & 63)) & 1ULL) {
                    M[row].w[col >> 6] |= (1ULL << (col & 63));
                }
            }
        }
    }
    for (int i = 0; i < B; ++i) Inv[i].w[i >> 6] |= (1ULL << (i & 63));

    for (int c = 0; c < B; ++c) {
        int piv = -1;
        for (int i = c; i < B; ++i) {
            if ((M[i].w[c >> 6] >> (c & 63)) & 1ULL) { piv = i; break; }
        }
        assert(piv != -1);
        if (piv != c) {
            BigGF t1 = M[c]; M[c] = M[piv]; M[piv] = t1;
            BigGF t2 = Inv[c]; Inv[c] = Inv[piv]; Inv[piv] = t2;
        }
        for (int i = 0; i < B; ++i) {
            if (i != c && ((M[i].w[c >> 6] >> (c & 63)) & 1ULL)) {
                bgf_xor_inplace(&M[i], &M[c], nw);
                bgf_xor_inplace(&Inv[i], &Inv[c], nw);
            }
        }
    }
    memcpy(CM->inv_bits, Inv, (size_t)B * sizeof(BigGF));
    free(M);
    free(Inv);

    /* Self-test roundtrip */
    BigGF test;
    bgf_zero(&test);
    test.w[0] = 0x123456789ABCDEF1ULL;
    if (nw > 1) test.w[1] = 0xFEDCBA9876543210ULL & ((B >= 128) ? ~0ULL : ((1ULL << (B - 64)) - 1ULL));
    BigGF recon;
    bgf_zero(&recon);
    for (int u = 0; u < r; ++u) {
        uint32_t cu = 0;
        for (int bit = 0; bit < b; ++bit) {
            int row = u * b + bit;
            uint64_t par = 0;
            for (int wi = 0; wi < nw; ++wi) par ^= (test.w[wi] & CM->inv_bits[row].w[wi]);
            if (__builtin_parityll(par)) cu |= (1u << bit);
        }
        BigGF term;
        bgf_mul(S, &S->emb[cu], &CM->basis_el[u], &term);
        bgf_xor_inplace(&recon, &term, nw);
    }
    assert(bgf_eq(&test, &recon, nw));
}

static void coord_map_free(CoordMap *CM) {
    free(CM->basis_el);
    free(CM->inv_bits);
}

static void biggf_to_coords(const CoordMap *CM, const BigGFSpec *S, const BigGF *a, uint32_t *out_coords) {
    int b = S->b_base;
    int nw = S->nw;
    for (int u = 0; u < CM->r; ++u) {
        uint32_t cu = 0;
        for (int bit = 0; bit < b; ++bit) {
            int row = u * b + bit;
            uint64_t par = 0;
            for (int wi = 0; wi < nw; ++wi) par ^= (a->w[wi] & CM->inv_bits[row].w[wi]);
            if (__builtin_parityll(par)) cu |= (1u << bit);
        }
        out_coords[u] = cu;
    }
}

static void coords_to_biggf(const CoordMap *CM, const BigGFSpec *S, const uint32_t *coords, BigGF *out) {
    bgf_zero(out);
    for (int u = 0; u < CM->r; ++u) {
        if (coords[u]) {
            BigGF term;
            bgf_mul(S, &S->emb[coords[u]], &CM->basis_el[u], &term);
            bgf_xor_inplace(out, &term, S->nw);
        }
    }
}

/* ============================================================================
 * Explicit Conjugate-Disjoint Folded-Wronskian Subspace Design (H_0..H_{K-1})
 * ============================================================================ */

static void build_subspace_design(
    const GFSmall *Fbase,
    int e_aux,
    int r_ext,
    int K_dim,
    int t_vanish,
    uint32_t *H_coords_out, /* K_dim * d_H * r_ext entries in Fbase */
    int *d_H_out,
    int *e_gam_out,
    int *e1_out
) {
    int d_H = r_ext - e_aux * t_vanish;
    assert(d_H >= 1);
    *d_H_out = d_H;

    GFSmall Faux;
    gf_small_init(&Faux, Fbase->m * e_aux);
    int ord = Faux.q - 1;

    /* Find exact embedding of Fbase into Faux! */
    int step_sub = ord / (Fbase->q - 1);
    uint32_t emb_aux[64];
    emb_aux[0] = 0;
    int found_sub = 0;
    for (int k = 1; k < Fbase->q && !found_sub; ++k) {
        uint32_t cand = Faux.exp[(k * step_sub) % ord];
        /* Check Fbase->poly(cand) == 0 in Faux */
        uint32_t eval = 0, pwr = 1;
        for (int deg = 0; deg <= Fbase->m; ++deg) {
            if ((Fbase->poly >> deg) & 1u) eval ^= pwr;
            pwr = gfs_mul(&Faux, pwr, cand);
        }
        if (eval == 0) {
            for (int x = 0; x < Fbase->q; ++x) {
                uint32_t v = 0, p2 = 1;
                for (int bit = 0; bit < Fbase->m; ++bit) {
                    if ((x >> bit) & 1) v ^= p2;
                    p2 = gfs_mul(&Faux, p2, cand);
                }
                emb_aux[x] = v;
            }
            found_sub = 1;
        }
    }
    assert(found_sub);

    /* Build Fbase-coordinate extraction map for Faux using basis {1, zeta, ..., zeta^{e_aux-1}} */
    /* Solve linear system over F_2 of size (b*e_aux) x (b*e_aux) */
    int b = Fbase->m;
    int B_aux = b * e_aux;
    uint32_t M_bin[24], Inv_bin[24];
    memset(M_bin, 0, sizeof(M_bin));
    memset(Inv_bin, 0, sizeof(Inv_bin));
    for (int u = 0; u < e_aux; ++u) {
        uint32_t gu = Faux.exp[u];
        for (int bit = 0; bit < b; ++bit) {
            int col = u * b + bit;
            uint32_t prod = gfs_mul(&Faux, emb_aux[1 << bit], gu);
            for (int row = 0; row < B_aux; ++row) {
                if ((prod >> row) & 1u) M_bin[row] |= (1u << col);
            }
        }
    }
    for (int i = 0; i < B_aux; ++i) Inv_bin[i] = (1u << i);
    for (int c = 0; c < B_aux; ++c) {
        int piv = -1;
        for (int i = c; i < B_aux; ++i) {
            if ((M_bin[i] >> c) & 1u) { piv = i; break; }
        }
        assert(piv != -1);
        if (piv != c) {
            uint32_t t1 = M_bin[c]; M_bin[c] = M_bin[piv]; M_bin[piv] = t1;
            uint32_t t2 = Inv_bin[c]; Inv_bin[c] = Inv_bin[piv]; Inv_bin[piv] = t2;
        }
        for (int i = 0; i < B_aux; ++i) {
            if (i != c && ((M_bin[i] >> c) & 1u)) {
                M_bin[i] ^= M_bin[c];
                Inv_bin[i] ^= Inv_bin[c];
            }
        }
    }

    /*
     * Theorem A2 Part 2b Repaired Generator Selection:
     * Choose smallest divisor e_gam | e_aux with q_0^{e_gam} - 1 >= r_ext, and take gamma
     * primitive in F_{q_0^{e_gam}}^* <= F_{q_0^{e_aux}}^* (step_gam = ord / (q_0^{e_gam} - 1)):
     *   - Regime 1 (r_ext <= q_0 - 1): e_gam = 1, gamma in BASE FIELD F_{q_0}^*, e_1 = e_aux!
     *     Pack K_dim blocks inside distinct full-size Gal(F_{q_0^{e_aux}}/F_{q_0})-orbits of F_{q_0}^*-cosets.
     *   - Regime 2 (r_ext > q_0 - 1): e_gam > 1, e_1 = e_aux / e_gam (with e_1 = 1 when e_gam = e_aux).
     */
    int e_gam = e_aux;
    for (int d = 1; d <= e_aux; ++d) {
        if (e_aux % d != 0) continue;
        int64_t ord_sub = 1;
        for (int i = 0; i < d; ++i) ord_sub *= Fbase->q;
        ord_sub -= 1;
        if (ord_sub >= r_ext) {
            e_gam = d;
            break;
        }
    }
    int64_t ord_gam_64 = 1;
    for (int i = 0; i < e_gam; ++i) ord_gam_64 *= Fbase->q;
    ord_gam_64 -= 1;
    assert(ord_gam_64 >= r_ext && ord % (int)ord_gam_64 == 0);
    int step_gam = ord / (int)ord_gam_64;
    int e1 = e_aux / e_gam;
    *e_gam_out = e_gam;
    *e1_out = e1;

    /* Certify gamma = Faux.exp[step_gam] is fixed by Gal(F_{q_0^{e_aux}} / F_{q_0^{e_gam}}) and has order >= r_ext! */
    uint32_t gamma_el = Faux.exp[step_gam % ord];
    uint32_t gam_frob = gamma_el;
    for (int i = 0; i < e_gam; ++i) gam_frob = gfs_pow(&Faux, gam_frob, Fbase->q);
    assert(gam_frob == gamma_el);
    {
        uint32_t gp = gamma_el;
        for (int j = 1; j < r_ext; ++j) {
            assert(gp != 1u);
            gp = gfs_mul(&Faux, gp, gamma_el);
        }
    }

    uint8_t *used = (uint8_t *)calloc(safe_sz(ord), 1);
    int *starts = (int *)malloc(safe_sz(K_dim) * sizeof(int));
    int *temp_idx = (int *)malloc(safe_sz(e_aux) * safe_sz(t_vanish) * sizeof(int));
    assert(used && starts && temp_idx);
    int picked = 0;

    if (e_gam == 1) {
        /* Regime 1: Enumerate full-size Gal(F_{q_0^{e_aux}}/F_{q_0})-orbits of F_{q_0}^*-cosets! */
        assert(t_vanish <= Fbase->q - 1);
        int per_coset = (Fbase->q - 1) / t_vanish;
        uint8_t *coset_used = (uint8_t *)calloc(safe_sz(step_sub), 1);
        assert(coset_used);
        for (int c = 1; c < step_sub && picked < K_dim; ++c) {
            if (coset_used[c]) continue;
            int orb_c[16];
            int cur_c = c;
            int full = 1;
            for (int tau = 0; tau < e_aux; ++tau) {
                if (coset_used[cur_c]) { full = 0; break; }
                for (int prev = 0; prev < tau; ++prev) {
                    if (orb_c[prev] == cur_c) { full = 0; break; }
                }
                if (!full) break;
                orb_c[tau] = cur_c;
                cur_c = (int)(((int64_t)cur_c * Fbase->q) % step_sub);
            }
            if (!full) continue;
            for (int tau = 0; tau < e_aux; ++tau) coset_used[orb_c[tau]] = 1;
            for (int k = 0; k < per_coset && picked < K_dim; ++k) {
                int s = (c + k * t_vanish * step_sub) % ord;
                /* Explicitly verify all e_aux * t_vanish conjugate roots are unused & pairwise distinct! */
                int n_temp = 0;
                for (int j = 0; j < t_vanish; ++j) {
                    int e0 = (int)(((int64_t)s + (int64_t)j * step_gam) % ord);
                    int cur = e0;
                    for (int tau = 0; tau < e_aux; ++tau) {
                        assert(!used[cur]);
                        for (int prev = 0; prev < n_temp; ++prev) assert(temp_idx[prev] != cur);
                        temp_idx[n_temp++] = cur;
                        cur = (int)(((int64_t)cur * Fbase->q) % ord);
                    }
                }
                for (int u = 0; u < n_temp; ++u) used[temp_idx[u]] = 1;
                starts[picked++] = s;
            }
        }
        free(coset_used);
    } else {
        /* Regime 2: Greedily pick K_dim conjugate-disjoint blocks (alpha_a * gamma^j) in Faux*! */
        for (int s = 1; s < ord && picked < K_dim; ++s) {
            int ok = 1;
            int n_temp = 0;
            for (int j = 0; j < t_vanish && ok; ++j) {
                int e0 = (int)(((int64_t)s + (int64_t)j * step_gam) % ord);
                int cur = e0;
                for (int tau = 0; tau < e_aux; ++tau) {
                    if (used[cur]) { ok = 0; break; }
                    for (int prev = 0; prev < n_temp; ++prev) {
                        if (temp_idx[prev] == cur) { ok = 0; break; }
                    }
                    if (!ok) break;
                    temp_idx[n_temp++] = cur;
                    cur = (int)(((int64_t)cur * Fbase->q) % ord);
                }
            }
            if (ok) {
                for (int u = 0; u < n_temp; ++u) used[temp_idx[u]] = 1;
                starts[picked++] = s;
            }
        }
    }
    assert(picked == K_dim);
    free(used);
    free(temp_idx);

    /* For each block a, compute exact basis of H_a = {p in Fbase[Y]_{< r_ext} : p(alpha_a * gamma^j) = 0} */
    int n_rows = e_aux * t_vanish;
    uint32_t *cmat = (uint32_t *)calloc(safe_sz(n_rows) * safe_sz(r_ext), sizeof(uint32_t));
    int *piv_cols = (int *)malloc(safe_sz(n_rows) * sizeof(int));
    uint8_t *is_piv = (uint8_t *)malloc(safe_sz(r_ext));
    assert(cmat && piv_cols && is_piv);

    for (int a = 0; a < K_dim; ++a) {
        memset(cmat, 0, (size_t)(n_rows * r_ext) * sizeof(uint32_t));
        for (int j = 0; j < t_vanish; ++j) {
            int exp_idx = (int)(((int64_t)starts[a] + (int64_t)j * step_gam) % ord);
            uint32_t pt = Faux.exp[exp_idx];
            uint32_t pw = 1;
            for (int deg = 0; deg < r_ext; ++deg) {
                /* Extract e_aux Fbase-coordinates of pw */
                for (int u = 0; u < e_aux; ++u) {
                    uint32_t cu = 0;
                    for (int bit = 0; bit < b; ++bit) {
                        int row = u * b + bit;
                        if (__builtin_parity(pw & Inv_bin[row])) cu |= (1u << bit);
                    }
                    cmat[(j * e_aux + u) * r_ext + deg] = cu;
                }
                pw = gfs_mul(&Faux, pw, pt);
            }
        }
        int rk = rref_small(Fbase, cmat, n_rows, r_ext, piv_cols);
        assert(rk == n_rows);
        memset(is_piv, 0, (size_t)r_ext);
        for (int i = 0; i < rk; ++i) is_piv[piv_cols[i]] = 1;
        int q_idx = 0;
        for (int fc = 0; fc < r_ext; ++fc) {
            if (is_piv[fc]) continue;
            uint32_t *dst = &H_coords_out[((size_t)a * (size_t)d_H + (size_t)q_idx) * (size_t)r_ext];
            memset(dst, 0, (size_t)r_ext * sizeof(uint32_t));
            dst[fc] = 1u;
            for (int i = 0; i < rk; ++i) dst[piv_cols[i]] = cmat[i * r_ext + fc];
            q_idx++;
        }
        assert(q_idx == d_H);
    }

    free(cmat);
    free(piv_cols);
    free(is_piv);
    free(starts);
    gf_small_free(&Faux);
}

/* ============================================================================
 * Tower Structures: GS95 Level 2 (H_q), GS96 Level 2, and GS95 Level 3!
 * ============================================================================ */

typedef enum { TOWER_GS95_L2 = 0, TOWER_GS96_L2 = 1, TOWER_GS95_L3 = 2 } TowerKind;

typedef struct {
    TowerKind kind;
    int q;
    int g;
    int N;
    int M_loc;
    uint32_t *pt_x1;
    uint32_t *pt_x2;
    uint32_t *pt_x3;
    /* Precomputed local power series at P_0 in uniformizer t = x_1 (mod t^M_loc) */
    uint32_t *ser_aux; /* depends on tower */
    int n_gen;
    int gen_a[64];
    int gen_b[64];
    int gen_c[64];
    int gen_pole[64];
    uint32_t *gen_ser; /* n_gen * M_loc */
} TowerData;

static void ser_mul_small(const GFSmall *F, const uint32_t *a, const uint32_t *b, uint32_t *out, int M) {
    memset(out, 0, (size_t)M * sizeof(uint32_t));
    for (int i = 0; i < M; ++i) {
        if (!a[i]) continue;
        for (int j = 0; j < M - i; ++j) {
            if (b[j]) out[i + j] ^= gfs_mul(F, a[i], b[j]);
        }
    }
}

static void ser_inv_small(const GFSmall *F, const uint32_t *u, uint32_t *out, int M) {
    assert(u[0] != 0);
    uint32_t inv0 = gfs_inv(F, u[0]);
    memset(out, 0, (size_t)M * sizeof(uint32_t));
    out[0] = inv0;
    for (int d = 1; d < M; ++d) {
        uint32_t acc = 0;
        for (int j = 1; j <= d; ++j) {
            if (u[j] && out[d - j]) acc ^= gfs_mul(F, u[j], out[d - j]);
        }
        out[d] = gfs_mul(F, acc, inv0);
    }
}

static void tower_init(TowerData *T, const GFSmall *Fbase, TowerKind kind, int M_loc) {
    memset(T, 0, sizeof(*T));
    T->kind = kind;
    int q = 1 << (Fbase->m / 2);
    T->q = q;
    T->M_loc = M_loc;

    /* Precompute roots of y^q + y = c in Fbase */
    int *root_cnt = (int *)calloc(safe_sz(Fbase->q), sizeof(int));
    uint32_t *roots = (uint32_t *)calloc(safe_sz(Fbase->q) * safe_sz(q), sizeof(uint32_t));
    assert(root_cnt && roots);
    for (uint32_t y = 0; y < (uint32_t)Fbase->q; ++y) {
        uint32_t c = gfs_pow(Fbase, y, q) ^ y;
        roots[(size_t)c * (size_t)q + (size_t)(root_cnt[c]++)] = y;
    }

    if (kind == TOWER_GS95_L2) {
        T->g = q * (q - 1) / 2;
        int cap = q * q * q;
        T->pt_x1 = (uint32_t *)malloc(safe_sz(cap) * sizeof(uint32_t));
        T->pt_x2 = (uint32_t *)malloc(safe_sz(cap) * sizeof(uint32_t));
        T->pt_x3 = NULL;
        int idx = 0;
        for (uint32_t x1 = 0; x1 < (uint32_t)Fbase->q; ++x1) {
            uint32_t rhs = gfs_pow(Fbase, x1, q + 1);
            for (int r = 0; r < root_cnt[rhs]; ++r) {
                uint32_t z2 = roots[(size_t)rhs * (size_t)q + (size_t)r];
                if (x1 == 0 && z2 == 0) continue; /* Exclude P_0 = (0, 0)! */
                T->pt_x1[idx] = x1;
                T->pt_x2[idx] = z2;
                idx++;
            }
        }
        T->N = idx;
        assert(T->N == q * q * q - 1);

        /* Integral basis over F[x_1]: z_2^b (b = 0..q-1), pole order b*(q+1) */
        T->n_gen = q;
        T->gen_ser = (uint32_t *)calloc(safe_sz(q) * safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *z2_ser = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        for (int pw = q + 1; pw < M_loc; pw *= q) z2_ser[pw] = 1u;
        T->gen_ser[0] = 1u;
        T->gen_a[0] = 0; T->gen_b[0] = 0; T->gen_c[0] = 0; T->gen_pole[0] = 0;
        for (int b = 1; b < q; ++b) {
            T->gen_a[b] = 0; T->gen_b[b] = b; T->gen_c[b] = 0; T->gen_pole[b] = b * (q + 1);
            ser_mul_small(Fbase, &T->gen_ser[(b - 1) * M_loc], z2_ser, &T->gen_ser[b * M_loc], M_loc);
        }
        free(z2_ser);
    } else if (kind == TOWER_GS96_L2) {
        T->g = (q - 1) * (q - 1);
        int cap = q * q * q;
        T->pt_x1 = (uint32_t *)malloc(safe_sz(cap) * sizeof(uint32_t));
        T->pt_x2 = (uint32_t *)malloc(safe_sz(cap) * sizeof(uint32_t));
        T->pt_x3 = NULL;
        int idx = 0;
        for (uint32_t x1 = 0; x1 < (uint32_t)Fbase->q; ++x1) {
            if (x1 != 0 && gfs_pow(Fbase, x1, q - 1) == 1u) continue;
            uint32_t pi1 = gfs_pow(Fbase, x1, q - 1) ^ 1u;
            uint32_t rhs = gfs_mul(Fbase, gfs_pow(Fbase, x1, q), gfs_inv(Fbase, pi1));
            for (int r = 0; r < root_cnt[rhs]; ++r) {
                uint32_t x2 = roots[(size_t)rhs * (size_t)q + (size_t)r];
                if (x1 == 0 && x2 == 0) continue; /* Exclude P_0 = (0, 0)! */
                T->pt_x1[idx] = x1;
                T->pt_x2[idx] = x2;
                idx++;
            }
        }
        T->N = idx;
        assert(T->N == (Fbase->q - (q - 1)) * q - 1);

        /* Integral basis: w_0 = 1 (pole 0), w_b = pi_1 * x_2^b (pole q*(q-1) + b) */
        T->n_gen = q;
        T->gen_ser = (uint32_t *)calloc(safe_sz(q) * safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *rhs_ser = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *x2_ser = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *nxt_ser = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *pi1_ser = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        pi1_ser[0] = 1u;
        if (q - 1 < M_loc) pi1_ser[q - 1] = 1u;
        for (int j = 0; q + j * (q - 1) < M_loc; ++j) rhs_ser[q + j * (q - 1)] = 1u;
        memcpy(x2_ser, rhs_ser, safe_sz(M_loc) * sizeof(uint32_t));
        for (int it = 0; it < 5; ++it) {
            memcpy(nxt_ser, rhs_ser, safe_sz(M_loc) * sizeof(uint32_t));
            for (int d = 0; d < M_loc; ++d) {
                if (x2_ser[d] && d * q < M_loc) nxt_ser[d * q] ^= gfs_pow(Fbase, x2_ser[d], q);
            }
            memcpy(x2_ser, nxt_ser, safe_sz(M_loc) * sizeof(uint32_t));
        }
        uint32_t *x2_pow = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *tmp_pow = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        x2_pow[0] = 1u;
        T->gen_ser[0] = 1u;
        T->gen_a[0] = 0; T->gen_b[0] = 0; T->gen_c[0] = 0; T->gen_pole[0] = 0;
        for (int b = 1; b < q; ++b) {
            ser_mul_small(Fbase, x2_pow, x2_ser, tmp_pow, M_loc);
            memcpy(x2_pow, tmp_pow, safe_sz(M_loc) * sizeof(uint32_t));
            ser_mul_small(Fbase, pi1_ser, x2_pow, &T->gen_ser[b * M_loc], M_loc);
            T->gen_a[b] = 0; T->gen_b[b] = b; T->gen_c[b] = 0; T->gen_pole[b] = q * (q - 1) + b;
        }
        free(rhs_ser); free(x2_ser); free(nxt_ser); free(pi1_ser); free(x2_pow); free(tmp_pow);
    } else {
        /* GENUINE LEVEL-3 TOWER: GS95 Level 3! g_3 = q^3 - 2q + 1, N = (q^2 - 1) * q^2! */
        T->g = q * q * q - 2 * q + 1;
        int cap = (Fbase->q - 1) * q * q;
        T->pt_x1 = (uint32_t *)malloc(safe_sz(cap) * sizeof(uint32_t));
        T->pt_x2 = (uint32_t *)malloc(safe_sz(cap) * sizeof(uint32_t));
        T->pt_x3 = (uint32_t *)malloc(safe_sz(cap) * sizeof(uint32_t));
        int idx = 0;
        for (uint32_t x1 = 1; x1 < (uint32_t)Fbase->q; ++x1) {
            uint32_t inv_x1 = gfs_inv(Fbase, x1);
            uint32_t rhs2 = gfs_pow(Fbase, x1, q + 1);
            for (int r2 = 0; r2 < root_cnt[rhs2]; ++r2) {
                uint32_t z2 = roots[(size_t)rhs2 * (size_t)q + (size_t)r2];
                assert(z2 != 0);
                uint32_t x2 = gfs_mul(Fbase, z2, inv_x1);
                uint32_t rhs3 = gfs_pow(Fbase, x2, q + 1);
                for (int r3 = 0; r3 < root_cnt[rhs3]; ++r3) {
                    uint32_t z3 = roots[(size_t)rhs3 * (size_t)q + (size_t)r3];
                    T->pt_x1[idx] = x1;
                    T->pt_x2[idx] = z2;
                    T->pt_x3[idx] = z3;
                    idx++;
                }
            }
        }
        T->N = idx;
        assert(T->N == cap);

        /* Exact Laurent-monomial integral basis over F[x_1] (q^2 generators covering all residues mod q^2!) */
        int q2 = q * q;
        T->n_gen = q2;
        for (int res = 0; res < q2; ++res) T->gen_pole[res] = 1000000000;
        for (int c = 0; c < q; ++c) {
            int a_min = (c == 0) ? 0 : (c + 1);
            for (int b_raw = -q; b_raw < q; ++b_raw) {
                int a = a_min;
                if (-b_raw * (q + 1) > a) a = -b_raw * (q + 1);
                int pole = a * q2 + b_raw * q * (q + 1) + c * (q + 1);
                int res = pole % q2;
                if (pole < T->gen_pole[res]) {
                    T->gen_pole[res] = pole;
                    T->gen_a[res] = a;
                    T->gen_b[res] = b_raw;
                    T->gen_c[res] = c;
                }
            }
        }
        int gap_sum = 0;
        for (int res = 0; res < q2; ++res) {
            assert(T->gen_pole[res] < 1000000000);
            gap_sum += T->gen_pole[res] / q2;
        }
        assert(gap_sum == T->g);

        /* Precompute local power series at P_0 = (0, 0, 0) in t = x_1! */
        T->gen_ser = (uint32_t *)calloc(safe_sz(q2) * safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *u_z2 = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *u_z2_inv = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        for (int pw = q + 1; pw - (q + 1) < M_loc; pw *= q) u_z2[pw - (q + 1)] = 1u;
        ser_inv_small(Fbase, u_z2, u_z2_inv, M_loc);

        /* Compute u_z2^{q+1} and x2^{q+1} = t^{q(q+1)} * u_z2^{q+1} */
        uint32_t *u_pows_pos = (uint32_t *)calloc(safe_sz(q + 2) * safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *u_pows_neg = (uint32_t *)calloc(safe_sz(q + 2) * safe_sz(M_loc), sizeof(uint32_t));
        u_pows_pos[0] = 1u;
        u_pows_neg[0] = 1u;
        for (int b = 1; b <= q + 1; ++b) {
            ser_mul_small(Fbase, &u_pows_pos[(b - 1) * M_loc], u_z2, &u_pows_pos[b * M_loc], M_loc);
            ser_mul_small(Fbase, &u_pows_neg[(b - 1) * M_loc], u_z2_inv, &u_pows_neg[b * M_loc], M_loc);
        }
        uint32_t *x2_qp1 = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        int sh_x2 = q * (q + 1);
        for (int d = 0; d + sh_x2 < M_loc; ++d) x2_qp1[d + sh_x2] = u_pows_pos[(q + 1) * M_loc + d];
        uint32_t *z3_ser = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        uint32_t *nxt_ser = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        memcpy(z3_ser, x2_qp1, safe_sz(M_loc) * sizeof(uint32_t));
        for (int it = 0; it < 4; ++it) {
            memcpy(nxt_ser, x2_qp1, safe_sz(M_loc) * sizeof(uint32_t));
            for (int d = 0; d < M_loc; ++d) {
                if (z3_ser[d] && d * q < M_loc) nxt_ser[d * q] ^= gfs_pow(Fbase, z3_ser[d], q);
            }
            memcpy(z3_ser, nxt_ser, safe_sz(M_loc) * sizeof(uint32_t));
        }
        uint32_t *z3_pows = (uint32_t *)calloc(safe_sz(q) * safe_sz(M_loc), sizeof(uint32_t));
        z3_pows[0] = 1u;
        for (int c = 1; c < q; ++c) {
            ser_mul_small(Fbase, &z3_pows[(c - 1) * M_loc], z3_ser, &z3_pows[c * M_loc], M_loc);
        }
        uint32_t *base_s = (uint32_t *)calloc(safe_sz(M_loc), sizeof(uint32_t));
        for (int res = 0; res < q2; ++res) {
            int a = T->gen_a[res], b = T->gen_b[res], c = T->gen_c[res];
            int shift = a + b * (q + 1);
            assert(shift >= 0);
            const uint32_t *ub = (b >= 0) ? &u_pows_pos[b * M_loc] : &u_pows_neg[(-b) * M_loc];
            ser_mul_small(Fbase, ub, &z3_pows[c * M_loc], base_s, M_loc);
            for (int d = 0; d + shift < M_loc; ++d) T->gen_ser[res * M_loc + shift + d] = base_s[d];
        }
        free(u_z2); free(u_z2_inv); free(u_pows_pos); free(u_pows_neg);
        free(x2_qp1); free(z3_ser); free(nxt_ser); free(z3_pows); free(base_s);
    }

    free(root_cnt);
    free(roots);
}

static void tower_free(TowerData *T) {
    free(T->pt_x1);
    free(T->pt_x2);
    free(T->pt_x3);
    free(T->gen_ser);
}

typedef struct {
    int dim;
    int *gen_idx;
    int *x1_shift;
    int *pole_ord;
} RRSpec;

static void rr_spec_build(const TowerData *T, int max_pole, RRSpec *out) {
    int step = (T->kind == TOWER_GS95_L3) ? (T->q * T->q) : T->q;
    int cnt = 0;
    for (int g = 0; g < T->n_gen; ++g) {
        if (max_pole >= T->gen_pole[g]) cnt += (max_pole - T->gen_pole[g]) / step + 1;
    }
    out->dim = cnt;
    out->gen_idx = (int *)malloc(safe_sz(cnt) * sizeof(int));
    out->x1_shift = (int *)malloc(safe_sz(cnt) * sizeof(int));
    out->pole_ord = (int *)malloc(safe_sz(cnt) * sizeof(int));
    int idx = 0;
    for (int g = 0; g < T->n_gen; ++g) {
        for (int s = 0; T->gen_pole[g] + s * step <= max_pole; ++s) {
            out->gen_idx[idx] = g;
            out->x1_shift[idx] = s;
            out->pole_ord[idx] = T->gen_pole[g] + s * step;
            idx++;
        }
    }
    assert(idx == cnt);
}

static void rr_spec_free(RRSpec *spec) {
    free(spec->gen_idx);
    free(spec->x1_shift);
    free(spec->pole_ord);
}

/* Evaluate an RRSpec at all N points -> ev_out[i * dim + j] (in Fbase) and build P_0 series -> p0_out[j * M_loc + d] */
static void rr_eval_and_series(
    const TowerData *T,
    const GFSmall *Fbase,
    const RRSpec *spec,
    uint32_t *ev_out,
    uint32_t *p0_out
) {
    int N = T->N;
    int dim = spec->dim;
    int M = T->M_loc;
    int q = T->q;

    /* Evaluate each generator at all N points first */
    uint32_t *gen_ev = (uint32_t *)malloc(safe_sz(N) * safe_sz(T->n_gen) * sizeof(uint32_t));
    assert(gen_ev);
    for (int i = 0; i < N; ++i) {
        uint32_t x1 = T->pt_x1[i];
        uint32_t x2 = T->pt_x2[i];
        uint32_t x3 = (T->pt_x3) ? T->pt_x3[i] : 0u;
        if (T->kind == TOWER_GS95_L2) {
            uint32_t pw = 1u;
            for (int g = 0; g < q; ++g) {
                gen_ev[(size_t)i * (size_t)T->n_gen + (size_t)g] = pw;
                pw = gfs_mul(Fbase, pw, x2);
            }
        } else if (T->kind == TOWER_GS96_L2) {
            uint32_t pi1 = gfs_pow(Fbase, x1, q - 1) ^ 1u;
            gen_ev[(size_t)i * (size_t)T->n_gen + 0] = 1u;
            uint32_t pw = pi1;
            for (int g = 1; g < q; ++g) {
                pw = gfs_mul(Fbase, pw, x2);
                gen_ev[(size_t)i * (size_t)T->n_gen + (size_t)g] = pw;
            }
        } else {
            uint32_t inv_z2 = gfs_inv(Fbase, x2);
            for (int g = 0; g < T->n_gen; ++g) {
                int a = T->gen_a[g], b = T->gen_b[g], c = T->gen_c[g];
                uint32_t v = gfs_pow(Fbase, x1, a);
                if (b > 0) v = gfs_mul(Fbase, v, gfs_pow(Fbase, x2, b));
                else if (b < 0) v = gfs_mul(Fbase, v, gfs_pow(Fbase, inv_z2, -b));
                if (c > 0) v = gfs_mul(Fbase, v, gfs_pow(Fbase, x3, c));
                gen_ev[(size_t)i * (size_t)T->n_gen + (size_t)g] = v;
            }
        }
    }

    for (int i = 0; i < N; ++i) {
        uint32_t x1 = T->pt_x1[i];
        for (int j = 0; j < dim; ++j) {
            int g = spec->gen_idx[j];
            int s = spec->x1_shift[j];
            uint32_t v = gen_ev[(size_t)i * (size_t)T->n_gen + (size_t)g];
            if (s > 0) v = gfs_mul(Fbase, v, gfs_pow(Fbase, x1, s));
            ev_out[(size_t)i * (size_t)dim + (size_t)j] = v;
        }
    }
    free(gen_ev);

    memset(p0_out, 0, (size_t)dim * (size_t)M * sizeof(uint32_t));
    for (int j = 0; j < dim; ++j) {
        int g = spec->gen_idx[j];
        int s = spec->x1_shift[j];
        const uint32_t *gs = &T->gen_ser[(size_t)g * (size_t)M];
        uint32_t *dst = &p0_out[(size_t)j * (size_t)M];
        for (int d = 0; d + s < M; ++d) dst[d + s] = gs[d];
    }
}

/* Echelonize code basis by strictly increasing P_0-valuations nu_0 < nu_1 < ... < nu_{K-1}! */
static void echelonize_p0(
    const GFSmall *Fbase,
    int N,
    int K,
    int M_loc,
    uint32_t *ev,  /* N x K (updated in-place!) */
    uint32_t *ser, /* K x M_loc (updated in-place!) */
    int *nu_out
) {
    /* Transpose ev to E[K x N] for fast row ops */
    uint32_t *E = (uint32_t *)malloc(safe_sz(K) * safe_sz(N) * sizeof(uint32_t));
    assert(E);
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < K; ++j) E[(size_t)j * (size_t)N + (size_t)i] = ev[(size_t)i * (size_t)K + (size_t)j];
    }

    int r = 0;
    for (int d = 0; d < M_loc && r < K; ++d) {
        int piv = -1;
        for (int i = r; i < K; ++i) {
            if (ser[(size_t)i * (size_t)M_loc + (size_t)d] != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        if (piv != r) {
            for (int j = d; j < M_loc; ++j) {
                uint32_t t = ser[(size_t)r * M_loc + j];
                ser[(size_t)r * M_loc + j] = ser[(size_t)piv * M_loc + j];
                ser[(size_t)piv * M_loc + j] = t;
            }
            for (int i = 0; i < N; ++i) {
                uint32_t t = E[(size_t)r * N + i];
                E[(size_t)r * N + i] = E[(size_t)piv * N + i];
                E[(size_t)piv * N + i] = t;
            }
        }
        uint32_t inv_p = gfs_inv(Fbase, ser[(size_t)r * M_loc + d]);
        for (int j = d; j < M_loc; ++j) {
            if (ser[(size_t)r * M_loc + j]) ser[(size_t)r * M_loc + j] = gfs_mul(Fbase, ser[(size_t)r * M_loc + j], inv_p);
        }
        for (int i = 0; i < N; ++i) {
            if (E[(size_t)r * N + i]) E[(size_t)r * N + i] = gfs_mul(Fbase, E[(size_t)r * N + i], inv_p);
        }
        for (int i = 0; i < K; ++i) {
            if (i != r && ser[(size_t)i * M_loc + d] != 0) {
                uint32_t fac = ser[(size_t)i * M_loc + d];
                for (int j = d; j < M_loc; ++j) {
                    if (ser[(size_t)r * M_loc + j]) {
                        ser[(size_t)i * M_loc + j] ^= gfs_mul(Fbase, fac, ser[(size_t)r * M_loc + j]);
                    }
                }
                for (int ii = 0; ii < N; ++ii) {
                    if (E[(size_t)r * N + ii]) {
                        E[(size_t)i * N + ii] ^= gfs_mul(Fbase, fac, E[(size_t)r * N + ii]);
                    }
                }
            }
        }
        nu_out[r++] = d;
    }
    assert(r == K);
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < K; ++j) ev[(size_t)i * (size_t)K + (size_t)j] = E[(size_t)j * (size_t)N + (size_t)i];
    }
    free(E);
}

/* ============================================================================
 * Deterministic xorshift64* PRNG
 * ============================================================================ */

static uint64_t rng_state = 0x75D2026CAFEBABE1ULL;

static uint64_t rng_u64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}

static void rng_biggf(const BigGFSpec *S, BigGF *out) {
    bgf_zero(out);
    for (int i = 0; i < S->nw; ++i) out->w[i] = rng_u64();
    int rem = S->B - (S->nw - 1) * 64;
    if (rem < 64) out->w[S->nw - 1] &= ((1ULL << rem) - 1ULL);
}

/* ============================================================================
 * Live Polynomial-Time Beyond-Johnson List Decoder Runner!
 * ============================================================================ */

typedef struct {
    const char *name;
    int b_base;
    TowerKind kind;
    int B_ext;
    int n_taps;
    int taps[4];
    int e_aux;
    int k_pole;
    int m_win;
    int n_err;
    int n_trials;
    int n_threads;
} TowerTestCfg;

static void run_tower_config(const TowerTestCfg *cfg) {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    GFSmall Fbase;
    gf_small_init(&Fbase, cfg->b_base);

    BigGFSpec S;
    bgf_spec_init(&S, cfg->B_ext, cfg->n_taps, cfg->taps, &Fbase);

    CoordMap CM;
    coord_map_init(&CM, &S, &Fbase);

    int t_min = 0; /* initialized after tower_init */
    int M_loc = cfg->k_pole + 160;
    TowerData T;
    tower_init(&T, &Fbase, cfg->kind, M_loc);

    t_min = T.N - cfg->n_err;
    int D_int = t_min - cfg->k_pole - 1;
    assert(D_int >= 0);

    RRSpec sp_c, sp_a0, sp_ar;
    rr_spec_build(&T, cfg->k_pole, &sp_c);
    rr_spec_build(&T, D_int + cfg->k_pole, &sp_a0);
    rr_spec_build(&T, D_int, &sp_ar);

    int K = sp_c.dim;
    int V0 = sp_a0.dim;
    int V1 = sp_ar.dim;
    int n_vars = V0 + cfg->m_win * V1;
    assert(n_vars > T.N);

    uint32_t *ev_c = (uint32_t *)malloc(safe_sz(T.N) * safe_sz(K) * sizeof(uint32_t));
    uint32_t *ser_c = (uint32_t *)malloc(safe_sz(K) * safe_sz(M_loc) * sizeof(uint32_t));
    uint32_t *ev_a0 = (uint32_t *)malloc(safe_sz(T.N) * safe_sz(V0) * sizeof(uint32_t));
    uint32_t *ser_a0 = (uint32_t *)malloc(safe_sz(V0) * safe_sz(M_loc) * sizeof(uint32_t));
    uint32_t *ev_ar = (uint32_t *)malloc(safe_sz(T.N) * safe_sz(V1) * sizeof(uint32_t));
    uint32_t *ser_ar = (uint32_t *)malloc(safe_sz(V1) * safe_sz(M_loc) * sizeof(uint32_t));
    int *nu_list = (int *)malloc(safe_sz(K) * sizeof(int));
    assert(ev_c && ser_c && ev_a0 && ser_a0 && ev_ar && ser_ar && nu_list);

    rr_eval_and_series(&T, &Fbase, &sp_c, ev_c, ser_c);
    echelonize_p0(&Fbase, T.N, K, M_loc, ev_c, ser_c, nu_list);
    assert(nu_list[K - 1] <= cfg->k_pole);
    rr_eval_and_series(&T, &Fbase, &sp_a0, ev_a0, ser_a0);
    rr_eval_and_series(&T, &Fbase, &sp_ar, ev_ar, ser_ar);

    /* Build explicit Folded-Wronskian Subspace Design (H_0, ..., H_{K-1}) in F_{q_0^r} (Theorem A2 Part 2b Repaired!) */
    int t_vanish = cfg->m_win - 1;
    int d_H = 0, e_gam = 0, e1 = 0;
    int r_ext = S.r_ext;
    uint32_t *H_coords = (uint32_t *)malloc(safe_sz(K) * safe_sz(r_ext) * safe_sz(r_ext) * sizeof(uint32_t));
    assert(H_coords);
    build_subspace_design(&Fbase, cfg->e_aux, r_ext, K, t_vanish, H_coords, &d_H, &e_gam, &e1);

    /* Precompute BigGF elements h_{a, q} and their Frobenius shifts sigma^t(h_{a, q})! */
    int K_GX = K * d_H;
    BigGF *H_bgf = (BigGF *)malloc(safe_sz(K_GX) * safe_sz(cfg->m_win) * sizeof(BigGF));
    assert(H_bgf);
    for (int a = 0; a < K; ++a) {
        for (int q_idx = 0; q_idx < d_H; ++q_idx) {
            const uint32_t *hc = &H_coords[((size_t)a * (size_t)d_H + (size_t)q_idx) * (size_t)r_ext];
            BigGF el;
            coords_to_biggf(&CM, &S, hc, &el);
            size_t base = ((size_t)a * (size_t)d_H + (size_t)q_idx) * (size_t)cfg->m_win;
            H_bgf[base + 0] = el;
            for (int t = 1; t < cfg->m_win; ++t) {
                bgf_frob(&S, &H_bgf[base + (size_t)(t - 1)], 1, &H_bgf[base + (size_t)t]);
            }
        }
    }

    /* Exact provable Theorem A2 Part 2b bound: floor((m - 1) * (r - m + 1) / (e1 * (t_van - m + 2))) where e1 = e_aux / e_gam */
    int s_sd = cfg->m_win - 1;
    int L_sd = (s_sd * (r_ext - s_sd)) / (e1 * (t_vanish - s_sd + 1));

    /* Allocate interpolation matrix and scratch arrays */
    BigGF *mat = (BigGF *)malloc(safe_sz(T.N) * safe_sz(n_vars) * sizeof(BigGF));
    BigGF *sol = (BigGF *)malloc(safe_sz(n_vars) * sizeof(BigGF));
    BigGF *u_word = (BigGF *)malloc(safe_sz(T.N) * sizeof(BigGF));
    BigGF *u_sig = (BigGF *)malloc(safe_sz(T.N) * safe_sz(cfg->m_win) * sizeof(BigGF));
    uint32_t *msg1 = (uint32_t *)malloc(safe_sz(K_GX) * sizeof(uint32_t));
    uint32_t *msg2 = (uint32_t *)malloc(safe_sz(K_GX) * sizeof(uint32_t));
    BigGF *cw1 = (BigGF *)malloc(safe_sz(T.N) * sizeof(BigGF));
    BigGF *cw2 = (BigGF *)malloc(safe_sz(T.N) * sizeof(BigGF));
    int *perm = (int *)malloc(safe_sz(T.N) * sizeof(int));
    BigGF *A0_ser = (BigGF *)malloc(safe_sz(M_loc) * sizeof(BigGF));
    BigGF *Ar_ser = (BigGF *)malloc(safe_sz(cfg->m_win) * safe_sz(M_loc) * sizeof(BigGF));
    assert(mat && sol && u_word && u_sig && msg1 && msg2 && cw1 && cw2 && perm && A0_ser && Ar_ser);

    /* Forward block-triangular affine-space state (dynamically sized to max_free + d_H!) */
    int max_free = L_sd + d_H + 16;
    int max_unk = max_free + d_H;
    uint32_t *aff_p = (uint32_t *)malloc(safe_sz(K_GX) * sizeof(uint32_t));
    uint32_t *aff_W = (uint32_t *)malloc(safe_sz(max_free) * safe_sz(K_GX) * sizeof(uint32_t));
    uint32_t *new_W = (uint32_t *)malloc(safe_sz(max_free) * safe_sz(K_GX) * sizeof(uint32_t));
    uint32_t *new_p = (uint32_t *)malloc(safe_sz(K_GX) * sizeof(uint32_t));
    uint32_t *blk_sys = (uint32_t *)malloc(safe_sz(r_ext) * safe_sz(max_unk + 1) * sizeof(uint32_t));
    uint32_t *coords_tmp = (uint32_t *)malloc(safe_sz(r_ext) * sizeof(uint32_t));
    int *piv_c = (int *)malloc(safe_sz(r_ext) * sizeof(int));
    uint8_t *is_p = (uint8_t *)malloc(safe_sz(max_unk));
    uint32_t *x0 = (uint32_t *)malloc(safe_sz(max_unk) * sizeof(uint32_t));
    uint32_t *vec = (uint32_t *)malloc(safe_sz(max_unk) * sizeof(uint32_t));
    int *piv_chk = (int *)malloc(safe_sz(max_free + 1) * sizeof(int));
    assert(aff_p && aff_W && new_W && new_p && blk_sys && coords_tmp && piv_c && is_p && x0 && vec && piv_chk);

    int pass_cnt = 0;
    int max_rfree = 0;
    int sum_rfree = 0;
    int dual_injected = 0;

    for (int trial = 0; trial < cfg->n_trials; ++trial) {
        int do_dual = (trial == cfg->n_trials - 1 && 2 * t_min <= T.N);
        for (int j = 0; j < K_GX; ++j) msg1[j] = (uint32_t)(rng_u64() % (uint64_t)Fbase.q);
        msg1[0] |= 1u;
        /* Encode cw1 */
        BigGF *c1_L = (BigGF *)calloc(safe_sz(K), sizeof(BigGF));
        for (int a = 0; a < K; ++a) {
            for (int q_idx = 0; q_idx < d_H; ++q_idx) {
                uint32_t sc = msg1[a * d_H + q_idx];
                if (sc) {
                    BigGF term;
                    bgf_mul(&S, &S.emb[sc], &H_bgf[((size_t)a * d_H + q_idx) * cfg->m_win], &term);
                    bgf_xor_inplace(&c1_L[a], &term, S.nw);
                }
            }
        }
        for (int i = 0; i < T.N; ++i) {
            bgf_zero(&cw1[i]);
            for (int a = 0; a < K; ++a) {
                uint32_t e = ev_c[(size_t)i * K + a];
                if (e && !bgf_is_zero(&c1_L[a], S.nw)) {
                    BigGF term;
                    bgf_mul(&S, &S.emb[e], &c1_L[a], &term);
                    bgf_xor_inplace(&cw1[i], &term, S.nw);
                }
            }
        }
        free(c1_L);

        if (do_dual) {
            for (int j = 0; j < K_GX; ++j) msg2[j] = (uint32_t)(rng_u64() % (uint64_t)Fbase.q);
            msg2[0] = msg1[0] ^ 1u;
            BigGF *c2_L = (BigGF *)calloc(safe_sz(K), sizeof(BigGF));
            for (int a = 0; a < K; ++a) {
                for (int q_idx = 0; q_idx < d_H; ++q_idx) {
                    uint32_t sc = msg2[a * d_H + q_idx];
                    if (sc) {
                        BigGF term;
                        bgf_mul(&S, &S.emb[sc], &H_bgf[((size_t)a * d_H + q_idx) * cfg->m_win], &term);
                        bgf_xor_inplace(&c2_L[a], &term, S.nw);
                    }
                }
            }
            for (int i = 0; i < T.N; ++i) {
                bgf_zero(&cw2[i]);
                for (int a = 0; a < K; ++a) {
                    uint32_t e = ev_c[(size_t)i * K + a];
                    if (e && !bgf_is_zero(&c2_L[a], S.nw)) {
                        BigGF term;
                        bgf_mul(&S, &S.emb[e], &c2_L[a], &term);
                        bgf_xor_inplace(&cw2[i], &term, S.nw);
                    }
                }
            }
            free(c2_L);
            dual_injected = 1;
        }

        /* Random permutation of [0..N-1]: first t_min agree with cw1, next t_min (if dual) with cw2, rest random! */
        for (int i = 0; i < T.N; ++i) perm[i] = i;
        for (int i = T.N - 1; i > 0; --i) {
            int j = (int)(rng_u64() % (uint64_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int idx = 0; idx < T.N; ++idx) {
            int p = perm[idx];
            if (idx < t_min) {
                u_word[p] = cw1[p];
            } else if (do_dual && idx < 2 * t_min) {
                u_word[p] = cw2[p];
            } else {
                rng_biggf(&S, &u_word[p]);
                u_word[p].w[0] ^= 1ULL;
            }
        }

        /* Precompute sigma^t(u_i) */
        for (int i = 0; i < T.N; ++i) {
            u_sig[(size_t)i * cfg->m_win + 0] = u_word[i];
            for (int t = 1; t < cfg->m_win; ++t) {
                bgf_frob(&S, &u_sig[(size_t)i * cfg->m_win + (size_t)(t - 1)], 1, &u_sig[(size_t)i * cfg->m_win + (size_t)t]);
            }
        }

        /* Step 1: Assemble N x (V0 + m*V1) interpolation matrix over GF(2^B) */
        for (int i = 0; i < T.N; ++i) {
            BigGF *row = &mat[(size_t)i * (size_t)n_vars];
            for (int v = 0; v < V0; ++v) row[v] = S.emb[ev_a0[(size_t)i * V0 + v]];
            for (int t = 0; t < cfg->m_win; ++t) {
                const BigGF *ut = &u_sig[(size_t)i * cfg->m_win + (size_t)t];
                for (int v = 0; v < V1; ++v) {
                    uint32_t ev = ev_ar[(size_t)i * V1 + v];
                    int col = V0 + t * V1 + v;
                    if (ev && !bgf_is_zero(ut, S.nw)) {
                        bgf_mul(&S, &S.emb[ev], ut, &row[col]);
                    } else {
                        bgf_zero(&row[col]);
                    }
                }
            }
        }

        find_nullvector_biggf(&S, mat, T.N, n_vars, sol, cfg->n_threads);

        /* Verify non-degeneracy: (A_1, ..., A_m) != 0 */
        int any_ar = 0;
        for (int c = V0; c < n_vars; ++c) {
            if (!bgf_is_zero(&sol[c], S.nw)) { any_ar = 1; break; }
        }
        assert(any_ar);

        /* Step 2: Expand A_0, A_1..A_m in P_0 local power series mod t^M_loc! */
        for (int d = 0; d < M_loc; ++d) bgf_zero(&A0_ser[d]);
        for (int v = 0; v < V0; ++v) {
            if (bgf_is_zero(&sol[v], S.nw)) continue;
            const uint32_t *sv = &ser_a0[(size_t)v * M_loc];
            for (int d = 0; d < M_loc; ++d) {
                if (sv[d]) {
                    BigGF term;
                    bgf_mul(&S, &S.emb[sv[d]], &sol[v], &term);
                    bgf_xor_inplace(&A0_ser[d], &term, S.nw);
                }
            }
        }
        for (int t = 0; t < cfg->m_win; ++t) {
            for (int d = 0; d < M_loc; ++d) bgf_zero(&Ar_ser[(size_t)t * M_loc + d]);
            for (int v = 0; v < V1; ++v) {
                const BigGF *sv_val = &sol[V0 + t * V1 + v];
                if (bgf_is_zero(sv_val, S.nw)) continue;
                const uint32_t *sv = &ser_ar[(size_t)v * M_loc];
                for (int d = 0; d < M_loc; ++d) {
                    if (sv[d]) {
                        BigGF term;
                        bgf_mul(&S, &S.emb[sv[d]], sv_val, &term);
                        bgf_xor_inplace(&Ar_ser[(size_t)t * M_loc + d], &term, S.nw);
                    }
                }
            }
        }

        int e_min = -1;
        for (int d = 0; d < M_loc && e_min == -1; ++d) {
            for (int t = 0; t < cfg->m_win; ++t) {
                if (!bgf_is_zero(&Ar_ser[(size_t)t * M_loc + d], S.nw)) { e_min = d; break; }
            }
        }
        assert(e_min >= 0 && e_min + nu_list[K - 1] < M_loc);

        /* Step 3: Forward Block-Lower-Triangular Affine Solver over F_{q_0} (FAST pre-accumulated)! */
        int d_cur = 0;
        memset(aff_p, 0, (size_t)K_GX * sizeof(uint32_t));
        /* Precomputed cached L-elements:
         * p_sig_c[b * m + t] = sigma^t(sum_q aff_p[b*d_H + q] * h_{b, q})
         * w_sig_c[(w * K + b) * m + t] = sigma^t(sum_q aff_W[w*K_GX + b*d_H + q] * h_{b, q}) */
        BigGF *p_sig_c = (BigGF *)calloc(safe_sz(K) * safe_sz(cfg->m_win), sizeof(BigGF));
        BigGF *w_sig_c = (BigGF *)calloc(safe_sz(max_free) * safe_sz(K) * safe_sz(cfg->m_win), sizeof(BigGF));
        BigGF *new_w_sig = (BigGF *)calloc(safe_sz(max_free) * safe_sz(K) * safe_sz(cfg->m_win), sizeof(BigGF));
        BigGF *new_p_sig = (BigGF *)calloc(safe_sz(K) * safe_sz(cfg->m_win), sizeof(BigGF));
        assert(p_sig_c && w_sig_c && new_w_sig && new_p_sig);

        for (int a = 0; a < K; ++a) {
            int target_t = e_min + nu_list[a];
            int n_unk = d_cur + d_H;
            int n_cols = n_unk + 1; /* last col = RHS */
            memset(blk_sys, 0, safe_sz(r_ext) * safe_sz(n_cols) * sizeof(uint32_t));

            /* Accumulate RHS and all active free columns w < d_cur in a single pass over (b < a, t)! */
            BigGF *col_acc = (BigGF *)calloc(safe_sz(d_cur + 1), sizeof(BigGF));
            assert(col_acc);
            BigGF rhs_L = A0_ser[target_t];
            for (int b = 0; b < a; ++b) {
                const uint32_t *sb = &ser_c[(size_t)b * M_loc];
                for (int t = 0; t < cfg->m_win; ++t) {
                    BigGF ar_w;
                    bgf_zero(&ar_w);
                    for (int d = nu_list[b]; d <= target_t - e_min; ++d) {
                        uint32_t sbd = sb[d];
                        if (!sbd) continue;
                        const BigGF *arc = &Ar_ser[(size_t)t * M_loc + (target_t - d)];
                        if (!bgf_is_zero(arc, S.nw)) {
                            BigGF tmp;
                            bgf_mul(&S, &S.emb[sbd], arc, &tmp);
                            bgf_xor_inplace(&ar_w, &tmp, S.nw);
                        }
                    }
                    if (bgf_is_zero(&ar_w, S.nw)) continue;
                    const BigGF *ps = &p_sig_c[(size_t)b * cfg->m_win + (size_t)t];
                    if (!bgf_is_zero(ps, S.nw)) {
                        BigGF prod;
                        bgf_mul(&S, &ar_w, ps, &prod);
                        bgf_xor_inplace(&rhs_L, &prod, S.nw);
                    }
                    for (int w = 0; w < d_cur; ++w) {
                        const BigGF *ws = &w_sig_c[((size_t)w * K + (size_t)b) * cfg->m_win + (size_t)t];
                        if (!bgf_is_zero(ws, S.nw)) {
                            BigGF prod;
                            bgf_mul(&S, &ar_w, ws, &prod);
                            bgf_xor_inplace(&col_acc[w], &prod, S.nw);
                        }
                    }
                }
            }
            biggf_to_coords(&CM, &S, &rhs_L, coords_tmp);
            for (int u = 0; u < r_ext; ++u) blk_sys[u * n_cols + n_unk] = coords_tmp[u];
            for (int w = 0; w < d_cur; ++w) {
                biggf_to_coords(&CM, &S, &col_acc[w], coords_tmp);
                for (int u = 0; u < r_ext; ++u) blk_sys[u * n_cols + w] = coords_tmp[u];
            }
            free(col_acc);

            /* Columns d_cur..d_cur+d_H-1: diagonal Lambda(h_{a, q})! */
            for (int q_idx = 0; q_idx < d_H; ++q_idx) {
                BigGF col_L;
                bgf_zero(&col_L);
                size_t h_off = ((size_t)a * d_H + q_idx) * cfg->m_win;
                for (int t = 0; t < cfg->m_win; ++t) {
                    const BigGF *arc = &Ar_ser[(size_t)t * M_loc + e_min];
                    if (!bgf_is_zero(arc, S.nw)) {
                        BigGF term;
                        bgf_mul(&S, arc, &H_bgf[h_off + (size_t)t], &term);
                        bgf_xor_inplace(&col_L, &term, S.nw);
                    }
                }
                biggf_to_coords(&CM, &S, &col_L, coords_tmp);
                for (int u = 0; u < r_ext; ++u) blk_sys[u * n_cols + d_cur + q_idx] = coords_tmp[u];
            }

            /* Solve blk_sys (r_ext x (n_unk + 1)) over Fbase! */
            assert(n_unk <= max_unk);
            int rk = rref_small(&Fbase, blk_sys, r_ext, n_cols, piv_c);
            for (int i = 0; i < rk; ++i) assert(piv_c[i] < n_unk);

            memset(is_p, 0, (size_t)n_unk);
            for (int i = 0; i < rk; ++i) is_p[piv_c[i]] = 1;

            memset(x0, 0, (size_t)n_unk * sizeof(uint32_t));
            for (int i = 0; i < rk; ++i) x0[piv_c[i]] = blk_sys[i * n_cols + n_unk];

            /* Update aff_p and cached p_sig_c! */
            memcpy(new_p, aff_p, (size_t)(a * d_H) * sizeof(uint32_t));
            memcpy(new_p_sig, p_sig_c, (size_t)a * (size_t)cfg->m_win * sizeof(BigGF));
            for (int w = 0; w < d_cur; ++w) {
                if (x0[w]) {
                    for (int j = 0; j < a * d_H; ++j) {
                        new_p[j] ^= gfs_mul(&Fbase, x0[w], aff_W[(size_t)w * K_GX + j]);
                    }
                    for (int b = 0; b < a; ++b) {
                        for (int t = 0; t < cfg->m_win; ++t) {
                            const BigGF *ws = &w_sig_c[((size_t)w * K + (size_t)b) * cfg->m_win + (size_t)t];
                            if (!bgf_is_zero(ws, S.nw)) {
                                BigGF tmp;
                                bgf_mul(&S, &S.emb[x0[w]], ws, &tmp);
                                bgf_xor_inplace(&new_p_sig[(size_t)b * cfg->m_win + (size_t)t], &tmp, S.nw);
                            }
                        }
                    }
                }
            }
            for (int t = 0; t < cfg->m_win; ++t) bgf_zero(&new_p_sig[(size_t)a * cfg->m_win + (size_t)t]);
            for (int q_idx = 0; q_idx < d_H; ++q_idx) {
                uint32_t v = x0[d_cur + q_idx];
                new_p[a * d_H + q_idx] = v;
                if (v) {
                    size_t h_off = ((size_t)a * d_H + q_idx) * cfg->m_win;
                    for (int t = 0; t < cfg->m_win; ++t) {
                        BigGF tmp;
                        bgf_mul(&S, &S.emb[v], &H_bgf[h_off + (size_t)t], &tmp);
                        bgf_xor_inplace(&new_p_sig[(size_t)a * cfg->m_win + (size_t)t], &tmp, S.nw);
                    }
                }
            }

            /* Update aff_W and cached w_sig_c! */
            int new_d = 0;
            for (int fc = 0; fc < n_unk; ++fc) {
                if (is_p[fc]) continue;
                memset(vec, 0, (size_t)n_unk * sizeof(uint32_t));
                vec[fc] = 1u;
                for (int i = 0; i < rk; ++i) vec[piv_c[i]] = blk_sys[i * n_cols + fc];
                uint32_t *dst_w = &new_W[(size_t)new_d * K_GX];
                BigGF *dst_ws = &new_w_sig[(size_t)new_d * (size_t)K * (size_t)cfg->m_win];
                memset(dst_w, 0, (size_t)((a + 1) * d_H) * sizeof(uint32_t));
                memset(dst_ws, 0, (size_t)(a + 1) * (size_t)cfg->m_win * sizeof(BigGF));
                for (int w = 0; w < d_cur; ++w) {
                    if (vec[w]) {
                        for (int j = 0; j < a * d_H; ++j) {
                            dst_w[j] ^= gfs_mul(&Fbase, vec[w], aff_W[(size_t)w * K_GX + j]);
                        }
                        for (int b = 0; b < a; ++b) {
                            for (int t = 0; t < cfg->m_win; ++t) {
                                const BigGF *ws = &w_sig_c[((size_t)w * K + (size_t)b) * cfg->m_win + (size_t)t];
                                if (!bgf_is_zero(ws, S.nw)) {
                                    BigGF tmp;
                                    bgf_mul(&S, &S.emb[vec[w]], ws, &tmp);
                                    bgf_xor_inplace(&dst_ws[(size_t)b * cfg->m_win + (size_t)t], &tmp, S.nw);
                                }
                            }
                        }
                    }
                }
                for (int q_idx = 0; q_idx < d_H; ++q_idx) {
                    uint32_t v = vec[d_cur + q_idx];
                    dst_w[a * d_H + q_idx] = v;
                    if (v) {
                        size_t h_off = ((size_t)a * d_H + q_idx) * cfg->m_win;
                        for (int t = 0; t < cfg->m_win; ++t) {
                            BigGF tmp;
                            bgf_mul(&S, &S.emb[v], &H_bgf[h_off + (size_t)t], &tmp);
                            bgf_xor_inplace(&dst_ws[(size_t)a * cfg->m_win + (size_t)t], &tmp, S.nw);
                        }
                    }
                }
                new_d++;
                assert(new_d < max_free);
            }
            memcpy(aff_p, new_p, (size_t)((a + 1) * d_H) * sizeof(uint32_t));
            memcpy(p_sig_c, new_p_sig, (size_t)(a + 1) * (size_t)cfg->m_win * sizeof(BigGF));
            if (new_d > 0) {
                memcpy(aff_W, new_W, (size_t)new_d * (size_t)K_GX * sizeof(uint32_t));
                memcpy(w_sig_c, new_w_sig, (size_t)new_d * (size_t)K * (size_t)cfg->m_win * sizeof(BigGF));
            }
            d_cur = new_d;
        }
        free(p_sig_c); free(w_sig_c); free(new_w_sig); free(new_p_sig);

        assert(d_cur <= L_sd);
        if (d_cur > max_rfree) max_rfree = d_cur;
        sum_rfree += d_cur;

        /* Verify msg1 lies in aff_p + span(aff_W[0..d_cur-1]) (and msg2 too if dual_injected!) */
        int n_targets = do_dual ? 2 : 1;
        for (int tgt = 0; tgt < n_targets; ++tgt) {
            const uint32_t *m_true = (tgt == 0) ? msg1 : msg2;
            /* Check if (m_true ^ aff_p) is in span(aff_W[0..d_cur-1]) */
            uint32_t *chk = (uint32_t *)malloc(safe_sz(K_GX) * safe_sz(d_cur + 1) * sizeof(uint32_t));
            assert(chk);
            for (int j = 0; j < K_GX; ++j) {
                for (int w = 0; w < d_cur; ++w) chk[(size_t)j * (d_cur + 1) + w] = aff_W[(size_t)w * K_GX + j];
                chk[(size_t)j * (d_cur + 1) + d_cur] = m_true[j] ^ aff_p[j];
            }
            int rk_chk = rref_small(&Fbase, chk, K_GX, d_cur + 1, piv_chk);
            for (int i = 0; i < rk_chk; ++i) assert(piv_chk[i] < d_cur);
            free(chk);
        }
        if (do_dual) assert(d_cur >= 1); /* Two distinct codewords MUST force dim >= 1! */
        pass_cnt++;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (double)(ts1.tv_sec - ts0.tv_sec) + 1e-9 * (double)(ts1.tv_nsec - ts0.tv_nsec);

    double mu = (double)cfg->k_pole / (double)T.N;
    double R_ag = (double)K / (double)T.N;
    double R_tr = ((double)K * (double)d_H) / ((double)T.N * (double)r_ext);
    double delta = (double)cfg->n_err / (double)T.N;
    double dJ_mu = 1.0 - sqrt(mu);
    double dJ_Rag = 1.0 - sqrt(R_ag);
    double dJ_Rtr = 1.0 - sqrt(R_tr);
    assert(delta > dJ_mu);

    printf(
        "  [C PASS %d/%d | %5.2fs] %-22s | N=%4d g=%3d K=%3d | r=%2d dH=%2d m=%2d (R%d e_g=%d e1=%d) | "
        "e=%4d/%4d (d=%.4f > dJ_mu=%.4f, dJ_Rag=%.4f, dJ_Rtr=%.4f) | dim=%d/%.2f<=%d (dual=%s)\n",
        pass_cnt, cfg->n_trials, elapsed, cfg->name, T.N, T.g, K, r_ext, d_H, cfg->m_win,
        (e_gam == 1) ? 1 : 2, e_gam, e1,
        cfg->n_err, T.N, delta, dJ_mu, dJ_Rag, dJ_Rtr, max_rfree,
        (double)sum_rfree / (double)cfg->n_trials, L_sd,
        dual_injected ? "2-CW OK" : "n/a"
    );

    free(aff_p); free(aff_W); free(new_W); free(new_p); free(blk_sys);
    free(coords_tmp); free(piv_c); free(is_p); free(x0); free(vec); free(piv_chk);
    free(mat); free(sol); free(u_word); free(u_sig);
    free(msg1); free(msg2); free(cw1); free(cw2); free(perm);
    free(A0_ser); free(Ar_ser);
    free(H_bgf); free(H_coords);
    free(ev_c); free(ser_c); free(ev_a0); free(ser_a0); free(ev_ar); free(ser_ar); free(nu_list);
    rr_spec_free(&sp_c); rr_spec_free(&sp_a0); rr_spec_free(&sp_ar);
    tower_free(&T);
    coord_map_free(&CM);
    gf_small_free(&Fbase);
}

/* Live C witness of Obstruction A1 on GS95 Level 3 / F_16! */
static void verify_untwisted_obstruction_c(void) {
    GFSmall F16;
    gf_small_init(&F16, 4);
    BigGFSpec S;
    int taps[2] = {27, 0};
    bgf_spec_init(&S, 204, 2, taps, &F16);
    CoordMap CM;
    coord_map_init(&CM, &S, &F16);
    TowerData T;
    tower_init(&T, &F16, TOWER_GS95_L3, 80);
    RRSpec sp;
    rr_spec_build(&T, 64, &sp);
    int K = sp.dim;
    assert(K == 15);
    /* Untwisted operator L(f) = f + sigma(f) on L_{E_3}(64 Q_inf): every h in L_{F_3}(64 Q_inf) is in ker(L)! */
    int r = S.r_ext;
    uint32_t *L_mat = (uint32_t *)calloc(safe_sz(r) * safe_sz(r), sizeof(uint32_t));
    uint32_t c_out[64];
    for (int j = 0; j < r; ++j) {
        BigGF ej = CM.basis_el[j], sej, diff;
        bgf_frob(&S, &ej, 1, &sej);
        diff = ej;
        bgf_xor_inplace(&diff, &sej, S.nw);
        biggf_to_coords(&CM, &S, &diff, c_out);
        for (int u = 0; u < r; ++u) L_mat[u * r + j] = c_out[u];
    }
    int rk = rref_small(&F16, L_mat, r, r, NULL);
    int null_per_coord = r - rk;
    assert(null_per_coord == 1);
    printf(
        "  [C OBSTRUCTION A1 PASS] Untwisted GS95 Level 3 / F_16 (g=57, N=240, K=%d): "
        "ker(id + sigma) per coeff has dim=%d => total dim_{F_16} ker = %d == K (FULL EXPLOSION!)\n",
        K, null_per_coord, K * null_per_coord
    );
    free(L_mat);
    rr_spec_free(&sp);
    tower_free(&T);
    coord_map_free(&CM);
    gf_small_free(&F16);
}

int main(int argc, char **argv) {
    int limit = 4;
    if (argc > 1 && (strcmp(argv[1], "--asan-fast") == 0 || strcmp(argv[1], "--fast") == 0)) limit = 3;
    printf("========================================================================================================================================\n");
    printf("FRONT 2 COMPILED-C LIVE BEYOND-JOHNSON DECODER FOR CONSTANT-BASE-FIELD FROBENIUS GS95/GS96 TOWER SUBCODES (LEVELS 2 & 3!)\n");
    printf("========================================================================================================================================\n");

    const TowerTestCfg cfgs[4] = {
        {
            .name = "GS95 L3/F_16 (4b, L3!)",
            .b_base = 4, .kind = TOWER_GS95_L3,
            .B_ext = 204, .n_taps = 2, .taps = {27, 0, 0, 0},
            .e_aux = 3, .k_pole = 64, .m_win = 16, .n_err = 118, .n_trials = 3, .n_threads = 1
        },
        {
            .name = "GS96 L2/F_64 (6b, L2)",
            .b_base = 6, .kind = TOWER_GS96_L2,
            .B_ext = 150, .n_taps = 2, .taps = {53, 0, 0, 0},
            .e_aux = 2, .k_pole = 112, .m_win = 10, .n_err = 262, .n_trials = 3, .n_threads = 1
        },
        {
            .name = "GS95 L2/F_64 (>dJ_Rtr!)",
            .b_base = 6, .kind = TOWER_GS95_L2,
            .B_ext = 438, .n_taps = 2, .taps = {65, 0, 0, 0},
            .e_aux = 2, .k_pole = 136, .m_win = 10, .n_err = 312, .n_trials = 3, .n_threads = 4
        },
        {
            .name = "GS95 L3/F_64 (6b, L3!)",
            .b_base = 6, .kind = TOWER_GS95_L3,
            .B_ext = 114, .n_taps = 4, .taps = {5, 3, 2, 0},
            .e_aux = 3, .k_pole = 960, .m_win = 6, .n_err = 2136, .n_trials = 1, .n_threads = 8
        }
    };

    for (int i = 0; i < limit; ++i) {
        run_tower_config(&cfgs[i]);
    }
    verify_untwisted_obstruction_c();

    printf("\nALL %d COMPILED-C BEYOND-JOHNSON TOWER CONFIGS + OBSTRUCTION WITNESS PASSED WITH ZERO ERRORS!\n", limit);
    return 0;
}
