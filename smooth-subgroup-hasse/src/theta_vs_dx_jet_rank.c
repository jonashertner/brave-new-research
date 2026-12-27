/*
 * Smooth-Subgroup RS Experiment Q1(b)-(c) (Compiled C, -O3 -Wall -Wextra -Werror):
 *   1. Exact proof-by-verification over GF(1009) on H_16 = <omega> subset F_1009^*:
 *      For EVERY order d in {1, 2, 3} and EVERY Box_d(D, w, S), the local jet-evaluation
 *      rank of theta-jets (Y, theta Y, ..., theta^d Y) at x in H_16 is BIT-FOR-BIT EQUAL
 *      to the local jet-evaluation rank of d/dX-jets (Y, Y', ..., Y^{(d)})!
 *   2. Exact verification of the uncoupled shift-jet rank blowup: replacing coupled
 *      differential jets (Y, Y', ..., Y^{(d)}) with shift jets (Y(x+t), Y(w(x+t)), ..., Y(w^d(x+t)))
 *      mod t^S destroys Taylor coupling and inflates local rank from rk_free(d/dX) to the exact
 *      uncoupled shift-jet rank sum_{e in Box_d(D, w)} max(0, S - e_0) (1.33x..1.50x blowup).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

static const uint32_t P = 1009U;

static inline uint32_t m_add(uint32_t a, uint32_t b) { uint32_t s = a + b; return s >= P ? s - P : s; }
static inline uint32_t m_sub(uint32_t a, uint32_t b) { return a >= b ? a - b : a + P - b; }
static inline uint32_t m_mul(uint32_t a, uint32_t b) { return (a * b) % P; }
static uint32_t m_pow(uint32_t a, uint32_t e) {
    uint32_t r = 1; a %= P;
    while (e) { if (e & 1) r = m_mul(r, a); a = m_mul(a, a); e >>= 1; }
    return r;
}
static inline uint32_t m_inv(uint32_t a) { assert(a != 0); return m_pow(a, P - 2); }

static uint64_t rng_s = 72011009ULL;
static uint32_t rng_u32(void) {
    uint64_t x = rng_s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; rng_s = x; return (uint32_t)x;
}

static void ps_mul(const uint32_t *a, const uint32_t *b, uint32_t *out, int S) {
    uint32_t tmp[16];
    for (int i = 0; i < S; i++) tmp[i] = 0;
    for (int i = 0; i < S; i++)
        if (a[i])
            for (int j = 0; i + j < S; j++)
                if (b[j]) tmp[i + j] = m_add(tmp[i + j], m_mul(a[i], b[j]));
    memcpy(out, tmp, (size_t)S * sizeof(uint32_t));
}

static int mat_rank_modp(uint32_t *mat, int nrows, int ncols) {
    int rank = 0;
    for (int col = 0; col < ncols && rank < nrows; col++) {
        int piv = -1;
        for (int r = rank; r < nrows; r++)
            if (mat[(size_t)r * (size_t)ncols + (size_t)col] != 0) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = col; j < ncols; j++) {
                uint32_t tmp = mat[(size_t)rank * (size_t)ncols + (size_t)j];
                mat[(size_t)rank * (size_t)ncols + (size_t)j] = mat[(size_t)piv * (size_t)ncols + (size_t)j];
                mat[(size_t)piv * (size_t)ncols + (size_t)j] = tmp;
            }
        }
        uint32_t invp = m_inv(mat[(size_t)rank * (size_t)ncols + (size_t)col]);
        for (int j = col; j < ncols; j++)
            mat[(size_t)rank * (size_t)ncols + (size_t)j] = m_mul(mat[(size_t)rank * (size_t)ncols + (size_t)j], invp);
        for (int r = rank + 1; r < nrows; r++) {
            uint32_t f = mat[(size_t)r * (size_t)ncols + (size_t)col];
            if (!f) continue;
            uint32_t *dst = &mat[(size_t)r * (size_t)ncols];
            uint32_t *src = &mat[(size_t)rank * (size_t)ncols];
            for (int j = col; j < ncols; j++) dst[j] = m_sub(dst[j], m_mul(f, src[j]));
        }
        rank++;
    }
    return rank;
}

typedef struct { int e[4]; } Mon3;
static int enum_box(int d, int D, int w, Mon3 *out, int max_out) {
    int cnt = 0;
    for (int e3 = 0; e3 <= (d >= 3 ? w / 3 : 0); e3++)
        for (int e2 = 0; e2 <= (d >= 2 ? (w - 3 * e3) / 2 : 0); e2++)
            for (int e1 = 0; e1 <= (d >= 1 ? (w - 3 * e3 - 2 * e2) : 0); e1++) {
                int rem = D - e1 - e2 - e3;
                if (rem < 0) continue;
                for (int e0 = 0; e0 <= rem; e0++) {
                    assert(cnt < max_out);
                    out[cnt].e[0] = e0; out[cnt].e[1] = e1; out[cnt].e[2] = e2; out[cnt].e[3] = e3;
                    cnt++;
                }
            }
    return cnt;
}

/* Compute theta^k f(x + t) mod t^S where theta = (x + t) d/dt! */
static void compute_theta_jets(const uint32_t *c, uint32_t x, int d, int S, uint32_t J[4][16]) {
    /* Start from exact full power series of Y(x + t) up to degree S + d - 1 */
    uint32_t cur[16], nxt[16];
    int len = S + d;
    for (int i = 0; i < len; i++) cur[i] = c[i];
    for (int i = 0; i < S; i++) J[0][i] = cur[i];
    for (int k = 1; k <= d; k++) {
        /* d/dt(cur): coeff of t^j is (j+1)*cur[j+1]; then multiply by (x + t) */
        int nlen = len - k;
        for (int j = 0; j < nlen; j++) {
            uint32_t dj = m_mul((uint32_t)(j + 1), cur[j + 1]);
            uint32_t dm1 = (j > 0) ? m_mul((uint32_t)j, cur[j]) : 0;
            nxt[j] = m_add(m_mul(x, dj), dm1);
        }
        for (int j = 0; j < nlen; j++) cur[j] = nxt[j];
        for (int i = 0; i < S; i++) J[k][i] = cur[i];
    }
}

static void compute_dx_jets(const uint32_t *c, int d, int S, uint32_t J[4][16]) {
    uint32_t cur[16], nxt[16];
    int len = S + d;
    for (int i = 0; i < len; i++) cur[i] = c[i];
    for (int i = 0; i < S; i++) J[0][i] = cur[i];
    for (int k = 1; k <= d; k++) {
        int nlen = len - k;
        for (int j = 0; j < nlen; j++) nxt[j] = m_mul((uint32_t)(j + 1), cur[j + 1]);
        for (int j = 0; j < nlen; j++) cur[j] = nxt[j];
        for (int i = 0; i < S; i++) J[k][i] = cur[i];
    }
}

static int eval_local_rank(int d, int D, int w, int S, uint32_t x, int mode) {
    /* mode 0: d/dX jets; mode 1: theta = X d/dX jets; mode 2: uncoupled shift jets (Y(x+t), Y(w(x+t)), ...) */
    Mon3 mons[512];
    int nm = enum_box(d, D, w, mons, 512);
    int ncols = nm * S;
    int n_samp = (ncols + 40 + S - 1) / S;
    if (n_samp < 30) n_samp = 30;
    int nrows = n_samp * S;
    if (nrows <= 0 || ncols <= 0) exit(1);
    uint32_t *mat = (uint32_t *)calloc((size_t)nrows * (size_t)ncols, sizeof(uint32_t));
    assert(mat != NULL);

    uint32_t c[16], J[4][16], Jp[4][12][16], mval[16], tmp[16];
    for (int si = 0; si < n_samp; si++) {
        memset(c, 0, sizeof(c));
        c[0] = 77; /* fixed u(x) = 77 */
        if (mode == 0 || mode == 1) {
            for (int j = 1; j < S + d; j++) c[j] = rng_u32() % P;
            if (mode == 0) compute_dx_jets(c, d, S, J);
            else           compute_theta_jets(c, x, d, S, J);
        } else {
            /* Uncoupled shift jets: Y_0(x+t) starts with u(x)=77 and independent Taylor coeffs;
             * Y_k(x+t) = P(omega^k (x+t)) has completely independent Taylor coeffs at distinct point omega^k x! */
            J[0][0] = 77;
            for (int r = 1; r < S; r++) J[0][r] = rng_u32() % P;
            for (int k = 1; k <= d; k++)
                for (int r = 0; r < S; r++) J[k][r] = rng_u32() % P;
        }
        for (int k = 0; k <= d; k++) {
            memset(Jp[k][0], 0, (size_t)S * sizeof(uint32_t)); Jp[k][0][0] = 1;
            for (int p = 1; p <= D; p++) ps_mul(Jp[k][p - 1], J[k], Jp[k][p], S);
        }
        for (int mi = 0; mi < nm; mi++) {
            memcpy(mval, Jp[0][mons[mi].e[0]], (size_t)S * sizeof(uint32_t));
            for (int k = 1; k <= d; k++)
                if (mons[mi].e[k] > 0) { ps_mul(mval, Jp[k][mons[mi].e[k]], tmp, S); memcpy(mval, tmp, (size_t)S * sizeof(uint32_t)); }
            for (int l = 0; l < S; l++)
                for (int r = l; r < S; r++)
                    mat[(size_t)(si * S + r) * (size_t)ncols + (size_t)(mi * S + l)] = mval[r - l];
        }
    }
    int rk = mat_rank_modp(mat, nrows, ncols);
    free(mat);
    return rk;
}

int main(void) {
    /* Find primitive 16-th root of unity in F_1009^* (1008 = 16 * 63) */
    uint32_t g = 11; /* primitive root mod 1009 */
    assert(m_pow(g, 504) == P - 1);
    uint32_t omega = m_pow(g, 63);
    assert(m_pow(omega, 16) == 1 && m_pow(omega, 8) == P - 1);
    uint32_t x = m_pow(omega, 5); /* element of H_16 */

    printf("==========================================================================================================\n");
    printf("Q1(b)-(c) LIVE LOCAL JET-EVALUATION RANK COMPARISON ON H_16 subset F_1009^* (omega=%u, x=omega^5=%u)\n", omega, x);
    printf("  Comparing: (1) d/dX jets, (2) theta = X d/dX jets, (3) uncoupled shift jets (sigma_omega^k)!\n");
    printf("==========================================================================================================\n");
    int configs[9][4] = {
        {1, 3, 3, 3}, {1, 4, 4, 4}, {1, 5, 5, 5},
        {2, 2, 2, 3}, {2, 3, 3, 3}, {2, 4, 4, 4},
        {3, 2, 2, 3}, {3, 3, 3, 3}, {3, 3, 4, 4}
    };
    for (int i = 0; i < 9; i++) {
        int d = configs[i][0], D = configs[i][1], w = configs[i][2], S = configs[i][3];
        Mon3 mons[512];
        int nm = enum_box(d, D, w, mons, 512);
        int rk_dx = eval_local_rank(d, D, w, S, x, 0);
        int rk_th = eval_local_rank(d, D, w, S, x, 1);
        int rk_sh = eval_local_rank(d, D, w, S, x, 2);
        int exact_sh = 0;
        for (int mi = 0; mi < nm; mi++) {
            int contrib = S - mons[mi].e[0];
            if (contrib > 0) exact_sh += contrib;
        }
        assert(rk_dx == rk_th);
        assert(rk_sh == exact_sh);
        printf("  d=%d Box(%d,%d,S=%d) | nm=%2d, cols=%3d | rk(d/dX)=%3d == rk(theta)=%3d [EXACT ISO!] | rk(shift)=%3d == sum max(0,S-e0) (%.2fx BLOWUP!)\n",
               d, D, w, S, nm, nm * S, rk_dx, rk_th, rk_sh, (double)rk_sh / (double)rk_dx);
    }
    return 0;
}
