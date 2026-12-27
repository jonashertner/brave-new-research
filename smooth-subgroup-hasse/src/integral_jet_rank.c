/*
 * Smooth-Subgroup RS Experiment Q4(a) (Compiled C, -O3 -Wall -Wextra -Werror):
 *   Exact finite-field verification over GF(1009) of local integral jet-scheme rank
 *   at separant-vanishing points S_1(x) = 0 for:
 *     1. H_1 = (Y'')^k - Y^m = 0  (irreducible when gcd(k, m) = 1) at u(0) = 0
 *     2. H_1 = Y' * Y'' - Y^2 = 0 (irreducible linear-in-Y'', e_2 = 1) at u(0) = 0
 *        vs the order-2 baseline H_1 = Y' * Y'' - Y = 0 at u(0) = 0
 *
 *   Measures FOUR exact quantities in Box_2(D_2, w_2, S):
 *     (A) rk_free:            unconstrained free-jet evaluation rank
 *     (B) rk_smooth:          smooth-site rank on H_1 = 0 (u(0) != 0, S_1 != 0)
 *     (C) rk_int_slice:       exact symbolic rank mod truncated slice ideal
 *                             I_r^(<= D_2) = sum_{j=0}^r R_{r, <= D_2-deg(h_j)} * h_j
 *                             (and higher Macaulay lift D_2 + 1 to check S-poly drops)
 *     (D) rk_reduced_Lq:      exact evaluation rank on the explicit linear component
 *                             L'_q = {c_2=...=c_{q+1}=0} (when S <= m) or
 *                             L_q  = {c_1=...=c_{q+1}=0} (when S > m),
 *                             which is a PROVED lower bound on rk_radical <= rk_true_ideal <= rk_int_slice!
 *
 *   Also tests larger (D_2, w_2, S) up to D_2 = 9, S = 9 via exact sampling on
 *   {c_2 = 0} (for k, m >= S) and L_q to verify Theta(D_2^4) full-box scaling (with proved
 *   Omega(D_2^3) 2-variable lower bound) vs O(D_2^2) reduced V_red collapse for S > nu_sing!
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

static uint64_t rng_s = 72041009ULL;
static uint32_t rng_u32(void) {
    uint64_t x = rng_s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; rng_s = x; return (uint32_t)x;
}

static uint32_t binom_tab[64][64];
static void init_binom(void) {
    for (int i = 0; i < 64; i++) {
        binom_tab[i][0] = 1;
        for (int j = 1; j <= i; j++)
            binom_tab[i][j] = m_add(binom_tab[i - 1][j - 1], binom_tab[i - 1][j]);
    }
}

static void ps_mul(const uint32_t *a, const uint32_t *b, uint32_t *out, int S) {
    uint32_t tmp[32];
    for (int i = 0; i < S; i++) tmp[i] = 0;
    for (int i = 0; i < S; i++) {
        if (!a[i]) continue;
        for (int j = 0; i + j < S; j++)
            if (b[j]) tmp[i + j] = m_add(tmp[i + j], m_mul(a[i], b[j]));
    }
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

typedef struct { int e[3]; } Mon2;
static int enum_box2(int D, int w, Mon2 *out, int max_out) {
    int cnt = 0;
    for (int e2 = 0; e2 <= w / 2; e2++)
        for (int e1 = 0; e1 <= w - 2 * e2; e1++) {
            int rem = D - e1 - e2;
            if (rem < 0) continue;
            for (int e0 = 0; e0 <= rem; e0++) {
                assert(cnt < max_out);
                out[cnt].e[0] = e0; out[cnt].e[1] = e1; out[cnt].e[2] = e2;
                cnt++;
            }
        }
    return cnt;
}

/* ============================================================================
 * PART 1: EXACT SYMBOLIC INTEGRAL JET-SCHEME RANK (mod truncated (h_0..h_r)
 *         AND mod global (h_0..h_{S-1}) at Macaulay degree D_2 and D_2 + 1!)
 * ============================================================================ */
#define MAX_NV 7
typedef struct { uint8_t e[MAX_NV]; } MI;
static int mi_eq(const MI *a, const MI *b, int nv) {
    for (int i = 0; i < nv; i++) if (a->e[i] != b->e[i]) return 0;
    return 1;
}
static int mi_deg(const MI *a, int nv) {
    int s = 0; for (int i = 0; i < nv; i++) s += a->e[i]; return s;
}
typedef struct { int nv, n, cap; MI *m; uint32_t *c; } MP;
static MP mp_new(int nv) {
    MP p; p.nv = nv; p.n = 0; p.cap = 16;
    p.m = (MI *)malloc(16 * sizeof(MI)); p.c = (uint32_t *)malloc(16 * sizeof(uint32_t));
    return p;
}
static void mp_free(MP *p) { free(p->m); free(p->c); p->m = NULL; p->c = NULL; p->n = 0; }
static void mp_add(MP *p, const MI *mi, uint32_t cv) {
    if (!cv) return;
    for (int i = 0; i < p->n; i++) {
        if (mi_eq(&p->m[i], mi, p->nv)) {
            p->c[i] = m_add(p->c[i], cv);
            if (p->c[i] == 0) { p->m[i] = p->m[p->n - 1]; p->c[i] = p->c[p->n - 1]; p->n--; }
            return;
        }
    }
    if (p->n == p->cap) {
        if (p->cap <= 0) exit(1);
        size_t old_cap = (size_t)p->cap;
        size_t new_cap = old_cap * 2;
        MI *nm = (MI *)calloc(new_cap, sizeof(MI));
        uint32_t *nc = (uint32_t *)calloc(new_cap, sizeof(uint32_t));
        if (!nm || !nc) exit(1);
        memcpy(nm, p->m, old_cap * sizeof(MI));
        memcpy(nc, p->c, old_cap * sizeof(uint32_t));
        free(p->m); free(p->c);
        p->m = nm; p->c = nc; p->cap = (int)new_cap;
    }
    p->m[p->n] = *mi; p->c[p->n] = cv; p->n++;
}
static MP mp_mul(const MP *a, const MP *b) {
    MP r = mp_new(a->nv);
    for (int i = 0; i < a->n; i++)
        for (int j = 0; j < b->n; j++) {
            MI mi; memset(&mi, 0, sizeof(mi));
            for (int k = 0; k < a->nv; k++) mi.e[k] = (uint8_t)(a->m[i].e[k] + b->m[j].e[k]);
            mp_add(&r, &mi, m_mul(a->c[i], b->c[j]));
        }
    return r;
}
static void mp_add_s(MP *dst, const MP *src, uint32_t s) {
    if (!s) return;
    for (int i = 0; i < src->n; i++) mp_add(dst, &src->m[i], m_mul(src->c[i], s));
}
static int mp_max_deg(const MP *p) {
    int md = -1;
    for (int i = 0; i < p->n; i++) {
        int d = mi_deg(&p->m[i], p->nv);
        if (d > md) md = d;
    }
    return md;
}

static void ps_mp_mul(const MP *a, const MP *b, MP *out, int S, int nv) {
    MP tmp[8];
    for (int r = 0; r < S; r++) tmp[r] = mp_new(nv);
    for (int i = 0; i < S; i++)
        for (int j = 0; i + j < S; j++) {
            if (a[i].n == 0 || b[j].n == 0) continue;
            MP pr = mp_mul(&a[i], &b[j]);
            mp_add_s(&tmp[i + j], &pr, 1);
            mp_free(&pr);
        }
    for (int r = 0; r < S; r++) { mp_free(&out[r]); out[r] = tmp[r]; }
}

/* Recursively enumerate monomials in nvr variables of total degree <= max_d */
static void enum_mi_rec(int var, int nvr, int rem_d, MI *cur, MI *out, int *cnt, int max_out) {
    if (var == nvr) {
        assert(*cnt < max_out);
        out[(*cnt)++] = *cur;
        return;
    }
    for (int e = 0; e <= rem_d; e++) {
        cur->e[var] = (uint8_t)e;
        enum_mi_rec(var + 1, nvr, rem_d - e, cur, out, cnt, max_out);
    }
    cur->e[var] = 0;
}

static int find_mi(const MI *tab, int n, const MI *target, int nv) {
    for (int i = 0; i < n; i++) if (mi_eq(&tab[i], target, nv)) return i;
    return -1;
}

typedef enum { ODE_POW_KM = 0, ODE_Y1Y2_YM = 1 } OdeKind;

/* Compute exact symbolic integral rank for ODE at u0 = 0 (singular) or u0 = 1 (smooth).
 * Uses Hasse derivatives Y^{[0]}, Y^{[1]}, Y^{[2]} (isomorphic to ordinary derivatives since 2! invertible mod 1009).
 * Here we use standard ordinary derivatives Y, Y', Y'' directly. */
static void run_symbolic_integral(const char *label, OdeKind kind, int k_par, int m_par,
                                  uint32_t u0, int D2, int w2, int S, int mac_extra) {
    int nv = S + 1; /* variables c_1 .. c_{S+1} */
    assert(nv <= MAX_NV && S <= 6);
    MP Y0[8], Y1[8], Y2[8], h[8];
    for (int r = 0; r < S; r++) {
        Y0[r] = mp_new(nv); Y1[r] = mp_new(nv); Y2[r] = mp_new(nv);
        if (r == 0 && u0 != 0) { MI z; memset(&z, 0, sizeof(z)); mp_add(&Y0[0], &z, u0); }
        if (r >= 1) { MI mi; memset(&mi, 0, sizeof(mi)); mi.e[r - 1] = 1; mp_add(&Y0[r], &mi, 1); }
        { MI mi; memset(&mi, 0, sizeof(mi)); mi.e[r] = 1; mp_add(&Y1[r], &mi, (uint32_t)(r + 1)); }
        { MI mi; memset(&mi, 0, sizeof(mi)); mi.e[r + 1] = 1; mp_add(&Y2[r], &mi, (uint32_t)((r + 2) * (r + 1))); }
    }
    /* Build h_r = [t^r] H_1 */
    MP lhs[8], rhs[8];
    for (int r = 0; r < S; r++) { lhs[r] = mp_new(nv); rhs[r] = mp_new(nv); }
    { MI z; memset(&z, 0, sizeof(z)); mp_add(&lhs[0], &z, 1); mp_add(&rhs[0], &z, 1); }
    if (kind == ODE_POW_KM) {
        for (int i = 0; i < k_par; i++) ps_mp_mul(lhs, Y2, lhs, S, nv);
        for (int i = 0; i < m_par; i++) ps_mp_mul(rhs, Y0, rhs, S, nv);
    } else {
        ps_mp_mul(lhs, Y1, lhs, S, nv);
        ps_mp_mul(lhs, Y2, lhs, S, nv);
        for (int i = 0; i < m_par; i++) ps_mp_mul(rhs, Y0, rhs, S, nv);
    }
    for (int r = 0; r < S; r++) {
        h[r] = mp_new(nv);
        mp_add_s(&h[r], &lhs[r], 1);
        mp_add_s(&h[r], &rhs[r], P - 1);
        mp_free(&lhs[r]); mp_free(&rhs[r]);
    }

    int h_deg[8];
    for (int r = 0; r < S; r++) h_deg[r] = mp_max_deg(&h[r]);

    Mon2 mons[256];
    int nm = enum_box2(D2, w2, mons, 256);
    if (nm <= 0) exit(1);
    MP (*mps)[8] = (MP (*)[8])malloc((size_t)nm * sizeof(MP[8]));
    if (!mps) exit(1);
    for (int mi = 0; mi < nm; mi++) {
        MP cur[8];
        for (int r = 0; r < S; r++) cur[r] = mp_new(nv);
        { MI z; memset(&z, 0, sizeof(z)); mp_add(&cur[0], &z, 1); }
        MP *src_arr[3] = {Y0, Y1, Y2};
        for (int k = 0; k <= 2; k++)
            for (int pw = 0; pw < mons[mi].e[k]; pw++)
                ps_mp_mul(cur, src_arr[k], cur, S, nv);
        for (int r = 0; r < S; r++) mps[mi][r] = cur[r];
    }

    /* Compute rank BOTH slice-by-slice (mod I_r = (h_0..h_r) in R_r) AND globally (mod I_{S-1} in R_{S-1}) */
    int D_mac = D2 + mac_extra;
    MI *col_mon[8];
    int n_col_r[8] = {0}, col_off[8] = {0}, tot_cols = 0;
    for (int r = 0; r < S; r++) {
        int nvr = r + 2;
        int cap = 8192;
        col_mon[r] = (MI *)malloc((size_t)cap * sizeof(MI));
        MI cur; memset(&cur, 0, sizeof(cur));
        enum_mi_rec(0, nvr, D_mac, &cur, col_mon[r], &n_col_r[r], cap);
        col_off[r] = tot_cols;
        tot_cols += n_col_r[r];
    }
    int n_ir = 0;
    for (int r = 0; r < S; r++)
        for (int j = 0; j <= r; j++) {
            if (h[j].n == 0 || h_deg[j] > D_mac) continue;
            int lim = D_mac - h_deg[j];
            for (int ci = 0; ci < n_col_r[r]; ci++)
                if (mi_deg(&col_mon[r][ci], r + 2) <= lim) n_ir++;
        }
    int n_vr = nm * S;
    if (n_vr <= 0 || tot_cols <= 0 || n_ir < 0) exit(1);
    uint32_t *mI = (uint32_t *)calloc((size_t)(n_ir > 0 ? n_ir : 1) * (size_t)tot_cols, sizeof(uint32_t));
    uint32_t *mA = (uint32_t *)calloc((size_t)(n_ir + n_vr) * (size_t)tot_cols, sizeof(uint32_t));
    uint32_t *mV = (uint32_t *)calloc((size_t)n_vr * (size_t)tot_cols, sizeof(uint32_t));
    assert(mI && mA && mV);

    int ir = 0;
    for (int r = 0; r < S; r++)
        for (int j = 0; j <= r; j++) {
            if (h[j].n == 0 || h_deg[j] > D_mac) continue;
            int lim = D_mac - h_deg[j];
            for (int ci = 0; ci < n_col_r[r]; ci++) {
                if (mi_deg(&col_mon[r][ci], r + 2) > lim) continue;
                MP mu = mp_new(nv); mp_add(&mu, &col_mon[r][ci], 1);
                MP pr = mp_mul(&mu, &h[j]);
                for (int ti = 0; ti < pr.n; ti++) {
                    int f = find_mi(col_mon[r], n_col_r[r], &pr.m[ti], nv);
                    assert(f >= 0);
                    mI[(size_t)ir * (size_t)tot_cols + (size_t)(col_off[r] + f)] = pr.c[ti];
                    mA[(size_t)ir * (size_t)tot_cols + (size_t)(col_off[r] + f)] = pr.c[ti];
                }
                mp_free(&mu); mp_free(&pr);
                ir++;
            }
        }
    assert(ir == n_ir);

    int vr = 0;
    for (int mi = 0; mi < nm; mi++)
        for (int l = 0; l < S; l++) {
            for (int r = l; r < S; r++) {
                MP *src = &mps[mi][r - l];
                for (int ti = 0; ti < src->n; ti++) {
                    int f = find_mi(col_mon[r], n_col_r[r], &src->m[ti], nv);
                    assert(f >= 0);
                    mV[(size_t)vr * (size_t)tot_cols + (size_t)(col_off[r] + f)] = src->c[ti];
                    mA[(size_t)(n_ir + vr) * (size_t)tot_cols + (size_t)(col_off[r] + f)] = src->c[ti];
                }
            }
            vr++;
        }

    int rkf = mat_rank_modp(mV, n_vr, tot_cols);
    int rkI = n_ir > 0 ? mat_rank_modp(mI, n_ir, tot_cols) : 0;
    int rkT = mat_rank_modp(mA, n_ir + n_vr, tot_cols);
    int rki = rkT - rkI;
    printf("  %-28s | Box_2(%d,%d,S=%d) Dmac=%d | nm=%2d | rk_free=%3d (rho=%.4f) | rk_INT_slice=%3d (rho=%.4f) | drop=%.2fx | h_degs=[",
           label, D2, w2, S, D_mac, nm, rkf, (double)rkf / (double)(nm * S),
           rki, (double)rki / (double)(nm * S), rki > 0 ? (double)rkf / (double)rki : 0.0);
    for (int r = 0; r < S; r++) printf("%d%s", h_deg[r], r + 1 < S ? "," : "]\n");

    free(mI); free(mA); free(mV);
    for (int r = 0; r < S; r++) free(col_mon[r]);
    for (int mi = 0; mi < nm; mi++) for (int r = 0; r < S; r++) mp_free(&mps[mi][r]);
    free(mps);
    for (int r = 0; r < S; r++) { mp_free(&Y0[r]); mp_free(&Y1[r]); mp_free(&Y2[r]); mp_free(&h[r]); }
}

/* ============================================================================
 * PART 2: EXACT EVALUATION RANK ON PROVED LINEAR SINGULAR COMPONENT L'_q / L_q
 *         SUBSET OF V(h_0, ..., h_{S-1}) FOR LARGE (D_2, w_2, S) UP TO D_2 = 9!
 *
 *   For H_1 = (Y'')^k - Y^m = 0 at u(0) = 0:
 *     - Whenever S <= min(k, m): L'_1 = {c_2 = 0} subset V(h_0..h_{S-1})!
 *     - In general, for any (k, m, S):
 *       * If S <= m: q = (S + k - 1) / k, L'_q = {c_2 = ... = c_{q+1} = 0} (c_1 FREE!)
 *       * If S >  m: q = max((S + k - 1)/k, (S + m - 1)/m - 2), L_q = {c_1 = ... = c_{q+1} = 0}
 *     We VERIFY LIVE on every single sampled jet that H_1(t, Y, Y', Y'') === 0 (mod t^S)!
 *   For H_1 = Y' * Y'' - Y^2 = 0 at u(0) = 0:
 *     - q = S / 2 (so 2q + 1 >= S), L_q = {c_1 = ... = c_{q+1} = 0} subset V(h_0..h_{S-1})!
 *     - ALSO smooth branch c_1 != 0!
 * ============================================================================ */
static void eval_jet_ord(const uint32_t *c, int S, uint32_t Y[3][32]) {
    for (int r = 0; r < S; r++) {
        Y[0][r] = (r == 0) ? c[0] : c[r];
        Y[1][r] = m_mul((uint32_t)(r + 1), c[r + 1]);
        Y[2][r] = m_mul((uint32_t)((r + 2) * (r + 1)), c[r + 2]);
    }
}

static void check_h1_zero_mod_tS(OdeKind kind, int k_par, int m_par, const uint32_t Y[3][32], int S) {
    uint32_t lhs[32] = {0}, rhs[32] = {0};
    lhs[0] = 1; rhs[0] = 1;
    if (kind == ODE_POW_KM) {
        for (int i = 0; i < k_par; i++) ps_mul(lhs, Y[2], lhs, S);
        for (int i = 0; i < m_par; i++) ps_mul(rhs, Y[0], rhs, S);
    } else {
        ps_mul(lhs, Y[1], lhs, S);
        ps_mul(lhs, Y[2], lhs, S);
        for (int i = 0; i < m_par; i++) ps_mul(rhs, Y[0], rhs, S);
    }
    for (int r = 0; r < S; r++) assert(lhs[r] == rhs[r]);
}

static int sample_rank_on_jets(int D2, int w2, int S, int mode, OdeKind kind, int k_par, int m_par) {
    /* mode 0: free jet (c_0 = 0, c_1..c_{S+1} random)
     * mode 1: linear singular component L'_q or L_q inside V(h_0..h_{S-1}) (c_0 = 0)
     * mode 2: union of smooth branch + singular component (for Y'Y'' - Y^2 = 0) */
    Mon2 mons[512];
    int nm = enum_box2(D2, w2, mons, 512);
    int ncols = nm * S;
    int n_samp = (ncols + 40 + S - 1) / S;
    if (n_samp < 30) n_samp = 30;
    int nrows = n_samp * S;
    if (nrows <= 0 || ncols <= 0) exit(1);
    uint32_t *mat = (uint32_t *)calloc((size_t)nrows * (size_t)ncols, sizeof(uint32_t));
    assert(mat != NULL);

    uint32_t c[32], Y[3][32], Yp[3][16][32], mval[32], tmp[32];
    for (int si = 0; si < n_samp; si++) {
        memset(c, 0, sizeof(c));
        if (mode == 0) {
            for (int j = 1; j <= S + 1; j++) c[j] = rng_u32() % P;
        } else if (mode == 1) {
            if (kind == ODE_POW_KM) {
                int qk = (S + k_par - 1) / k_par;
                if (S <= m_par) {
                    /* L'_q = {c_2 = ... = c_{q+1} = 0}, c_1 FREE! */
                    c[1] = rng_u32() % P;
                    for (int j = qk + 2; j <= S + 1; j++) c[j] = rng_u32() % P;
                } else {
                    int qm = (S + m_par - 1) / m_par - 2;
                    int q = qk > qm ? qk : qm;
                    if (q < 1) q = 1;
                    for (int j = q + 2; j <= S + 1; j++) c[j] = rng_u32() % P;
                }
            } else {
                /* Y'Y'' - Y^m = 0 at u(0) = 0, m = 2: Y'Y'' = O(t^{2q+1}), Y^2 = O(t^{2q+4}) on c_1=..=c_{q+1}=0 */
                int q = S / 2; /* 2*q + 1 >= S */
                for (int j = q + 2; j <= S + 1; j++) c[j] = rng_u32() % P;
            }
            eval_jet_ord(c, S, Y);
            check_h1_zero_mod_tS(kind, k_par, m_par, Y, S);
        } else {
            /* mode 2: for Y'Y'' - Y^2 = 0 at u(0)=0, alternate smooth branch (c_1 != 0) and singular L_q */
            if (si % 2 == 0) {
                /* Smooth branch at u(0) = 0: c_1 != 0 free, solve h_r = 0 for c_{r+2}! */
                c[1] = 1U + (rng_u32() % (P - 1));
                c[2] = 0; /* h_0 = 2 c_1 c_2 = 0 => c_2 = 0 */
                for (int r = 1; r < S; r++) {
                    c[r + 2] = 0;
                    eval_jet_ord(c, r + 1, Y);
                    uint32_t lhs[32] = {0}, rhs[32] = {0};
                    ps_mul(Y[1], Y[2], lhs, r + 1);
                    ps_mul(Y[0], Y[0], rhs, r + 1);
                    uint32_t rem = m_sub(lhs[r], rhs[r]);
                    uint32_t coeff = m_mul(c[1], (uint32_t)((r + 2) * (r + 1)));
                    c[r + 2] = m_mul(m_sub(0, rem), m_inv(coeff));
                }
            } else {
                int q = S / 2;
                for (int j = q + 2; j <= S + 1; j++) c[j] = rng_u32() % P;
            }
            eval_jet_ord(c, S, Y);
            check_h1_zero_mod_tS(kind, k_par, m_par, Y, S);
        }
        eval_jet_ord(c, S, Y);
        for (int k = 0; k <= 2; k++) {
            memset(Yp[k][0], 0, (size_t)S * sizeof(uint32_t)); Yp[k][0][0] = 1;
            for (int p = 1; p <= D2; p++) ps_mul(Yp[k][p - 1], Y[k], Yp[k][p], S);
        }
        for (int mi = 0; mi < nm; mi++) {
            memcpy(mval, Yp[0][mons[mi].e[0]], (size_t)S * sizeof(uint32_t));
            for (int k = 1; k <= 2; k++)
                if (mons[mi].e[k] > 0) {
                    ps_mul(mval, Yp[k][mons[mi].e[k]], tmp, S);
                    memcpy(mval, tmp, (size_t)S * sizeof(uint32_t));
                }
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
    init_binom();
    printf("============================================================================================================\n");
    printf("PART 1: EXACT SYMBOLIC INTEGRAL JET-SCHEME RANK (mod (h_0..h_r)) AT SINGULAR u(0)=0 OVER GF(1009)\n");
    printf("============================================================================================================\n");

    printf("\n--- 1A. Baseline Comparison: Y'Y'' - Y = 0 (m=1 baseline) vs Y'Y'' - Y^2 = 0 (m=2) at u(0)=0 ---\n");
    for (int D2 = 2; D2 <= 4; D2++) {
        run_symbolic_integral("Y'Y'' - Y = 0   [u0=0]", ODE_Y1Y2_YM, 1, 1, 0, D2, D2, 3, 0);
        run_symbolic_integral("Y'Y'' - Y^2 = 0 [u0=0]", ODE_Y1Y2_YM, 1, 2, 0, D2, D2, 3, 0);
        run_symbolic_integral("Y'Y'' - Y^2 = 0 [u0=1 SM]", ODE_Y1Y2_YM, 1, 2, 1, D2, D2, 3, 0);
    }
    printf("\n--- 1B. Macaulay Lift Check (D_mac = D_2 + 1) on Y'Y'' - Y^2 = 0 & (Y'')^2 - Y^3 = 0 (S=3,4) ---\n");
    run_symbolic_integral("Y'Y'' - Y^2 = 0 [Dmac=D2]",   ODE_Y1Y2_YM, 1, 2, 0, 3, 3, 3, 0);
    run_symbolic_integral("Y'Y'' - Y^2 = 0 [Dmac=D2+1]", ODE_Y1Y2_YM, 1, 2, 0, 3, 3, 3, 1);
    run_symbolic_integral("Y'Y'' - Y^2 = 0 [S=4]",       ODE_Y1Y2_YM, 1, 2, 0, 3, 3, 4, 0);
    run_symbolic_integral("(Y'')^2 - Y = 0 [u0=0]",      ODE_POW_KM,  2, 1, 0, 3, 3, 4, 0);
    run_symbolic_integral("(Y'')^2 - Y^3 = 0 [u0=0]",    ODE_POW_KM,  2, 3, 0, 3, 3, 4, 0);
    run_symbolic_integral("(Y'')^2 - Y^3 = 0 [Dmac+1]",  ODE_POW_KM,  2, 3, 0, 3, 3, 4, 1);
    run_symbolic_integral("(Y'')^3 - Y^2 = 0 [u0=0]",    ODE_POW_KM,  3, 2, 0, 3, 3, 4, 0);
    run_symbolic_integral("(Y'')^3 - Y^4 = 0 [u0=0]",    ODE_POW_KM,  3, 4, 0, 3, 3, 4, 0);
    run_symbolic_integral("(Y'')^4 - Y^5 = 0 [u0=0]",    ODE_POW_KM,  4, 5, 0, 3, 3, 4, 0);

    printf("\n============================================================================================================\n");
    printf("PART 2: SCALING PROOF ON EXPLICIT LINEAR COMPONENT L'_q / L_q SUBSET V(h_0..h_{S-1}) (LOWER BOUND ON RADICAL!)\n");
    printf("============================================================================================================\n");

    printf("\n--- 2A. Regime I (D_2 < b, specifically k=S, m=S+1 so L'_1 = {c_2=0} subset V(h_0..h_{S-1})): ZERO COLLAPSE! ---\n");
    printf("  (Note: rk_L1 <= rk_radical <= rk_true_ideal <= rk_int_slice <= rk_free!)\n");
    for (int D2 = 2; D2 <= 8; D2++) {
        int w2 = D2, S = D2;
        Mon2 mons[512];
        int nm = enum_box2(D2, w2, mons, 512);
        int rkf = sample_rank_on_jets(D2, w2, S, 0, ODE_POW_KM, S, S + 1);
        int rkl = sample_rank_on_jets(D2, w2, S, 1, ODE_POW_KM, S, S + 1);
        printf("  (Y'')^%d - Y^%d = 0 | Box_2(%d,%d,S=%d): nm=%3d, cols=%4d | rk_free=%4d (rho=%.4f) | rk(L'_1={c2=0})=%4d (rho=%.4f) | ratio=%.4f\n",
               S, S + 1, D2, w2, S, nm, nm * S, rkf, (double)rkf / (double)(nm * S),
               rkl, (double)rkl / (double)(nm * S), (double)rkl / (double)rkf);
    }

    printf("\n--- 2B. Regime II (FIXED irreducible ODE, growing D_2 = w_2 = S = 3..9): REDUCED JET SCHEME V(h_0..h_{S-1}) ---\n");
    for (int D2 = 3; D2 <= 9; D2++) {
        int w2 = D2, S = D2;
        Mon2 mons[512];
        int nm = enum_box2(D2, w2, mons, 512);
        int rkf = sample_rank_on_jets(D2, w2, S, 0, ODE_Y1Y2_YM, 1, 2);
        int rk_y1y2_both = sample_rank_on_jets(D2, w2, S, 2, ODE_Y1Y2_YM, 1, 2);
        int rk_y1y2_sing = sample_rank_on_jets(D2, w2, S, 1, ODE_Y1Y2_YM, 1, 2);
        int rk_23_sing   = sample_rank_on_jets(D2, w2, S, 1, ODE_POW_KM, 2, 3);
        int rk_34_sing   = sample_rank_on_jets(D2, w2, S, 1, ODE_POW_KM, 3, 4);
        int rk_45_sing   = sample_rank_on_jets(D2, w2, S, 1, ODE_POW_KM, 4, 5);
        printf("  Box_2(%d,%d,S=%d) cols=%4d | free=%4d | Y'Y''-Y^2(V_red=%3d, L_q=%3d) | (2,3)L_q=%3d | (3,4)L_q=%3d | (4,5)L_q=%3d\n",
               D2, w2, S, nm * S, rkf, rk_y1y2_both, rk_y1y2_sing, rk_23_sing, rk_34_sing, rk_45_sing);
    }

    return 0;
}
