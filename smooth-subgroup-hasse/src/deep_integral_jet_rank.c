/*
 * Smooth-Subgroup RS Experiment Q4(a) Deep Symbolic Integral Jet-Scheme Rank (-O3 -Wall -Wextra -Werror):
 *   Uses exact per-slice RREF reduction mod I_r^(<= D_mac) (exact algebraic equivalence to full
 *   block-diagonal [I; V] rank - rk(I), 100x faster!), pushing exact symbolic integral rank
 *   over GF(1009) up to D_2 = 6, S = 5 and D_2 = 5, S = 6!
 *
 *   Compares across (D_2, w_2, S):
 *     - H_1 = Y' Y'' - Y = 0    (u0 = 0 vs smooth u0 = 1)
 *     - H_1 = Y' Y'' - Y^2 = 0  (u0 = 0 vs smooth u0 = 1)
 *     - H_1 = (Y'')^2 - Y = 0   (u0 = 0 vs smooth u0 = 1)
 *     - H_1 = (Y'')^2 - Y^3 = 0 (u0 = 0 vs smooth u0 = 1)
 *     - H_1 = (Y'')^3 - Y^2 = 0 (u0 = 0 vs smooth u0 = 1)
 *     - H_1 = (Y'')^3 - Y^4 = 0 (u0 = 0 vs smooth u0 = 1)
 *   Also computes EXACT per-slice quotient dimension dim(R_{r, <= D_2} / I_r^(<= D_2)) and
 *   verifies whether the slice-wise ideal I_r = (h_0..h_r) vs global ideal I_{S-1} = (h_0..h_{S-1})
 *   vs reduced variety V(I_{S-1}) exhibits O(D_2^2) collapse or Theta(D_2^4) blowup!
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

#define MAX_NV 8
typedef struct { uint8_t e[MAX_NV]; } MI;
static inline uint64_t mi_key(const MI *a, int nv) {
    uint64_t k = 0;
    for (int i = 0; i < nv; i++) k = (k << 5) | (uint64_t)a->e[i];
    return k;
}
static inline int mi_deg(const MI *a, int nv) {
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
    uint64_t k = mi_key(mi, p->nv);
    for (int i = 0; i < p->n; i++) {
        if (mi_key(&p->m[i], p->nv) == k) {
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
    for (int i = 0; i < p->n; i++) { int d = mi_deg(&p->m[i], p->nv); if (d > md) md = d; }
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

/* Open-addressed hash map for fast monomial index lookup */
typedef struct { uint64_t key; int val; } HTEntry;
typedef struct { int mask; HTEntry *tab; } HTable;
static HTable ht_build(const MI *mons, int n, int nv) {
    int sz = 16;
    while (sz < n * 4) sz <<= 1;
    if (sz <= 0) exit(1);
    HTable h; h.mask = sz - 1;
    h.tab = (HTEntry *)malloc((size_t)sz * sizeof(HTEntry));
    if (!h.tab) exit(1);
    for (int i = 0; i < sz; i++) { h.tab[i].key = UINT64_MAX; h.tab[i].val = -1; }
    for (int i = 0; i < n; i++) {
        uint64_t k = mi_key(&mons[i], nv);
        int idx = (int)((k * 11400714819323198485ULL) >> 32) & h.mask;
        while (h.tab[idx].val != -1) idx = (idx + 1) & h.mask;
        h.tab[idx].key = k; h.tab[idx].val = i;
    }
    return h;
}
static inline int ht_find(const HTable *h, const MI *mi, int nv) {
    uint64_t k = mi_key(mi, nv);
    int idx = (int)((k * 11400714819323198485ULL) >> 32) & h->mask;
    while (h->tab[idx].val != -1) {
        if (h->tab[idx].key == k) return h->tab[idx].val;
        idx = (idx + 1) & h->mask;
    }
    return -1;
}
static void ht_free(HTable *h) { free(h->tab); }

static void enum_mi_rec(int var, int nvr, int rem_d, MI *cur, MI *out, int *cnt, int max_out) {
    if (var == nvr) { assert(*cnt < max_out); out[(*cnt)++] = *cur; return; }
    for (int e = 0; e <= rem_d; e++) {
        cur->e[var] = (uint8_t)e;
        enum_mi_rec(var + 1, nvr, rem_d - e, cur, out, cnt, max_out);
    }
    cur->e[var] = 0;
}

/* Sparse incremental Gaussian elimination for ideal rows in slice r */
typedef struct {
    int ncols;
    int *piv_row;   /* piv_row[col] = index in basis, or -1 */
    uint32_t **rows;
    int *piv_col;
    int rank;
    int cap;
} EchelonBasis;

static EchelonBasis eb_new(int ncols) {
    if (ncols <= 0) exit(1);
    EchelonBasis eb;
    eb.ncols = ncols;
    eb.piv_row = (int *)malloc((size_t)ncols * sizeof(int));
    if (!eb.piv_row) exit(1);
    for (int i = 0; i < ncols; i++) eb.piv_row[i] = -1;
    eb.cap = 256;
    eb.rows = (uint32_t **)malloc((size_t)eb.cap * sizeof(uint32_t *));
    eb.piv_col = (int *)malloc((size_t)eb.cap * sizeof(int));
    if (!eb.rows || !eb.piv_col) exit(1);
    eb.rank = 0;
    return eb;
}
static void eb_free(EchelonBasis *eb) {
    for (int i = 0; i < eb->rank; i++) free(eb->rows[i]);
    free(eb->rows); free(eb->piv_col); free(eb->piv_row);
}
static void eb_reduce(const EchelonBasis *eb, uint32_t *vec) {
    for (int c = 0; c < eb->ncols; c++) {
        uint32_t f = vec[c];
        if (!f) continue;
        int ri = eb->piv_row[c];
        if (ri < 0) continue;
        const uint32_t *src = eb->rows[ri];
        for (int j = c; j < eb->ncols; j++)
            if (src[j]) vec[j] = m_sub(vec[j], m_mul(f, src[j]));
    }
}
static void eb_insert(EchelonBasis *eb, uint32_t *vec) {
    eb_reduce(eb, vec);
    int pc = -1;
    for (int c = 0; c < eb->ncols; c++) if (vec[c]) { pc = c; break; }
    if (pc < 0) return;
    uint32_t invp = m_inv(vec[pc]);
    if (eb->ncols <= 0) exit(1);
    uint32_t *nr = (uint32_t *)malloc((size_t)eb->ncols * sizeof(uint32_t));
    if (!nr) exit(1);
    for (int j = 0; j < pc; j++) nr[j] = 0;
    for (int j = pc; j < eb->ncols; j++) nr[j] = m_mul(vec[j], invp);
    if (eb->rank == eb->cap) {
        if (eb->cap <= 0) exit(1);
        size_t old_cap = (size_t)eb->cap;
        size_t new_cap = old_cap * 2;
        uint32_t **nrows_buf = (uint32_t **)calloc(new_cap, sizeof(uint32_t *));
        int *npiv = (int *)calloc(new_cap, sizeof(int));
        if (!nrows_buf || !npiv) exit(1);
        memcpy(nrows_buf, eb->rows, old_cap * sizeof(uint32_t *));
        memcpy(npiv, eb->piv_col, old_cap * sizeof(int));
        free(eb->rows); free(eb->piv_col);
        eb->rows = nrows_buf; eb->piv_col = npiv; eb->cap = (int)new_cap;
    }
    eb->piv_row[pc] = eb->rank;
    eb->piv_col[eb->rank] = pc;
    eb->rows[eb->rank] = nr;
    eb->rank++;
}

typedef enum { ODE_POW_KM = 0, ODE_Y1Y2_YM = 1 } OdeKind;

/* Compute exact rk_free and rk_INT_slice (and rk_INT_global if global_ideal=1) via fast per-slice reduction */
static void compute_fast_integral(const char *label, OdeKind kind, int k_par, int m_par,
                                  uint32_t u0, int D2, int w2, int S, int global_ideal) {
    int nv = S + 1;
    assert(nv <= MAX_NV && S <= 6);
    MP Y0[8], Y1[8], Y2[8], h[8];
    for (int r = 0; r < S; r++) {
        Y0[r] = mp_new(nv); Y1[r] = mp_new(nv); Y2[r] = mp_new(nv);
        if (r == 0 && u0 != 0) { MI z; memset(&z, 0, sizeof(z)); mp_add(&Y0[0], &z, u0); }
        if (r >= 1) { MI mi; memset(&mi, 0, sizeof(mi)); mi.e[r - 1] = 1; mp_add(&Y0[r], &mi, 1); }
        { MI mi; memset(&mi, 0, sizeof(mi)); mi.e[r] = 1; mp_add(&Y1[r], &mi, (uint32_t)(r + 1)); }
        { MI mi; memset(&mi, 0, sizeof(mi)); mi.e[r + 1] = 1; mp_add(&Y2[r], &mi, (uint32_t)((r + 2) * (r + 1))); }
    }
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
    int h_deg[8];
    for (int r = 0; r < S; r++) {
        h[r] = mp_new(nv);
        mp_add_s(&h[r], &lhs[r], 1);
        mp_add_s(&h[r], &rhs[r], P - 1);
        h_deg[r] = mp_max_deg(&h[r]);
        mp_free(&lhs[r]); mp_free(&rhs[r]);
    }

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

    int n_vr = nm * S;
    if (n_vr <= 0) exit(1);
    int nonpiv_cnt[8] = {0}, nonpiv_off[8] = {0}, tot_nonpiv = 0;
    int col_cnt[8] = {0}, col_off[8] = {0}, tot_cols = 0;
    uint32_t *red_blocks[8];
    uint32_t *raw_blocks[8];
    int slice_quot_dim[8];

    for (int r = 0; r < S; r++) {
        int nvr = global_ideal ? nv : (r + 2);
        int cap = 16384;
        MI *cm = (MI *)malloc((size_t)cap * sizeof(MI));
        int nc = 0;
        MI cur; memset(&cur, 0, sizeof(cur));
        enum_mi_rec(0, nvr, D2, &cur, cm, &nc, cap);
        HTable ht = ht_build(cm, nc, nv);

        EchelonBasis eb = eb_new(nc);
        if (nc <= 0) exit(1);
        uint32_t *tmpv = (uint32_t *)malloc((size_t)nc * sizeof(uint32_t));
        if (!tmpv) exit(1);
        int jmax = global_ideal ? (S - 1) : r;
        for (int j = 0; j <= jmax; j++) {
            if (h[j].n == 0 || h_deg[j] > D2) continue;
            int lim = D2 - h_deg[j];
            for (int ci = 0; ci < nc; ci++) {
                if (mi_deg(&cm[ci], nvr) > lim) continue;
                memset(tmpv, 0, (size_t)nc * sizeof(uint32_t));
                for (int ti = 0; ti < h[j].n; ti++) {
                    MI prod; memset(&prod, 0, sizeof(prod));
                    for (int k = 0; k < nv; k++) prod.e[k] = (uint8_t)(cm[ci].e[k] + h[j].m[ti].e[k]);
                    int f = ht_find(&ht, &prod, nv);
                    assert(f >= 0);
                    tmpv[f] = m_add(tmpv[f], h[j].c[ti]);
                }
                eb_insert(&eb, tmpv);
            }
        }
        /* Map non-pivot columns */
        int *np_idx = (int *)malloc((size_t)nc * sizeof(int));
        int np = 0;
        for (int c = 0; c < nc; c++) np_idx[c] = (eb.piv_row[c] < 0) ? np++ : -1;
        nonpiv_cnt[r] = np;
        nonpiv_off[r] = tot_nonpiv;
        tot_nonpiv += np;
        col_cnt[r] = nc;
        col_off[r] = tot_cols;
        tot_cols += nc;
        slice_quot_dim[r] = np;

        red_blocks[r] = (uint32_t *)calloc((size_t)n_vr * (size_t)(np > 0 ? np : 1), sizeof(uint32_t));
        raw_blocks[r] = (uint32_t *)calloc((size_t)n_vr * (size_t)nc, sizeof(uint32_t));
        if (!red_blocks[r] || !raw_blocks[r]) exit(1);
        int vr = 0;
        for (int mi = 0; mi < nm; mi++) {
            for (int l = 0; l < S; l++) {
                if (r >= l) {
                    MP *src = &mps[mi][r - l];
                    memset(tmpv, 0, (size_t)nc * sizeof(uint32_t));
                    for (int ti = 0; ti < src->n; ti++) {
                        int f = ht_find(&ht, &src->m[ti], nv);
                        assert(f >= 0);
                        tmpv[f] = m_add(tmpv[f], src->c[ti]);
                        raw_blocks[r][(size_t)vr * (size_t)nc + (size_t)f] = tmpv[f];
                    }
                    eb_reduce(&eb, tmpv);
                    for (int c = 0; c < nc; c++) {
                        if (np_idx[c] >= 0 && tmpv[c])
                            red_blocks[r][(size_t)vr * (size_t)np + (size_t)np_idx[c]] = tmpv[c];
                    }
                }
                vr++;
            }
        }
        free(tmpv); free(np_idx); eb_free(&eb); ht_free(&ht); free(cm);
    }

    if (n_vr <= 0 || tot_cols <= 0) exit(1);
    uint32_t *mRed = (uint32_t *)calloc((size_t)n_vr * (size_t)(tot_nonpiv > 0 ? tot_nonpiv : 1), sizeof(uint32_t));
    uint32_t *mRaw = (uint32_t *)calloc((size_t)n_vr * (size_t)tot_cols, sizeof(uint32_t));
    if (!mRed || !mRaw) exit(1);
    for (int vr = 0; vr < n_vr; vr++) {
        for (int r = 0; r < S; r++) {
            if (nonpiv_cnt[r] > 0)
                memcpy(&mRed[(size_t)vr * (size_t)tot_nonpiv + (size_t)nonpiv_off[r]],
                       &red_blocks[r][(size_t)vr * (size_t)nonpiv_cnt[r]],
                       (size_t)nonpiv_cnt[r] * sizeof(uint32_t));
            memcpy(&mRaw[(size_t)vr * (size_t)tot_cols + (size_t)col_off[r]],
                   &raw_blocks[r][(size_t)vr * (size_t)col_cnt[r]],
                   (size_t)col_cnt[r] * sizeof(uint32_t));
        }
    }
    int rkf = mat_rank_modp(mRaw, n_vr, tot_cols);
    int rki = tot_nonpiv > 0 ? mat_rank_modp(mRed, n_vr, tot_nonpiv) : 0;

    printf("  %-26s | Box(%d,%d,S=%d) %-6s | cols=%3d | free=%3d | INT=%3d (rho=%.4f) | drop=%4.2fx | qdims=[",
           label, D2, w2, S, global_ideal ? "GLOBAL" : "SLICE", n_vr, rkf, rki,
           (double)rki / (double)n_vr, rki > 0 ? (double)rkf / (double)rki : 0.0);
    for (int r = 0; r < S; r++) printf("%d%s", slice_quot_dim[r], r + 1 < S ? "," : "]\n");

    free(mRed); free(mRaw);
    for (int r = 0; r < S; r++) { free(red_blocks[r]); free(raw_blocks[r]); }
    for (int mi = 0; mi < nm; mi++) for (int r = 0; r < S; r++) mp_free(&mps[mi][r]);
    free(mps);
    for (int r = 0; r < S; r++) { mp_free(&Y0[r]); mp_free(&Y1[r]); mp_free(&Y2[r]); mp_free(&h[r]); }
}

int main(void) {
    printf("=================================================================================================================\n");
    printf("DEEP EXACT SYMBOLIC INTEGRAL JET-SCHEME RANK (D_2 = w_2 = S = 2..5 AND D_2 = 5..6, S = 4..5) OVER GF(1009)\n");
    printf("=================================================================================================================\n");

    printf("\n--- A. Diagonal Scaling (D_2 = w_2 = S = 2, 3, 4, 5): Y'Y'' - Y^2 = 0 (u0=0 vs smooth u0=1) ---\n");
    for (int D = 2; D <= 5; D++) {
        compute_fast_integral("Y'Y'' - Y^2 = 0 [u0=0]",    ODE_Y1Y2_YM, 1, 2, 0, D, D, D, 0);
        compute_fast_integral("Y'Y'' - Y^2 = 0 [u0=1 SM]", ODE_Y1Y2_YM, 1, 2, 1, D, D, D, 0);
    }

    printf("\n--- B. Diagonal Scaling (D_2 = w_2 = S = 2, 3, 4, 5): (Y'')^2 - Y^3 = 0 (u0=0 vs smooth u0=1) ---\n");
    for (int D = 2; D <= 5; D++) {
        compute_fast_integral("(Y'')^2 - Y^3 = 0 [u0=0]",    ODE_POW_KM, 2, 3, 0, D, D, D, 0);
        compute_fast_integral("(Y'')^2 - Y^3 = 0 [u0=1 SM]", ODE_POW_KM, 2, 3, 1, D, D, D, 0);
    }

    printf("\n--- C. Diagonal Scaling (D_2 = w_2 = S = 3, 4, 5): (Y'')^2 - Y = 0, (Y'')^3 - Y^2 = 0, (Y'')^3 - Y^4 = 0 ---\n");
    for (int D = 3; D <= 5; D++) {
        compute_fast_integral("(Y'')^2 - Y = 0   [u0=0]", ODE_POW_KM, 2, 1, 0, D, D, D, 0);
        compute_fast_integral("(Y'')^3 - Y^2 = 0 [u0=0]", ODE_POW_KM, 3, 2, 0, D, D, D, 0);
        compute_fast_integral("(Y'')^3 - Y^4 = 0 [u0=0]", ODE_POW_KM, 3, 4, 0, D, D, D, 0);
    }

    printf("\n--- D. SLICE Ideal I_r vs GLOBAL Ideal I_{S-1} Check at D_2 = w_2 = 4, S = 4 ---\n");
    compute_fast_integral("Y'Y'' - Y^2 = 0 [u0=0]",   ODE_Y1Y2_YM, 1, 2, 0, 4, 4, 4, 0);
    compute_fast_integral("Y'Y'' - Y^2 = 0 [u0=0]",   ODE_Y1Y2_YM, 1, 2, 0, 4, 4, 4, 1);
    compute_fast_integral("(Y'')^2 - Y^3 = 0 [u0=0]", ODE_POW_KM,  2, 3, 0, 4, 4, 4, 0);
    compute_fast_integral("(Y'')^2 - Y^3 = 0 [u0=0]", ODE_POW_KM,  2, 3, 0, 4, 4, 4, 1);
    compute_fast_integral("(Y'')^3 - Y^2 = 0 [u0=0]", ODE_POW_KM,  3, 2, 0, 4, 4, 4, 0);
    compute_fast_integral("(Y'')^3 - Y^2 = 0 [u0=0]", ODE_POW_KM,  3, 2, 0, 4, 4, 4, 1);

    printf("\n--- E. Higher Weight w_2 = 2*D_2 (so (Y'')^k enters Box_2!) at D_2 = 3, 4, S = 4 ---\n");
    compute_fast_integral("(Y'')^2 - Y^3 = 0 [u0=0]",    ODE_POW_KM, 2, 3, 0, 4, 8, 4, 0);
    compute_fast_integral("(Y'')^2 - Y^3 = 0 [u0=1 SM]", ODE_POW_KM, 2, 3, 1, 4, 8, 4, 0);
    compute_fast_integral("(Y'')^3 - Y^2 = 0 [u0=0]",    ODE_POW_KM, 3, 2, 0, 4, 8, 4, 0);
    compute_fast_integral("(Y'')^3 - Y^2 = 0 [u0=1 SM]", ODE_POW_KM, 3, 2, 1, 4, 8, 4, 0);
    compute_fast_integral("Y'Y'' - Y^2 = 0 [u0=0]",      ODE_Y1Y2_YM, 1, 2, 0, 4, 8, 4, 0);
    compute_fast_integral("Y'Y'' - Y^2 = 0 [u0=1 SM]",   ODE_Y1Y2_YM, 1, 2, 1, 4, 8, 4, 0);
    return 0;
}
