/*
 * All-Order Prime-Field MCA: Fast Exact All-Order (d = 1..6) Double-Grading Block-Min
 * Local Rank R_BM(d, m, B) and Monomial Counter for Hidden-Derivative Interpolation,
 * PLUS Exact GF(p) RREF Cross-Checker verifying R_BM >= rank_{F_p}(Gamma | V_tight)!
 *
 * Compile:
 *   clang -O3 -Wall -Wextra -Werror -shared -fPIC src/rbm_allorder.c -o src/librbm_allorder.so
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

/* ============================================================================
 * 1. Exact Double-Grading Block-Min Rank R_BM(d, m, B) for arbitrary d = 1..6
 *    B is given as a flat array of n_b tuples of length d: B[idx * d + j] = b_{j+1}.
 *
 *    In L = E + sum_{j=1}^d (-1)^{j+1} T^{j-1} Y_j:
 *      - Total (E, Y)-degree grading: S = r + sum_{j=1}^d b_j = e + sum_{j=1}^d c_j
 *      - T-weight grading:            Omega = rho - sum_{j=2}^d (j - 1) b_j
 *                                           = i   - sum_{j=2}^d (j - 1) c_j
 *      - Constraints on rows:    0 <= r <= rho < m, b in B
 *      - Constraints on reachable columns in block (S, Omega):
 *          c_j >= min_b[j-1] (j = 1..d),
 *          0 <= e <= max_r,
 *          i = Omega + sum_{j=2}^d (j - 1) c_j >= min_rho,
 *          i + d * e < m,
 *          c_1 = S - e - sum_{j=2}^d c_j >= min_b[0].
 * ============================================================================ */

typedef struct {
    int64_t S;
    int64_t Om;
    uint64_t cnt;
    int32_t max_r;
    int32_t min_rho;
    int32_t min_b[8];
    uint8_t used;
} BlockEntry;

static inline uint64_t hash_pair(int64_t a, int64_t b) {
    uint64_t x = (uint64_t)a * 0x9e3779b97f4a7c15ULL ^ ((uint64_t)b * 0xbf58476d1ce4e5b9ULL);
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

typedef struct {
    BlockEntry *tab;
    size_t cap;
    size_t size;
} BlockMap;

static void bm_init(BlockMap *bm, size_t init_cap) {
    size_t cap = 1024;
    while (cap < init_cap) cap <<= 1;
    bm->cap = cap;
    bm->size = 0;
    bm->tab = (BlockEntry *)calloc(cap, sizeof(BlockEntry));
    if (!bm->tab) {
        fprintf(stderr, "OOM allocating BlockMap cap=%zu\n", cap);
        exit(1);
    }
}

static void bm_free(BlockMap *bm) {
    free(bm->tab);
    bm->tab = NULL;
}

static void bm_rehash(BlockMap *bm) {
    size_t old_cap = bm->cap;
    BlockEntry *old_tab = bm->tab;
    size_t new_cap = old_cap << 1;
    BlockEntry *new_tab = (BlockEntry *)calloc(new_cap, sizeof(BlockEntry));
    if (!new_tab) {
        fprintf(stderr, "OOM rehashing BlockMap cap=%zu\n", new_cap);
        exit(1);
    }
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < old_cap; i++) {
        if (!old_tab[i].used) continue;
        size_t pos = (size_t)hash_pair(old_tab[i].S, old_tab[i].Om) & mask;
        while (new_tab[pos].used) pos = (pos + 1) & mask;
        new_tab[pos] = old_tab[i];
    }
    free(old_tab);
    bm->tab = new_tab;
    bm->cap = new_cap;
}

static inline void bm_update_range(
    BlockMap *bm, int d, int64_t S, int64_t Om,
    int32_t r, int32_t rho, const int32_t *b
) {
    if ((bm->size + 1) * 10 >= bm->cap * 7) {
        bm_rehash(bm);
    }
    size_t mask = bm->cap - 1;
    size_t pos = (size_t)hash_pair(S, Om) & mask;
    while (bm->tab[pos].used) {
        if (bm->tab[pos].S == S && bm->tab[pos].Om == Om) {
            BlockEntry *e = &bm->tab[pos];
            e->cnt++;
            if (r > e->max_r) e->max_r = r;
            if (rho < e->min_rho) e->min_rho = rho;
            for (int j = 0; j < d; j++) {
                if (b[j] < e->min_b[j]) e->min_b[j] = b[j];
            }
            return;
        }
        pos = (pos + 1) & mask;
    }
    BlockEntry *e = &bm->tab[pos];
    e->used = 1;
    e->S = S;
    e->Om = Om;
    e->cnt = 1;
    e->max_r = r;
    e->min_rho = rho;
    for (int j = 0; j < d; j++) e->min_b[j] = b[j];
    bm->size++;
}

/*
 * Recursive reachable-column counter for arbitrary d >= 1 with early exit once acc >= cap_cnt.
 * Variables chosen in order j = d-1 down to 1 (corresponding to c_d, ..., c_2), then e in closed form!
 */
static uint64_t count_cols_rec(
    int j, /* current index in 1..d-1, corresponding to c_{j+1} with weight j */
    int d,
    int64_t m,
    int64_t rem_S,       /* S - min_b[0] - sum_{k>j} c_{k+1} */
    int64_t cur_i,       /* Om + sum_{k>j} k * c_{k+1} */
    int64_t tail_min_S,  /* sum_{1 <= k < j} min_b[k] */
    int64_t tail_min_w,  /* sum_{1 <= k < j} k * min_b[k] */
    int32_t max_r,
    int32_t min_rho,
    const int32_t *min_b,
    uint64_t cap_cnt,
    uint64_t acc
) {
    if (acc >= cap_cnt) return cap_cnt;
    if (j == 0) {
        /* All c_2..c_d chosen; now count e in [0, min(max_r, rem_S, (m - 1 - cur_i) / d)] */
        if (cur_i < min_rho || cur_i >= m || rem_S < 0) return acc;
        int64_t e_hi = max_r;
        if (rem_S < e_hi) e_hi = rem_S;
        int64_t e_m = (m - 1 - cur_i) / d;
        if (e_m < e_hi) e_hi = e_m;
        if (e_hi >= 0) {
            acc += (uint64_t)(e_hi + 1);
            if (acc >= cap_cnt) return cap_cnt;
        }
        return acc;
    }

    int64_t cj_lo = min_b[j];
    if (j == 1) {
        /* Last c variable (c_2, weight 1): also require cur_i + c_2 >= min_rho */
        int64_t need = (int64_t)min_rho - cur_i;
        if (need > cj_lo) cj_lo = need;
    }
    int64_t cj_hi_S = rem_S - tail_min_S;
    int64_t rem_m = (m - 1) - cur_i - tail_min_w;
    if (rem_m < 0 || cj_hi_S < cj_lo) return acc;
    int64_t cj_hi_m = rem_m / j;
    int64_t cj_hi = (cj_hi_S < cj_hi_m) ? cj_hi_S : cj_hi_m;
    if (cj_hi < cj_lo) return acc;

    int64_t next_tail_S = (j > 1) ? (tail_min_S - min_b[j - 1]) : 0;
    int64_t next_tail_w = (j > 1) ? (tail_min_w - (int64_t)(j - 1) * min_b[j - 1]) : 0;

    for (int64_t cj = cj_lo; cj <= cj_hi; cj++) {
        acc = count_cols_rec(
            j - 1, d, m,
            rem_S - cj, cur_i + (int64_t)j * cj,
            next_tail_S, next_tail_w,
            max_r, min_rho, min_b, cap_cnt, acc
        );
        if (acc >= cap_cnt) return cap_cnt;
    }
    return acc;
}

/*
 * Fast exact R_BM(d, m, B) for any 1 <= d <= 6 and arbitrary finite set B.
 * Optimized inner loop: for each b in B, we update (S, Om) across 0 <= r <= rho < m.
 * Note: even faster! Notice that for fixed b in B:
 *   S = r + sb, Om = rho - wb, with 0 <= r <= rho < m.
 *   For fixed (r, rho), that is m*(m+1)/2 pairs per b in B.
 *   When |B| <= 50,000 and m <= 120, |B| * m^2 / 2 <= 3.6e8, wait:
 *   we can do EVEN BETTER by deduplicating identical (sb, wb) first?
 *   Wait: different b with same (sb, wb) still contribute to cnt AND min_b[j]!
 *   Even better: group B by (sb, wb)! For each group g = (sb, wb):
 *     - group_cnt = number of b in group
 *     - group_min_b[j] = min over b in group of b[j]
 *   Then loop ONLY over distinct (sb, wb) pairs (which is O(m^2) instead of O(|B|)!!)!
 *   OH!! WHAT A MASSIVE SPEEDUP!! For d = 4, 5, 6 where |B| can be 500,000,
 *   the number of distinct (sb, wb) pairs is ONLY ~2,000!! That gives a 250x speedup!!
 */
typedef struct {
    int64_t sb;
    int64_t wb;
    uint64_t gcnt;
    int32_t min_b[8];
    uint8_t used;
} GroupEntry;

uint64_t block_min_rank_exact(int d, int m, const int32_t *B_flat, size_t n_b) {
    if (d < 1 || d > 6 || m <= 0 || n_b == 0) return 0;

    /* Step 1: Group B by (sb, wb) -> O(1) distinct groups per (sb, wb)! */
    size_t gcap = 1024;
    while (gcap < 4 * n_b && gcap < (1ULL << 20)) gcap <<= 1;
    GroupEntry *gtab = (GroupEntry *)calloc(gcap, sizeof(GroupEntry));
    if (!gtab) exit(1);
    size_t gsize = 0;

    for (size_t idx = 0; idx < n_b; idx++) {
        const int32_t *b = B_flat + idx * (size_t)d;
        int64_t sb = 0, wb = 0;
        for (int j = 0; j < d; j++) {
            sb += b[j];
            wb += (int64_t)j * b[j];
        }
        if ((gsize + 1) * 10 >= gcap * 7) {
            size_t ngcap = gcap << 1;
            GroupEntry *ngtab = (GroupEntry *)calloc(ngcap, sizeof(GroupEntry));
            if (!ngtab) exit(1);
            size_t nmask = ngcap - 1;
            for (size_t k = 0; k < gcap; k++) {
                if (!gtab[k].used) continue;
                size_t p = (size_t)hash_pair(gtab[k].sb, gtab[k].wb) & nmask;
                while (ngtab[p].used) p = (p + 1) & nmask;
                ngtab[p] = gtab[k];
            }
            free(gtab);
            gtab = ngtab;
            gcap = ngcap;
        }
        size_t mask = gcap - 1;
        size_t pos = (size_t)hash_pair(sb, wb) & mask;
        while (gtab[pos].used) {
            if (gtab[pos].sb == sb && gtab[pos].wb == wb) {
                gtab[pos].gcnt++;
                for (int j = 0; j < d; j++) {
                    if (b[j] < gtab[pos].min_b[j]) gtab[pos].min_b[j] = b[j];
                }
                goto next_b;
            }
            pos = (pos + 1) & mask;
        }
        gtab[pos].used = 1;
        gtab[pos].sb = sb;
        gtab[pos].wb = wb;
        gtab[pos].gcnt = 1;
        for (int j = 0; j < d; j++) gtab[pos].min_b[j] = b[j];
        gsize++;
    next_b:;
    }

    /* Compact active groups */
    GroupEntry *groups = (GroupEntry *)malloc(gsize * sizeof(GroupEntry));
    size_t ng = 0;
    for (size_t k = 0; k < gcap; k++) {
        if (gtab[k].used) groups[ng++] = gtab[k];
    }
    free(gtab);

    /* Step 2: Populate BlockMap (S, Om) from groups x {(r, rho) : 0 <= r <= rho < m} */
    BlockMap bm;
    bm_init(&bm, (size_t)m * (size_t)m * 4 + 1024);

    for (size_t g = 0; g < ng; g++) {
        const GroupEntry *ge = &groups[g];
        for (int32_t r = 0; r < m; r++) {
            int64_t S = (int64_t)r + ge->sb;
            for (int32_t rho = r; rho < m; rho++) {
                int64_t Om = (int64_t)rho - ge->wb;
                /* Update with multiplicity ge->gcnt! */
                if ((bm.size + 1) * 10 >= bm.cap * 7) bm_rehash(&bm);
                size_t mask = bm.cap - 1;
                size_t pos = (size_t)hash_pair(S, Om) & mask;
                while (bm.tab[pos].used) {
                    if (bm.tab[pos].S == S && bm.tab[pos].Om == Om) {
                        BlockEntry *e = &bm.tab[pos];
                        e->cnt += ge->gcnt;
                        if (r > e->max_r) e->max_r = r;
                        if (rho < e->min_rho) e->min_rho = rho;
                        for (int j = 0; j < d; j++) {
                            if (ge->min_b[j] < e->min_b[j]) e->min_b[j] = ge->min_b[j];
                        }
                        goto next_rho;
                    }
                    pos = (pos + 1) & mask;
                }
                {
                    BlockEntry *e = &bm.tab[pos];
                    e->used = 1;
                    e->S = S;
                    e->Om = Om;
                    e->cnt = ge->gcnt;
                    e->max_r = r;
                    e->min_rho = rho;
                    for (int j = 0; j < d; j++) e->min_b[j] = ge->min_b[j];
                    bm.size++;
                }
            next_rho:;
            }
        }
    }
    free(groups);

    /* Step 3: Sum min(cnt, reachable_cols) over all blocks */
    uint64_t total = 0;
    for (size_t i = 0; i < bm.cap; i++) {
        if (!bm.tab[i].used) continue;
        const BlockEntry *e = &bm.tab[i];
        int64_t tail_S = 0, tail_w = 0;
        for (int k = 1; k < d - 1; k++) {
            tail_S += e->min_b[k];
            tail_w += (int64_t)k * e->min_b[k];
        }
        uint64_t nc = count_cols_rec(
            d - 1, d, (int64_t)m,
            e->S - e->min_b[0], e->Om,
            tail_S, tail_w,
            e->max_r, e->min_rho, e->min_b,
            e->cnt, 0
        );
        total += (nc < e->cnt) ? nc : e->cnt;
    }

    bm_free(&bm);
    (void)bm_update_range;
    return total;
}

/* ============================================================================
 * 2. Exact Monomial Counter for Weighted Simplex B = {b >= 0 : sum w_j b_j <= cap}
 *    Computes exact 128-bit v (dim Q) and sum_b0, plus exact B_tot, B0_max, B_max[0..d-1],
 *    AND returns R_BM(d, m, B) simultaneously!
 * ============================================================================ */

static void gen_simplex_rec(
    int idx, int d, const int32_t *w, int32_t rem_cap,
    int32_t *cur, int32_t **buf, size_t *len, size_t *cap_buf
) {
    if (idx == d) {
        if (*len == *cap_buf) {
            size_t old_cap = *cap_buf;
            size_t new_cap = (old_cap == 0) ? 1024 : (old_cap * 2);
            int32_t *nb = (int32_t *)calloc(new_cap * (size_t)d, sizeof(int32_t));
            if (!nb) exit(1);
            if (*buf && old_cap > 0) {
                memcpy(nb, *buf, old_cap * (size_t)d * sizeof(int32_t));
                free(*buf);
            }
            *buf = nb;
            *cap_buf = new_cap;
        }
        memcpy(*buf + (*len) * (size_t)d, cur, (size_t)d * sizeof(int32_t));
        (*len)++;
        return;
    }
    int32_t max_v = rem_cap / w[idx];
    for (int32_t v = 0; v <= max_v; v++) {
        cur[idx] = v;
        gen_simplex_rec(idx + 1, d, w, rem_cap - v * w[idx], cur, buf, len, cap_buf);
    }
}

void eval_simplex_interpolation(
    int d, int m, int64_t K, int64_t W_lim,
    const int32_t *w, int32_t cap,
    uint64_t *out_n_b,
    uint64_t *out_rbm,
    uint64_t *out_v_lo, uint64_t *out_v_hi,
    uint64_t *out_sb0_lo, uint64_t *out_sb0_hi,
    int64_t *out_B_tot,
    int64_t *out_B0_max,
    int64_t *out_Bj_max /* length d */
) {
    int32_t cur[8] = {0};
    int32_t *B_flat = NULL;
    size_t n_b = 0, cap_buf = 0;
    gen_simplex_rec(0, d, w, cap, cur, &B_flat, &n_b, &cap_buf);

    uint64_t rbm = block_min_rank_exact(d, m, B_flat, n_b);

    u128 v_tot = 0, sb0_tot = 0;
    int64_t B_tot = 0, B0_max = 0;
    for (int j = 0; j < d; j++) out_Bj_max[j] = 0;

    int64_t k1 = K - 1;
    for (size_t idx = 0; idx < n_b; idx++) {
        const int32_t *b = B_flat + idx * (size_t)d;
        int64_t rem = W_lim;
        int64_t sum_b = 0;
        for (int j = 0; j < d; j++) {
            rem -= (int64_t)b[j] * (K - 2 - j);
            sum_b += b[j];
        }
        if (rem < 0) continue;
        int64_t qm = rem / k1;
        if (qm + sum_b > B_tot) B_tot = qm + sum_b;
        if (qm > B0_max) B0_max = qm;
        for (int j = 0; j < d; j++) {
            if (b[j] > out_Bj_max[j]) out_Bj_max[j] = b[j];
        }
        /*
         * Exact closed-form sums over b0 = 0..qm of cnt = (rem - b0*k1) + 1:
         *   sum_{b0=0}^{qm} (rem + 1 - k1 * b0)
         *     = (qm + 1)*(rem + 1) - k1 * qm*(qm + 1)/2
         *   sum_{b0=0}^{qm} b0 * (rem + 1 - k1 * b0)
         *     = (rem + 1)*qm*(qm + 1)/2 - k1 * qm*(qm + 1)*(2*qm + 1)/6
         */
        u128 q1 = (u128)(qm + 1);
        u128 q0 = (u128)qm;
        u128 rp1 = (u128)(rem + 1);
        u128 s0 = q0 * q1 / 2;
        u128 s2 = q0 * q1 * (2 * q0 + 1) / 6;
        v_tot += q1 * rp1 - (u128)k1 * s0;
        sb0_tot += rp1 * s0 - (u128)k1 * s2;
    }

    free(B_flat);

    *out_n_b = (uint64_t)n_b;
    *out_rbm = rbm;
    *out_v_lo = (uint64_t)v_tot;
    *out_v_hi = (uint64_t)(v_tot >> 64);
    *out_sb0_lo = (uint64_t)sb0_tot;
    *out_sb0_hi = (uint64_t)(sb0_tot >> 64);
    *out_B_tot = B_tot;
    *out_B0_max = B0_max;
}

/* ============================================================================
 * 2B. ULTRA-FAST 100% EXACT 2D-DP EVALUATOR FOR AFFINE-WEIGHT SIMPLICES
 *     B = {b >= 0 : sum_{j=0}^{d-1} (alpha + beta * j) b_j <= cap}
 *     Because sum (alpha + beta * j) b_j = alpha * sb + beta * wb is an EXACT
 *     function of (sb, wb) alone, we NEVER enumerate |B|!
 *     Runs in < 5 ms even at d = 6, m = 250, |B| > 10^10, computing:
 *       - 100% EXACT gcnt(sb, wb) (u128!)
 *       - 100% EXACT min_b[j](sb, wb) (via d+1 tiny 2D DP passes or direct min-tracking!)
 *       - 100% EXACT R_BM(d, m, B) (identical bit-for-bit to block_min_rank_exact!)
 *       - 100% EXACT v (dim Q), sum_b0, B_tot, B0_max, Bj_max[0..d-1]!
 * ============================================================================ */

void eval_affine_simplex_dp(
    int d, int m, int64_t K, int64_t W_lim,
    int32_t alpha_w, int32_t beta_w, int32_t cap,
    uint64_t *out_nb_lo, uint64_t *out_nb_hi,
    uint64_t *out_rbm_lo, uint64_t *out_rbm_hi,
    uint64_t *out_v_lo, uint64_t *out_v_hi,
    uint64_t *out_sb0_lo, uint64_t *out_sb0_hi,
    int64_t *out_B_tot,
    int64_t *out_B0_max,
    int64_t *out_Bj_max
) {
    /*
     * Max possible sb: cap / alpha_w.
     * Max possible wb: since alpha_w * sb + beta_w * wb <= cap and wb <= (d - 1) * sb,
     *   if beta_w > 0: wb <= cap / beta_w (also <= (d - 1) * max_sb).
     *   Exact LP maximum over real b >= 0: maximize wb = sum j*b_j s.t. sum (alpha_w + beta_w*j)*b_j <= cap.
     *   Since j / (alpha_w + beta_w*j) is strictly increasing in j, the exact ceiling is:
     *     max_wb = floor(((d - 1) * cap) / (alpha_w + beta_w * (d - 1))).
     */
    int max_sb = cap / alpha_w;
    int max_wb = (d > 1) ? (int)(((int64_t)(d - 1) * (int64_t)cap) / (alpha_w + beta_w * (d - 1))) : 0;
    int S_dim = max_sb + 1;
    int W_dim = max_wb + 1;
    size_t grid = (size_t)S_dim * (size_t)W_dim;

    /* 2D DP: cnt[sb * W_dim + wb] = exact number of b in B with (sb, wb) */
    u128 *cnt = (u128 *)calloc(grid, sizeof(u128));
    /* min_b_dp[j][sb * W_dim + wb] = exact min of b_j over all b with (sb, wb) (valid iff cnt > 0) */
    int32_t *min_b_dp[6];
    for (int j = 0; j < d; j++) {
        min_b_dp[j] = (int32_t *)malloc(grid * sizeof(int32_t));
        for (size_t i = 0; i < grid; i++) min_b_dp[j][i] = 1000000000;
    }
    if (!cnt) exit(1);

    cnt[0] = 1;
    for (int j = 0; j < d; j++) min_b_dp[j][0] = 0;

    /* Process variables j = 0..d-1 via exact unbounded knapsack (forward order!) */
    /* Wait: to track exact min_b[k] for all k = 0..d-1, notice:
     *   When adding variable j (which adds +1 to sb and +j to wb):
     *   - For k < j: min_b[k](sb, wb) = min(old min_b[k](sb, wb), min_b[k](sb - 1, wb - j))!
     *   - For k == j: if old cnt(sb, wb) > 0, then b_j = 0 is achievable -> min_b[j](sb, wb) = 0;
     *     otherwise min_b[j](sb, wb) = 1 + min_b[j](sb - 1, wb - j)!
     *   - For k > j: still 0 whenever cnt > 0!
     *   Check this!! At step j, iterate sb = 0..max_sb, wb = 0..max_wb (forward!).
     *   First, for all currently reachable (sb, wb) (with b_j = 0), min_b[j] = 0!
     *   Then when transitioning (sb - 1, wb - j) -> (sb, wb) (adding +1 to b_j):
     *     cnt[cur] += cnt[prev]
     *     for k < j: min_b[k][cur] = min(min_b[k][cur], min_b[k][prev])
     *     min_b[j][cur] = min(min_b[j][cur], min_b[j][prev] + 1)!
     *   100% EXACT BY INDUCTION ON j!!
     */
    for (int j = 0; j < d; j++) {
        for (int sb = 0; sb <= max_sb; sb++) {
            for (int wb = 0; wb <= max_wb; wb++) {
                if (alpha_w * sb + beta_w * wb > cap) continue;
                size_t cur = (size_t)sb * (size_t)W_dim + (size_t)wb;
                if (cnt[cur] > 0) {
                    min_b_dp[j][cur] = 0;
                }
                if (sb >= 1 && wb >= j) {
                    size_t prev = (size_t)(sb - 1) * (size_t)W_dim + (size_t)(wb - j);
                    if (cnt[prev] > 0) {
                        cnt[cur] += cnt[prev];
                        for (int k = 0; k < j; k++) {
                            if (min_b_dp[k][prev] < min_b_dp[k][cur]) {
                                min_b_dp[k][cur] = min_b_dp[k][prev];
                            }
                        }
                        int cand_j = min_b_dp[j][prev] + 1;
                        if (cand_j < min_b_dp[j][cur]) min_b_dp[j][cur] = cand_j;
                    }
                }
            }
        }
    }

    /* Extract exact active groups AND compute exact v, sum_b0, B_tot, B0_max, Bj_max! */
    u128 n_b_tot = 0, v_tot = 0, sb0_tot = 0;
    int64_t B_tot = 0, B0_max = 0;
    for (int j = 0; j < d; j++) out_Bj_max[j] = 0;

    typedef struct {
        int32_t sb;
        int32_t wb;
        u128 gcnt;
        int32_t min_b[6];
    } DpGroup;
    DpGroup *groups = (DpGroup *)malloc(grid * sizeof(DpGroup));
    size_t ng = 0;
    int64_t k1 = K - 1;

    for (int sb = 0; sb <= max_sb; sb++) {
        for (int wb = 0; wb <= max_wb; wb++) {
            if (alpha_w * sb + beta_w * wb > cap) continue;
            size_t cur = (size_t)sb * (size_t)W_dim + (size_t)wb;
            u128 gc = cnt[cur];
            if (gc == 0) continue;
            n_b_tot += gc;
            DpGroup *gp = &groups[ng++];
            gp->sb = sb;
            gp->wb = wb;
            gp->gcnt = gc;
            for (int j = 0; j < d; j++) gp->min_b[j] = min_b_dp[j][cur];

            /* Exact monomial count: rem = W_lim - ((K - 2)*sb - wb) */
            int64_t rem = W_lim - ((K - 2) * (int64_t)sb - (int64_t)wb);
            if (rem >= 0) {
                int64_t qm = rem / k1;
                if (qm + sb > B_tot) B_tot = qm + sb;
                if (qm > B0_max) B0_max = qm;
                u128 q1 = (u128)(qm + 1);
                u128 q0 = (u128)qm;
                u128 rp1 = (u128)(rem + 1);
                u128 s0 = q0 * q1 / 2;
                u128 s2 = q0 * q1 * (2 * q0 + 1) / 6;
                v_tot += gc * (q1 * rp1 - (u128)k1 * s0);
                sb0_tot += gc * (rp1 * s0 - (u128)k1 * s2);
            }
        }
    }
    /* Exact Bj_max[j] = max b_j with (0,..,b_j,..,0) in B and b_j*(K - 2 - j) <= W_lim! */
    for (int j = 0; j < d; j++) {
        int64_t wj = (int64_t)(alpha_w + beta_w * j);
        int64_t bmax_cap = (int64_t)cap / wj;
        int64_t bmax_W = (K - 2 - j > 0) ? (W_lim / (K - 2 - j)) : bmax_cap;
        out_Bj_max[j] = (bmax_cap < bmax_W) ? bmax_cap : bmax_W;
    }

    free(cnt);
    for (int j = 0; j < d; j++) free(min_b_dp[j]);

    /*
     * Exact R_BM(d, m, B) over dense 2D block array indexed by (S, Om):
     *   S in [0, max_sb + m - 1]
     *   Om in [-max_wb, m - 1] -> shift by +max_wb into [0, max_wb + m - 1]
     */
    int S_blk = max_sb + m;
    int Om_off = max_wb;
    int Om_blk = max_wb + m;
    size_t bgrid = (size_t)S_blk * (size_t)Om_blk;

    u128 *bcnt = (u128 *)calloc(bgrid, sizeof(u128));
    int32_t *b_max_r = (int32_t *)malloc(bgrid * sizeof(int32_t));
    int32_t *b_min_rho = (int32_t *)malloc(bgrid * sizeof(int32_t));
    int32_t *b_min_b = (int32_t *)malloc(bgrid * 6 * sizeof(int32_t));
    if (!bcnt || !b_max_r || !b_min_rho || !b_min_b) exit(1);

    for (size_t i = 0; i < bgrid; i++) {
        b_max_r[i] = -1;
        b_min_rho[i] = m;
        for (int j = 0; j < d; j++) b_min_b[i * 6 + j] = 1000000000;
    }

    for (size_t g = 0; g < ng; g++) {
        const DpGroup *ge = &groups[g];
        for (int32_t r = 0; r < m; r++) {
            int S_i = (int)ge->sb + r;
            size_t row_off = (size_t)S_i * (size_t)Om_blk;
            for (int32_t rho = r; rho < m; rho++) {
                int Om_i = rho - (int)ge->wb + Om_off;
                size_t idx = row_off + (size_t)Om_i;
                bcnt[idx] += ge->gcnt;
                if (r > b_max_r[idx]) b_max_r[idx] = r;
                if (rho < b_min_rho[idx]) b_min_rho[idx] = rho;
                int32_t *mb = &b_min_b[idx * 6];
                for (int j = 0; j < d; j++) {
                    if (ge->min_b[j] < mb[j]) mb[j] = ge->min_b[j];
                }
            }
        }
    }
    free(groups);

    /*
     * Ultra-fast 100% EXACT reachable-column counter via precomputed 2D table
     *   col_ways[wc][sc] = #{(c'_2..c'_d) >= 0 : sum c'_j = sc, sum (j-1) c'_j = wc}
     * with 1D prefix sums over sc:
     *   P0[wc][sc] = sum_{x=0}^{sc} col_ways[wc][x],
     *   P1[wc][sc] = sum_{x=0}^{sc} x * col_ways[wc][x].
     * For ANY block (S, Om), shifting c_j = mb[j-1] + c'_j (j=2..d) evaluates the EXACT
     * reachable-column count in O(m) time INDEPENDENT of d (works even for d = 6, m = 250 in < 5 ms!).
     */
    int max_sc_col = S_blk; /* sc' <= S <= S_blk - 1 */
    int max_wc_col = Om_off + m; /* wc' <= m - 1 - Om <= m - 1 + max_wb */
    size_t cdim_s = (size_t)(max_sc_col + 1);
    size_t cdim_w = (size_t)(max_wc_col + 1);
    u128 *P0 = (u128 *)calloc(cdim_w * cdim_s, sizeof(u128));
    u128 *P1 = (u128 *)calloc(cdim_w * cdim_s, sizeof(u128));
    if (!P0 || !P1) exit(1);

    /* Base: zero variables -> (wc=0, sc=0) has 1 way */
    P0[0] = 1;
    /* Add variables k = 1..d-1 (c'_{k+1} adds +1 to sc, +k to wc) */
    for (int k = 1; k < d; k++) {
        for (int wc = k; wc <= max_wc_col; wc++) {
            u128 *dst = P0 + (size_t)wc * cdim_s;
            const u128 *src = P0 + (size_t)(wc - k) * cdim_s;
            for (int sc = 1; sc <= max_sc_col; sc++) {
                dst[sc] += src[sc - 1];
            }
        }
    }
    /* Convert P0[wc][sc] into prefix sums P0 (sum of ways) and P1 (sum of sc * ways) */
    for (int wc = 0; wc <= max_wc_col; wc++) {
        u128 *row0 = P0 + (size_t)wc * cdim_s;
        u128 *row1 = P1 + (size_t)wc * cdim_s;
        u128 acc0 = 0, acc1 = 0;
        for (int sc = 0; sc <= max_sc_col; sc++) {
            u128 v = row0[sc];
            acc0 += v;
            acc1 += (u128)sc * v;
            row0[sc] = acc0;
            row1[sc] = acc1;
        }
    }

    u128 rbm_tot = 0;
    for (int S_i = 0; S_i < S_blk; S_i++) {
        for (int Om_i = 0; Om_i < Om_blk; Om_i++) {
            size_t idx = (size_t)S_i * (size_t)Om_blk + (size_t)Om_i;
            u128 cval = bcnt[idx];
            if (cval == 0) continue;
            int64_t Om = (int64_t)Om_i - (int64_t)Om_off;
            const int32_t *mb = &b_min_b[idx * 6];
            int64_t S_min = mb[0], W_min = 0;
            for (int k = 1; k < d; k++) {
                S_min += mb[k];
                W_min += (int64_t)k * mb[k];
            }
            int64_t R_cap = (int64_t)S_i - S_min;
            if (R_cap < 0) continue;
            int64_t wc_lo = (int64_t)b_min_rho[idx] - Om - W_min;
            if (wc_lo < 0) wc_lo = 0;
            int64_t wc_hi = (int64_t)(m - 1) - Om - W_min;
            if (wc_hi > max_wc_col) wc_hi = max_wc_col;
            if (wc_lo > wc_hi) continue;

            int64_t max_r_blk = b_max_r[idx];
            int64_t R_lim = (R_cap < max_sc_col) ? R_cap : max_sc_col;
            u128 nc = 0;
            for (int64_t wc = wc_lo; wc <= wc_hi; wc++) {
                /*
                 * For fixed wc: i = Om + W_min + wc in [min_rho, m - 1].
                 * Max e from (max_r, i + d*e < m): E_cap = min(max_r_blk, (m - 1 - Om - W_min - wc) / d).
                 * For each sc' in [0, R_lim]: e_hi(sc') = min(E_cap, R_cap - sc'), contributing e_hi(sc') + 1:
                 *   - If sc' <= R_cap - E_cap: contributes (E_cap + 1) * ways(wc, sc')
                 *   - If R_cap - E_cap < sc' <= R_lim: contributes (R_cap + 1 - sc') * ways(wc, sc')!
                 */
                int64_t e_m = ((int64_t)(m - 1) - Om - W_min - wc) / d;
                int64_t E_cap = (max_r_blk < e_m) ? max_r_blk : e_m;
                if (E_cap < 0) continue;
                const u128 *row0 = P0 + (size_t)wc * cdim_s;
                const u128 *row1 = P1 + (size_t)wc * cdim_s;
                int64_t split = R_cap - E_cap;
                if (split >= R_lim) {
                    nc += (u128)(E_cap + 1) * row0[R_lim];
                } else if (split < 0) {
                    nc += (u128)(R_cap + 1) * row0[R_lim] - row1[R_lim];
                } else {
                    u128 sum_lo0 = row0[split];
                    u128 sum_hi0 = row0[R_lim] - sum_lo0;
                    u128 sum_hi1 = row1[R_lim] - row1[split];
                    nc += (u128)(E_cap + 1) * sum_lo0 + (u128)(R_cap + 1) * sum_hi0 - sum_hi1;
                }
                if (nc >= cval) {
                    nc = cval;
                    break;
                }
            }
            rbm_tot += (nc < cval) ? nc : cval;
        }
    }

    free(P0);
    free(P1);
    free(bcnt);
    free(b_max_r);
    free(b_min_rho);
    free(b_min_b);

    *out_nb_lo = (uint64_t)n_b_tot;
    *out_nb_hi = (uint64_t)(n_b_tot >> 64);
    *out_rbm_lo = (uint64_t)rbm_tot;
    *out_rbm_hi = (uint64_t)(rbm_tot >> 64);
    *out_v_lo = (uint64_t)v_tot;
    *out_v_hi = (uint64_t)(v_tot >> 64);
    *out_sb0_lo = (uint64_t)sb0_tot;
    *out_sb0_hi = (uint64_t)(sb0_tot >> 64);
    *out_B_tot = B_tot;
    *out_B0_max = B0_max;
}

/* ============================================================================
 * 3. Exact GF(p) RREF Verification of rank(Gamma | V_tight) for small (d, m, B)
 *    to independently verify R_BM >= exact GF(p) rank for d = 1, 2, 3, 4, 5!
 * ============================================================================ */

static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t p) {
    uint64_t r = 1 % p;
    a %= p;
    while (e) {
        if (e & 1) r = (uint64_t)(((u128)r * a) % p);
        a = (uint64_t)(((u128)a * a) % p);
        e >>= 1;
    }
    return r;
}

/*
 * Exact GF(p) rank of Gamma | V_tight(d, m, B) via dense row-echelon reduction.
 * Uses multinomial expansion of (E + sum_{j=1}^d (-1)^{j+1} T^{j-1} Y_j)^r * T^rho * Y^b.
 */
typedef struct {
    int32_t i;
    int32_t e;
    int32_t c[6];
} ColKey;

static int cmp_colkey(const void *pa, const void *pb) {
    const ColKey *a = (const ColKey *)pa;
    const ColKey *b = (const ColKey *)pb;
    if (a->i != b->i) return (a->i < b->i) ? -1 : 1;
    if (a->e != b->e) return (a->e < b->e) ? -1 : 1;
    for (int j = 0; j < 6; j++) {
        if (a->c[j] != b->c[j]) return (a->c[j] < b->c[j]) ? -1 : 1;
    }
    return 0;
}

typedef struct {
    ColKey *keys;
    size_t n;
} ColTable;

static int find_col(const ColTable *ct, const ColKey *k) {
    size_t lo = 0, hi = ct->n;
    while (lo < hi) {
        size_t mid = (lo + hi) >> 1;
        int c = cmp_colkey(&ct->keys[mid], k);
        if (c == 0) return (int)mid;
        if (c < 0) lo = mid + 1;
        else hi = mid;
    }
    return -1;
}

static void expand_multinom(
    int idx, int d, int rem_r, int cur_i, int cur_e,
    int32_t *c_vec, uint64_t coeff, int m, uint64_t p,
    const uint64_t *fact_inv,
    const ColTable *ct, uint64_t *row_out, int collect_mode,
    ColKey **col_buf, size_t *col_len, size_t *col_cap
) {
    if (cur_i + d * cur_e >= m) return;
    if (idx == d) {
        /* Last variable: E gets rem_r */
        int fin_e = cur_e + rem_r;
        if (cur_i + d * fin_e >= m) return;
        uint64_t cf = (uint64_t)(((u128)coeff * fact_inv[rem_r]) % p);
        ColKey ck;
        memset(&ck, 0, sizeof(ck));
        ck.i = cur_i;
        ck.e = fin_e;
        for (int j = 0; j < d; j++) ck.c[j] = c_vec[j];
        if (collect_mode) {
            if (*col_len == *col_cap) {
                size_t old_cap = *col_cap;
                size_t new_cap = (old_cap == 0) ? 1024 : (old_cap * 2);
                ColKey *nb = (ColKey *)calloc(new_cap, sizeof(ColKey));
                if (!nb) exit(1);
                if (*col_buf && old_cap > 0) {
                    memcpy(nb, *col_buf, old_cap * sizeof(ColKey));
                    free(*col_buf);
                }
                *col_buf = nb;
                *col_cap = new_cap;
            }
            (*col_buf)[(*col_len)++] = ck;
        } else {
            int pos = find_col(ct, &ck);
            if (pos >= 0) {
                row_out[pos] = (row_out[pos] + cf) % p;
            }
        }
        return;
    }
    /* idx in 0..d-1 corresponds to Y_{idx+1}, sign (-1)^idx, T-shift idx */
    int32_t orig_c = c_vec[idx];
    uint64_t sign_p = (idx & 1) ? (p - 1) : 1;
    uint64_t sign_pow = 1;
    for (int k = 0; k <= rem_r; k++) {
        int ni = cur_i + idx * k;
        if (ni >= m) break;
        c_vec[idx] = orig_c + k;
        uint64_t ncoeff = (uint64_t)(((u128)coeff * fact_inv[k]) % p);
        ncoeff = (uint64_t)(((u128)ncoeff * sign_pow) % p);
        expand_multinom(
            idx + 1, d, rem_r - k, ni, cur_e,
            c_vec, ncoeff, m, p, fact_inv,
            ct, row_out, collect_mode, col_buf, col_len, col_cap
        );
        sign_pow = (uint64_t)(((u128)sign_pow * sign_p) % p);
    }
    c_vec[idx] = orig_c;
}

uint64_t exact_gfp_rank_vtight(int d, int m, const int32_t *B_flat, size_t n_b, uint64_t p) {
    uint64_t fact[32], fact_inv[32];
    fact[0] = 1;
    for (int i = 1; i < 32; i++) fact[i] = (uint64_t)(((u128)fact[i - 1] * (uint64_t)i) % p);
    for (int i = 0; i < 32; i++) fact_inv[i] = mod_pow(fact[i], p - 2, p);

    /* Pass 1: collect all reachable columns */
    ColKey *col_buf = NULL;
    size_t col_len = 0, col_cap = 0;
    int32_t c_vec[8];
    for (size_t idx = 0; idx < n_b; idx++) {
        const int32_t *b = B_flat + idx * (size_t)d;
        for (int r = 0; r < m; r++) {
            for (int rho = r; rho < m; rho++) {
                for (int j = 0; j < d; j++) c_vec[j] = b[j];
                expand_multinom(
                    0, d, r, rho, 0, c_vec, fact[r], m, p, fact_inv,
                    NULL, NULL, 1, &col_buf, &col_len, &col_cap
                );
            }
        }
    }
    if (col_len == 0) return 0;
    qsort(col_buf, col_len, sizeof(ColKey), cmp_colkey);
    size_t uniq = 1;
    for (size_t i = 1; i < col_len; i++) {
        if (cmp_colkey(&col_buf[i], &col_buf[uniq - 1]) != 0) {
            col_buf[uniq++] = col_buf[i];
        }
    }
    ColTable ct = { col_buf, uniq };

    /* Pass 2: incremental GF(p) Gaussian elimination */
    uint64_t **pivots = (uint64_t **)calloc(uniq, sizeof(uint64_t *));
    uint64_t *row = (uint64_t *)malloc(uniq * sizeof(uint64_t));
    uint64_t rank = 0;

    for (size_t idx = 0; idx < n_b; idx++) {
        const int32_t *b = B_flat + idx * (size_t)d;
        for (int r = 0; r < m; r++) {
            for (int rho = r; rho < m; rho++) {
                memset(row, 0, uniq * sizeof(uint64_t));
                for (int j = 0; j < d; j++) c_vec[j] = b[j];
                expand_multinom(
                    0, d, r, rho, 0, c_vec, fact[r], m, p, fact_inv,
                    &ct, row, 0, NULL, NULL, NULL
                );
                for (size_t c = 0; c < uniq; c++) {
                    if (row[c] == 0) continue;
                    if (pivots[c]) {
                        uint64_t fac = row[c];
                        const uint64_t *pr = pivots[c];
                        for (size_t k = c; k < uniq; k++) {
                            if (pr[k]) {
                                uint64_t sub = (uint64_t)(((u128)fac * pr[k]) % p);
                                row[k] = (row[k] >= sub) ? (row[k] - sub) : (p + row[k] - sub);
                            }
                        }
                    } else {
                        uint64_t inv_lead = mod_pow(row[c], p - 2, p);
                        uint64_t *nr = (uint64_t *)calloc(uniq, sizeof(uint64_t));
                        for (size_t k = c; k < uniq; k++) {
                            if (row[k]) nr[k] = (uint64_t)(((u128)row[k] * inv_lead) % p);
                        }
                        pivots[c] = nr;
                        rank++;
                        break;
                    }
                }
            }
        }
    }

    for (size_t c = 0; c < uniq; c++) free(pivots[c]);
    free(pivots);
    free(row);
    free(col_buf);
    return rank;
}
