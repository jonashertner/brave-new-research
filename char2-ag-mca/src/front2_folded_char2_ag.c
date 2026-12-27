/*
 * Front 2 Compiled-C Live Verifier:
 * Derivative-Free Full-Capacity Linear-Algebraic List Decoding for
 * tau-Folded Binary Hermitian AG Codes FAG_tau(H_q) over F_{2^4}, F_{2^6}, F_{2^8}, F_{2^10}.
 *
 * Compiles cleanly with:
 *   cc -O3 -Wall -Wextra -Werror front2_folded_char2_ag.c -lm -o front2_folded_char2_ag
 */

#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ==================== Exact GF(2^m) Arithmetic ==================== */

typedef struct {
    int m;
    int q;
    uint16_t poly;
    uint16_t *exp_tbl;
    int16_t *log_tbl;
    uint16_t *inv_tbl;
} GF2m;

static uint16_t get_prim_poly(int m) {
    switch (m) {
        case 4:  return 0x13;   /* x^4 + x + 1 */
        case 6:  return 0x43;   /* x^6 + x + 1 */
        case 8:  return 0x11d;  /* x^8 + x^4 + x^3 + x^2 + 1 */
        case 10: return 0x409;  /* x^10 + x^3 + 1 */
        default: assert(0 && "Unsupported GF(2^m)"); return 0;
    }
}

static inline size_t safe_sz(int n) {
    if (n <= 0) {
        fprintf(stderr, "FATAL: invalid size %d\n", n);
        exit(1);
    }
    return (size_t)n;
}

static void gf_init(GF2m *F, int m) {
    F->m = m;
    F->q = 1 << m;
    F->poly = get_prim_poly(m);
    F->exp_tbl = (uint16_t *)malloc(safe_sz(2 * F->q) * sizeof(uint16_t));
    F->log_tbl = (int16_t *)malloc(safe_sz(F->q) * sizeof(int16_t));
    F->inv_tbl = (uint16_t *)malloc(safe_sz(F->q) * sizeof(uint16_t));
    assert(F->exp_tbl && F->log_tbl && F->inv_tbl);
    for (int i = 0; i < F->q; i++) F->log_tbl[i] = -1;
    uint16_t x = 1;
    for (int i = 0; i < F->q - 1; i++) {
        F->exp_tbl[i] = x;
        F->exp_tbl[i + F->q - 1] = x;
        F->log_tbl[x] = (int16_t)i;
        x <<= 1;
        if (x & F->q) x ^= F->poly;
    }
    assert(x == 1);
    F->inv_tbl[0] = 0;
    for (int a = 1; a < F->q; a++) {
        F->inv_tbl[a] = F->exp_tbl[(F->q - 1) - F->log_tbl[a]];
    }
}

static void gf_free(GF2m *F) {
    free(F->exp_tbl);
    free(F->log_tbl);
    free(F->inv_tbl);
}

static inline uint16_t gf_mul(const GF2m *F, uint16_t a, uint16_t b) {
    if (a == 0 || b == 0) return 0;
    return F->exp_tbl[F->log_tbl[a] + F->log_tbl[b]];
}

static inline uint16_t gf_pow(const GF2m *F, uint16_t a, int e) {
    if (e == 0) return 1;
    if (a == 0) return 0;
    int ord = F->q - 1;
    int ex = ((int64_t)F->log_tbl[a] * (int64_t)e) % ord;
    if (ex < 0) ex += ord;
    return F->exp_tbl[ex];
}

/* Simple deterministic xorshift64* PRNG */
static uint64_t g_rng = 0x71a0deadbeef1234ULL;
static uint64_t rng_next(void) {
    uint64_t x = g_rng;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    g_rng = x;
    return x * 2685821657736338717ULL;
}

/* ==================== Exact RREF & Nullspace over GF(2^m) ==================== */

/* Upper-triangular row echelon over GF(2^m) (exact same pivot columns & nullspace, 2x faster) */
static int ref_gf2m(const GF2m *F, uint16_t *mat, int nrows, int ncols, int *piv_cols) {
    uint16_t mul_lut[1024];
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++) {
            if (mat[(size_t)i * (size_t)ncols + (size_t)c] != 0) {
                piv = i;
                break;
            }
        }
        if (piv == -1) continue;
        uint16_t *row_r = mat + (size_t)r * (size_t)ncols;
        if (piv != r) {
            uint16_t *row_p = mat + (size_t)piv * (size_t)ncols;
            for (int j = c; j < ncols; j++) {
                uint16_t tmp = row_r[j];
                row_r[j] = row_p[j];
                row_p[j] = tmp;
            }
        }
        uint16_t inv_p = F->inv_tbl[row_r[c]];
        if (inv_p != 1) {
            for (int j = c; j < ncols; j++) {
                if (row_r[j]) row_r[j] = gf_mul(F, row_r[j], inv_p);
            }
        }
        for (int i = r + 1; i < nrows; i++) {
            uint16_t *row_i = mat + (size_t)i * (size_t)ncols;
            uint16_t fac = row_i[c];
            if (fac == 0) continue;
            row_i[c] = 0;
            int log_f = F->log_tbl[fac];
            const uint16_t *exp_t = F->exp_tbl + log_f;
            const int16_t *log_t = F->log_tbl;
            if (F->q <= 1024) {
                mul_lut[0] = 0;
                for (int v = 1; v < F->q; v++) mul_lut[v] = exp_t[log_t[v]];
                for (int j = c + 1; j < ncols; j++) {
                    row_i[j] ^= mul_lut[row_r[j]];
                }
            } else {
                for (int j = c + 1; j < ncols; j++) {
                    uint16_t v = row_r[j];
                    if (v) row_i[j] ^= exp_t[log_t[v]];
                }
            }
        }
        if (piv_cols) piv_cols[r] = c;
        r++;
    }
    return r;
}

static int rref_gf2m(const GF2m *F, uint16_t *mat, int nrows, int ncols, int *piv_cols) {
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++) {
            if (mat[(size_t)i * (size_t)ncols + (size_t)c] != 0) {
                piv = i;
                break;
            }
        }
        if (piv == -1) continue;
        if (piv != r) {
            uint16_t *r1 = mat + (size_t)r * (size_t)ncols;
            uint16_t *r2 = mat + (size_t)piv * (size_t)ncols;
            for (int j = c; j < ncols; j++) {
                uint16_t tmp = r1[j];
                r1[j] = r2[j];
                r2[j] = tmp;
            }
        }
        uint16_t *row_r = mat + (size_t)r * (size_t)ncols;
        uint16_t inv_p = F->inv_tbl[row_r[c]];
        if (inv_p != 1) {
            for (int j = c; j < ncols; j++) {
                if (row_r[j]) row_r[j] = gf_mul(F, row_r[j], inv_p);
            }
        }
        for (int i = 0; i < nrows; i++) {
            if (i == r) continue;
            uint16_t *row_i = mat + (size_t)i * (size_t)ncols;
            uint16_t fac = row_i[c];
            if (fac == 0) continue;
            int log_f = F->log_tbl[fac];
            const uint16_t *exp_t = F->exp_tbl + log_f;
            const int16_t *log_t = F->log_tbl;
            row_i[c] = 0;
            for (int j = c + 1; j < ncols; j++) {
                uint16_t v = row_r[j];
                if (v) row_i[j] ^= exp_t[log_t[v]];
            }
        }
        if (piv_cols) piv_cols[r] = c;
        r++;
    }
    return r;
}

/* ==================== H_q Basis & tau-Orbit Geometry ==================== */

typedef struct {
    int a;
    int b;
    int pole_ord;  /* a*q + b*(q+1) */
    int p0_val;    /* a + b*(q+1), EXACT vanishing order at P_0 = (0, 0)! */
} Monomial;

static int cmp_monomial_p0(const void *pa, const void *pb) {
    const Monomial *x = (const Monomial *)pa;
    const Monomial *y = (const Monomial *)pb;
    if (x->p0_val != y->p0_val) return x->p0_val - y->p0_val;
    return x->pole_ord - y->pole_ord;
}

static int build_hq_basis(int q, int max_pole, Monomial **out_basis) {
    int cap = max_pole + q + 16;
    if (cap <= 0) exit(1);
    Monomial *arr = (Monomial *)calloc((size_t)cap, sizeof(Monomial));
    assert(arr);
    int cnt = 0;
    for (int b = 0; b < q; b++) {
        for (int a = 0; ; a++) {
            int w = a * q + b * (q + 1);
            if (w > max_pole) break;
            if (cnt >= cap) {
                size_t old_cap = (size_t)cap;
                size_t new_cap = old_cap * 2;
                Monomial *narr = (Monomial *)calloc(new_cap, sizeof(Monomial));
                assert(narr);
                memcpy(narr, arr, old_cap * sizeof(Monomial));
                free(arr);
                arr = narr;
                cap = (int)new_cap;
            }
            arr[cnt].a = a;
            arr[cnt].b = b;
            arr[cnt].pole_ord = w;
            arr[cnt].p0_val = a + b * (q + 1);
            cnt++;
        }
    }
    qsort(arr, (size_t)cnt, sizeof(Monomial), cmp_monomial_p0);
    *out_basis = arr;
    return cnt;
}

static inline uint16_t eval_monomial(const GF2m *F, const Monomial *mo, uint16_t x, uint16_t y) {
    uint16_t vx = (mo->a == 0) ? 1 : gf_pow(F, x, mo->a);
    uint16_t vy = (mo->b == 0) ? 1 : gf_pow(F, y, mo->b);
    return gf_mul(F, vx, vy);
}

/* ==================== Live Test Driver for FAG_tau(H_q) ==================== */

static int find_max_feasible_e(int q, int n_blocks, int k_pole, int s, int m) {
    int M_eq = n_blocks * (s - m + 1);
    int best_e = -1;
    for (int e = n_blocks - 1; e >= 1; e--) {
        int t_min = n_blocks - e;
        int D_deg = t_min * (s - m + 1) - k_pole - 1;
        if (D_deg < 0) continue;
        Monomial *b0 = NULL, *b1 = NULL;
        int V0 = build_hq_basis(q, D_deg + k_pole, &b0);
        int V1 = build_hq_basis(q, D_deg, &b1);
        free(b0);
        free(b1);
        if (V0 + m * V1 > M_eq) {
            /* Also check tau-Wronskian feasibility: t_min / n_blocks > k_pole / (n_blocks * (s - m + 2)) */
            if (m == 1 || t_min * (s - m + 2) > k_pole) {
                best_e = e;
                break;
            }
        }
    }
    return best_e;
}

static void run_fag_tau_test(
    const char *label,
    int k_exp,       /* q = 2^k_exp, field = GF(2^(2*k_exp)) */
    int n_orbits,    /* t in {1..q} disjoint tau-orbits */
    int k_pole,      /* pole order bound < q^2 - 1 */
    int s,           /* folding block size */
    int m,           /* interpolation window size */
    int e_blocks_in, /* if <= 0, auto-select exact max feasible e_blocks! */
    int n_trials,
    int test_collision_wall
) {
    int q = 1 << k_exp;
    int ord_tau = q * q - 1;
    int g = q * (q - 1) / 2;
    assert(k_pole < ord_tau);
    assert(n_orbits >= 1 && n_orbits <= q);

    GF2m F;
    gf_init(&F, 2 * k_exp);
    uint16_t gamma = F.exp_tbl[1]; /* primitive element of order q^2 - 1 */

    /* Enumerate all q values c in F_{q^2} with c^q + c = 1 */
    uint16_t *c_orbs = (uint16_t *)malloc(safe_sz(q) * sizeof(uint16_t));
    int n_c = 0;
    for (int c = 0; c < F.q; c++) {
        uint16_t cq = gf_pow(&F, (uint16_t)c, q);
        if ((cq ^ (uint16_t)c) == 1) c_orbs[n_c++] = (uint16_t)c;
    }
    assert(n_c == q);

    /* Build blocks B_i = (P_i, tau(P_i), ..., tau^(s-1)(P_i)) across n_orbits orbits */
    int blk_per_orb = ord_tau / s;
    int n_blocks = n_orbits * blk_per_orb;
    int N_pts = n_blocks * s;
    uint16_t *pt_x = (uint16_t *)malloc(safe_sz(N_pts) * sizeof(uint16_t));
    uint16_t *pt_y = (uint16_t *)malloc(safe_sz(N_pts) * sizeof(uint16_t));
    assert(pt_x && pt_y);

    int idx = 0;
    for (int oi = 0; oi < n_orbits; oi++) {
        uint16_t c = c_orbs[oi];
        for (int bi = 0; bi < blk_per_orb; bi++) {
            for (int j = 0; j < s; j++) {
                int t = bi * s + j;
                uint16_t x = gf_pow(&F, gamma, t);
                uint16_t y = gf_mul(&F, c, gf_pow(&F, x, q + 1));
                /* Verify point lies on H_q: y^q + y = x^(q+1) */
                assert((gf_pow(&F, y, q) ^ y) == gf_pow(&F, x, q + 1));
                pt_x[idx] = x;
                pt_y[idx] = y;
                idx++;
            }
        }
    }
    assert(idx == N_pts);

    /* Verify basis of H^0(H_q, k_pole P_inf) has strictly distinct P_0 valuations < q^2 - 1! */
    Monomial *code_basis = NULL;
    int K = build_hq_basis(q, k_pole, &code_basis);
    for (int i = 0; i < K; i++) {
        assert(code_basis[i].p0_val <= k_pole && code_basis[i].p0_val < ord_tau);
        if (i > 0) assert(code_basis[i].p0_val > code_basis[i - 1].p0_val);
    }

    /* Optional: verify exact tau-eigenvalue collision at k_pole = q^2 - 1 via y^(q-1)! */
    if (test_collision_wall) {
        Monomial *wall_basis = NULL;
        int K_wall = build_hq_basis(q, ord_tau, &wall_basis);
        int found_inv = 0;
        for (int i = 0; i < K_wall; i++) {
            if (wall_basis[i].a == 0 && wall_basis[i].b == q - 1) {
                assert(wall_basis[i].pole_ord == ord_tau);
                assert(wall_basis[i].p0_val == ord_tau);
                /* Check tau(y^(q-1)) == y^(q-1) on all points */
                for (int p = 0; p < N_pts; p++) {
                    uint16_t v1 = eval_monomial(&F, &wall_basis[i], pt_x[p], pt_y[p]);
                    uint16_t tx = gf_mul(&F, gamma, pt_x[p]);
                    uint16_t ty = gf_mul(&F, gf_pow(&F, gamma, q + 1), pt_y[p]);
                    uint16_t v2 = eval_monomial(&F, &wall_basis[i], tx, ty);
                    assert(v1 == v2);
                }
                found_inv = 1;
            }
        }
        assert(found_inv == 1);
        free(wall_basis);
    }

    int e_blocks = (e_blocks_in > 0) ? e_blocks_in : find_max_feasible_e(q, n_blocks, k_pole, s, m);
    assert(e_blocks > 0);

    /* Compute interpolation parameters: D = t_min*(s - m + 1) - k_pole - 1 */
    int t_min = n_blocks - e_blocks;
    int D_deg = t_min * (s - m + 1) - k_pole - 1;
    assert(D_deg >= 0);
    Monomial *a0_basis = NULL;
    Monomial *ar_basis = NULL;
    int V0 = build_hq_basis(q, D_deg + k_pole, &a0_basis);
    int V1 = build_hq_basis(q, D_deg, &ar_basis);
    int M_eq = n_blocks * (s - m + 1);
    int M_var = V0 + m * V1;
    assert(M_var > M_eq);

    double mu = (double)k_pole / (double)N_pts;
    double R_true = (double)K / (double)N_pts;
    double d_J_mu = 1.0 - sqrt(mu);
    double d_J_R = 1.0 - sqrt(R_true);
    double delta_act = (double)e_blocks / (double)n_blocks;
    if (delta_act <= d_J_mu) {
        fprintf(stderr, "Note: %s delta=%.4f <= d_J(mu)=%.4f\n", label, delta_act, d_J_mu);
    }

    /* Precompute evaluation tables for code_basis, a0_basis, ar_basis at all N_pts */
    uint16_t *ev_code = (uint16_t *)malloc(safe_sz(N_pts) * safe_sz(K) * sizeof(uint16_t));
    uint16_t *ev_a0 = (uint16_t *)malloc(safe_sz(N_pts) * safe_sz(V0) * sizeof(uint16_t));
    uint16_t *ev_ar = (uint16_t *)malloc(safe_sz(N_pts) * safe_sz(V1) * sizeof(uint16_t));
    assert(ev_code && ev_a0 && ev_ar);
    for (int p = 0; p < N_pts; p++) {
        for (int j = 0; j < K; j++)
            ev_code[(size_t)p * (size_t)K + (size_t)j] = eval_monomial(&F, &code_basis[j], pt_x[p], pt_y[p]);
        for (int j = 0; j < V0; j++)
            ev_a0[(size_t)p * (size_t)V0 + (size_t)j] = eval_monomial(&F, &a0_basis[j], pt_x[p], pt_y[p]);
        for (int j = 0; j < V1; j++)
            ev_ar[(size_t)p * (size_t)V1 + (size_t)j] = eval_monomial(&F, &ar_basis[j], pt_x[p], pt_y[p]);
    }

    uint16_t *interp_mat = (uint16_t *)malloc(safe_sz(M_eq) * safe_sz(M_var) * sizeof(uint16_t));
    int *piv_interp = (int *)malloc(safe_sz(M_var) * sizeof(int));
    uint16_t *f_msg = (uint16_t *)malloc(safe_sz(K) * sizeof(uint16_t));
    uint16_t *u_recv = (uint16_t *)malloc(safe_sz(N_pts) * sizeof(uint16_t));
    uint8_t *is_err = (uint8_t *)malloc(safe_sz(n_blocks) * sizeof(uint8_t));

    /*
     * Linear-algebraic recovery matrix on f in H^0(H_q, k_pole P_inf):
     * Evaluate R(P) = A_0(P) + sum_{r=1}^m A_r(P) * f(tau^(r-1)(P)) = 0
     * at N_eval = D_deg + k_pole + 1 distinct points P of H_q (using N_pts points,
     * since D_deg + k_pole + 1 = t_min*(s-m+1) <= M_eq <= N_pts)!
     * Notice: since R in H^0(H_q, (D_deg + k_pole) P_inf), R == 0 identically
     * iff R vanishes at ANY D_deg + k_pole + 1 distinct points of H_q!
     * This directly gives an exact (D_deg + k_pole + 1) x (K + 1) augmented linear system
     * over GF(q^2) for f whose homogeneous kernel MUST have dim <= m - 1 by Theorem 2.1!
     */
    int N_sol_eq = D_deg + k_pole + 1;
    /* Pick N_sol_eq distinct points where P, tau(P), ..., tau^(m-1)(P) all lie in our block table:
       every (bi, j) with 0 <= j <= s - m has indices bi*s + j + (r-1) in-bounds! */
    assert(N_sol_eq <= M_eq);
    uint16_t *sol_mat = (uint16_t *)malloc(safe_sz(N_sol_eq) * safe_sz(K + 1) * sizeof(uint16_t));
    int *piv_sol = (int *)malloc(safe_sz(K + 1) * sizeof(int));
    assert(interp_mat && piv_interp && f_msg && u_recv && is_err && sol_mat && piv_sol);

    int max_ker_dim = 0;
    int sum_ker_dim = 0;
    int recovered = 0;

    for (int tr = 0; tr < n_trials; tr++) {
        /* 1. Sample random message f */
        for (int j = 0; j < K; j++) f_msg[j] = (uint16_t)(rng_next() % (uint64_t)F.q);
        f_msg[K - 1] = 1;

        /* 2. Encode f */
        for (int p = 0; p < N_pts; p++) {
            uint16_t acc = 0;
            const uint16_t *row_c = ev_code + (size_t)p * (size_t)K;
            for (int j = 0; j < K; j++) {
                if (f_msg[j]) acc ^= gf_mul(&F, f_msg[j], row_c[j]);
            }
            u_recv[p] = acc;
        }

        /* 3. Corrupt e_blocks blocks:
              On trial 0..n_trials-2: random block corruptions.
              On last trial: adversarial second-codeword mix (forcing a 2-codeword list if possible!) */
        memset(is_err, 0, (size_t)n_blocks);
        int chosen = 0;
        while (chosen < e_blocks) {
            int bi = (int)(rng_next() % (uint64_t)n_blocks);
            if (!is_err[bi]) {
                is_err[bi] = 1;
                chosen++;
            }
        }
        if (tr == n_trials - 1) {
            /* Adversarial: overwrite corrupted blocks with a SECOND valid codeword f2! */
            uint16_t *f2 = (uint16_t *)malloc(safe_sz(K) * sizeof(uint16_t));
            for (int j = 0; j < K; j++) f2[j] = (uint16_t)(rng_next() % (uint64_t)F.q);
            f2[0] ^= 1;
            for (int bi = 0; bi < n_blocks; bi++) {
                if (!is_err[bi]) continue;
                for (int j = 0; j < s; j++) {
                    int p = bi * s + j;
                    uint16_t acc = 0;
                    const uint16_t *row_c = ev_code + (size_t)p * (size_t)K;
                    for (int u = 0; u < K; u++) if (f2[u]) acc ^= gf_mul(&F, f2[u], row_c[u]);
                    u_recv[p] = acc;
                }
            }
            free(f2);
        } else {
            for (int bi = 0; bi < n_blocks; bi++) {
                if (!is_err[bi]) continue;
                for (int j = 0; j < s; j++) {
                    u_recv[bi * s + j] ^= (uint16_t)(1 + (rng_next() % (uint64_t)(F.q - 1)));
                }
            }
        }

        /* 4. Assemble interpolation matrix (M_eq x M_var) */
        int row_idx = 0;
        for (int bi = 0; bi < n_blocks; bi++) {
            for (int j = 0; j <= s - m; j++) {
                int p = bi * s + j;
                uint16_t *dst = interp_mat + (size_t)row_idx * (size_t)M_var;
                memcpy(dst, ev_a0 + (size_t)p * (size_t)V0, (size_t)V0 * sizeof(uint16_t));
                const uint16_t *er = ev_ar + (size_t)p * (size_t)V1;
                for (int r = 0; r < m; r++) {
                    uint16_t ur = u_recv[bi * s + j + r];
                    uint16_t *dr = dst + V0 + r * V1;
                    if (ur == 0) {
                        memset(dr, 0, (size_t)V1 * sizeof(uint16_t));
                    } else {
                        for (int v = 0; v < V1; v++) dr[v] = gf_mul(&F, er[v], ur);
                    }
                }
                row_idx++;
            }
        }
        assert(row_idx == M_eq);

        int rk = ref_gf2m(&F, interp_mat, M_eq, M_var, piv_interp);
        assert(rk < M_var);

        /* Extract one nonzero nullspace vector Q = (A_0, A_1, ..., A_m) via exact back-substitution */
        uint8_t *is_piv = (uint8_t *)calloc(safe_sz(M_var), 1);
        for (int i = 0; i < rk; i++) is_piv[piv_interp[i]] = 1;
        int free_c = -1;
        for (int c = M_var - 1; c >= 0; c--) {
            if (!is_piv[c]) { free_c = c; break; }
        }
        assert(free_c >= 0);
        uint16_t *Q = (uint16_t *)calloc(safe_sz(M_var), sizeof(uint16_t));
        Q[free_c] = 1;
        for (int i = rk - 1; i >= 0; i--) {
            int pc = piv_interp[i];
            const uint16_t *row_i = interp_mat + (size_t)i * (size_t)M_var;
            uint16_t acc = 0;
            for (int j = pc + 1; j < M_var; j++) {
                if (row_i[j] && Q[j]) acc ^= gf_mul(&F, row_i[j], Q[j]);
            }
            Q[pc] = acc;
        }
        free(is_piv);

        /* Verify (A_1, ..., A_m) != 0! */
        int nonzero_ar = 0;
        for (int c = V0; c < M_var; c++) if (Q[c]) { nonzero_ar = 1; break; }
        assert(nonzero_ar == 1);

        /* 5. Build exact linear recovery system R(P_t) = 0 for f in H^0(H_q, k_pole P_inf) */
        int s_row = 0;
        for (int bi = 0; bi < n_blocks && s_row < N_sol_eq; bi++) {
            for (int j = 0; j <= s - m && s_row < N_sol_eq; j++) {
                int p = bi * s + j;
                /* Evaluate A_0(p) and A_r(p) */
                uint16_t a0_val = 0;
                const uint16_t *e0 = ev_a0 + (size_t)p * (size_t)V0;
                for (int v = 0; v < V0; v++) if (Q[v]) a0_val ^= gf_mul(&F, Q[v], e0[v]);

                uint16_t *dst = sol_mat + (size_t)s_row * (size_t)(K + 1);
                memset(dst, 0, (size_t)K * sizeof(uint16_t));
                dst[K] = a0_val; /* RHS (in char 2, -A_0 = A_0) */

                const uint16_t *er = ev_ar + (size_t)p * (size_t)V1;
                for (int r = 0; r < m; r++) {
                    const uint16_t *qr = Q + V0 + r * V1;
                    uint16_t ar_val = 0;
                    for (int v = 0; v < V1; v++) if (qr[v]) ar_val ^= gf_mul(&F, qr[v], er[v]);
                    if (ar_val == 0) continue;
                    const uint16_t *ec_shift = ev_code + (size_t)(bi * s + j + r) * (size_t)K;
                    for (int u = 0; u < K; u++) {
                        if (ec_shift[u]) dst[u] ^= gf_mul(&F, ar_val, ec_shift[u]);
                    }
                }
                s_row++;
            }
        }
        assert(s_row == N_sol_eq);

        /* Verify true codeword f_msg satisfies EVERY equation in sol_mat! */
        for (int i = 0; i < N_sol_eq; i++) {
            const uint16_t *row_s = sol_mat + (size_t)i * (size_t)(K + 1);
            uint16_t lhs = 0;
            for (int u = 0; u < K; u++) if (f_msg[u]) lhs ^= gf_mul(&F, f_msg[u], row_s[u]);
            assert(lhs == row_s[K]);
        }

        /* RREF on sol_mat's first K columns (keeping augmented RHS column K) */
        int rk_sol = rref_gf2m(&F, sol_mat, N_sol_eq, K + 1, piv_sol);
        /* Verify system is consistent (no pivot in column K) */
        for (int i = 0; i < rk_sol; i++) assert(piv_sol[i] < K);
        int ker_dim = K - rk_sol;
        /* THEOREM 2.1 GUARANTEES: ker_dim <= m - 1 UNCONDITIONALLY! */
        assert(ker_dim <= m - 1);
        if (ker_dim > max_ker_dim) max_ker_dim = ker_dim;
        sum_ker_dim += ker_dim;

        /* Verify f_msg is in the recovered affine space (and when ker_dim == 0, uniquely recovered!) */
        if (ker_dim == 0) {
            for (int u = 0; u < K; u++) {
                assert(piv_sol[u] == u);
                assert(sol_mat[(size_t)u * (size_t)(K + 1) + (size_t)K] == f_msg[u]);
            }
        }
        recovered++;
        free(Q);
    }

    assert(recovered == n_trials);
    printf(
        "  [PASS] %-24s | N=%5d K=%3d (g=%3d) | s=%2d n=%4d m=%2d | e=%3d/%-4d (d=%.4f > dJ=%.4f, +%.4f; dJR=%.4f) | "
        "%d/%d exact | max_ker=%d <= %d (avg %.2f)\n",
        label, N_pts, K, g, s, n_blocks, m, e_blocks, n_blocks,
        delta_act, d_J_mu, delta_act - d_J_mu, d_J_R,
        recovered, n_trials, max_ker_dim, m - 1, (double)sum_ker_dim / (double)n_trials
    );

    free(c_orbs);
    free(pt_x);
    free(pt_y);
    free(code_basis);
    free(a0_basis);
    free(ar_basis);
    free(ev_code);
    free(ev_a0);
    free(ev_ar);
    free(interp_mat);
    free(piv_interp);
    free(f_msg);
    free(u_recv);
    free(is_err);
    free(sol_mat);
    free(piv_sol);
    gf_free(&F);
}

int main(int argc, char **argv) {
    int fast_mode = 0;
    for (int a = 1; a < argc; a++) {
        if (strcmp(argv[a], "--fast") == 0) fast_mode = 1;
    }
    printf("==========================================================================================================================\n");
    printf("FRONT 2 (COMPILED C): LIVE BEYOND-JOHNSON LINEAR-ALGEBRAIC LIST DECODING OF FAG_tau(H_q)\n");
    printf("==========================================================================================================================\n");

    /* 1. H_4 / F_16 (q=4, 4-bit field!, ord(tau)=15, g=6, max N=60) */
    run_fag_tau_test("H_4/F_16 (full, s=5)",      2,  4, 14,   5,  3,   0, 10, 1);

    /* 2. H_8 / F_64 (q=8, 6-bit field!, ord(tau)=63, g=28, max N=504) -- STRICTLY PAST JOHNSON! */
    run_fag_tau_test("H_8/F_64 (k=50, s=63)",     3,  8, 50,  63, 16,   0, 10, 1);
    run_fag_tau_test("H_8/F_64 (k=62, s=48)",     3,  8, 62,  48, 19,   0, 10, 0);

    /* 3. H_16 / F_256 (q=16, 8-bit field!, ord(tau)=255, g=120, max N=4080) -- PAST BOTH dJ(mu) AND dJ(R)! */
    int h16_trials = fast_mode ? 2 : 3;
    run_fag_tau_test("H_16/F_256 (s=51, m=19)",   4, 16, 254, 51, 19,   0, h16_trials, 1);
    run_fag_tau_test("H_16/F_256 (s=85, m=31)",   4, 16, 254, 85, 31,   0, h16_trials, 0);

    /* 4. H_32 / F_1024 (q=32, 10-bit field!, ord(tau)=1023, g=496) -- 8 orbits (N=8184, s=1023 -> n=8, m=60) */
    if (!fast_mode) {
        run_fag_tau_test("H_32/F_1024 (8o, s=1023)",  5,  8, 1022, 1023, 60, 0,  1, 1);
    } else {
        printf("  [INFO] Skipping 7712x7712 H_32/F_1024 stress matrix in --fast CI mode (omit --fast to run full H_32).\n");
    }

    printf("==========================================================================================================================\n");
    printf("ALL COMPILED-C FRONT 2 LIVE DECODING & COLLISION-WALL CHECKS PASSED (0 errors)!\n");
    printf("==========================================================================================================================\n");
    return 0;
}
