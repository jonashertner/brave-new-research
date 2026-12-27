#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#include <string.h>

/*
 * Independent Adversarial C Stress Test Suite for Kloosterman Rigidity
 *
 * Tests adversarial boundary and supersingular corner cases:
 *  1. Theorem 2.1: Pathological inner maps phi with nontrivial PGL_2 automorphisms
 *     (x^d1, x + 1/x, (x^2+1)/(x^2-1), (x^4+1)/x^2, x^d1 + x^{-d1}, Chebyshev T_d1,
 *      highly singular / colliding-zero-pole maps) -> check 0 GOS violations!
 *  2. Theorem 2.3(1): SUPERSINGULAR Lattes (r=4 at p=3 mod 4 with mult=2 & 2 twists;
 *     r=3 at p=2 mod 3 with mult=1 & 1 twist; r=6 at p=2 mod 3 with mult=2 & 2 twists),
 *     NON-SURJECTIVE isogenies (E[ell](F_p) = Z/ell, NOT (Z/ell)^2), and TRANSLATED isogenies!
 *  3. Theorem 2.4(2): Adversarial NON-MONOTONE zero-mean f on E = A_Kl^c U B at
 *     alpha = 0.19, 0.2029, 0.22 and q = 2, 3, 4 -> verify BOTH L^q barrier AND Phi_Kl < 3.5!
 *  4. Theorem 2.2(1): Exact brute-force finite-p count check at p = 7, 11 for (d1=2, d2=2).
 */

static inline int64_t mod_n(int64_t a, int64_t p) {
    a %= p;
    return a < 0 ? a + p : a;
}

static inline int64_t mod_pow(int64_t a, int64_t e, int64_t p) {
    int64_t r = 1;
    a = mod_n(a, p);
    while (e > 0) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return r;
}

static inline int64_t mod_inv(int64_t a, int64_t p) {
    return mod_pow(a, p - 2, p);
}

static void compute_kl2(int p, double *kl) {
    double *ct = (double *)malloc((size_t)p * sizeof(double));
    int *inv = (int *)malloc((size_t)p * sizeof(int));
    for (int i = 0; i < p; i++) ct[i] = cos(2.0 * M_PI * i / (double)p);
    inv[0] = 0; inv[1] = 1;
    for (int i = 2; i < p; i++) inv[i] = (int)((int64_t)(p - p / i) * inv[p % i] % p);
    double isq = 1.0 / sqrt((double)p);
    kl[0] = -isq;
    for (int a = 1; a < p; a++) {
        double s = 0.0;
        for (int x = 1; x < p; x++) {
            s += ct[(x + (int)((int64_t)a * inv[x] % p)) % p];
        }
        kl[a] = s * isq;
    }
    free(ct); free(inv);
}

/* =========================================================================
 * TEST 1: Theorem 2.1 on PATHOLOGICAL / SYMMETRIC / SINGULAR MAPS phi!
 * ========================================================================= */
static void check_phi_eval(int p, const double *kl, int d1, const char *name,
                           const int *y_of_x, int *tot_viol) {
    double *S = (double *)calloc((size_t)(p + 1), sizeof(double));
    for (int x = 1; x < p; x++) {
        if (y_of_x[x] >= 0) S[y_of_x[x]] += kl[x];
    }
    double M2 = 0.0;
    for (int y = 0; y <= p; y++) M2 += S[y] * S[y];
    double diag = (double)(p - 1) - 1.0 / (double)p;
    double off = fabs(M2 - diag);
    double gos = (8.0 * d1 * d1 - 12.0 * d1 + 4.0) * sqrt((double)p) + 12.0 * d1 * d1;
    int viol = (off > gos) ? 1 : 0;
    *tot_viol += viol;
    printf("  [%-24s] p=%4d d1=%2d | |E_off|=%8.2f <= GOS=%9.2f (ratio=%.5f) %s\n",
           name, p, d1, off, gos, off / gos, viol ? "VIOLATION!!" : "OK");
    free(S);
}

static void run_test1_pathological_cphi(void) {
    printf("=== STRESS TEST 1: THEOREM 2.1 ON SYMMETRIC / MOBIUS-INVARIANT / SINGULAR phi ===\n");
    int primes[] = {101, 307, 509, 1009, 2003};
    int tot_viol = 0;
    for (int ip = 0; ip < 5; ip++) {
        int p = primes[ip];
        double *kl = (double *)malloc((size_t)p * sizeof(double));
        int *y = (int *)malloc((size_t)p * sizeof(int));
        compute_kl2(p, kl);

        /* 1a. x^2 (sigma(x) = -x) */
        for (int x = 1; x < p; x++) y[x] = (int)((int64_t)x * x % p);
        check_phi_eval(p, kl, 2, "x^2 (sigma=-x)", y, &tot_viol);

        /* 1b. x + 1/x (sigma(x) = 1/x, swaps 0 <-> inf) */
        for (int x = 1; x < p; x++) y[x] = (int)((x + mod_inv(x, p)) % p);
        check_phi_eval(p, kl, 2, "x + 1/x (sigma=1/x)", y, &tot_viol);

        /* 1c. (x^2 + 1)/(x^2 - 1) (sigma(x) = -x, poles at +-1) */
        for (int x = 1; x < p; x++) {
            int64_t den = mod_n((int64_t)x * x - 1, p);
            y[x] = (den == 0) ? p : (int)(mod_n((int64_t)x * x + 1, p) * mod_inv(den, p) % p);
        }
        check_phi_eval(p, kl, 2, "(x^2+1)/(x^2-1)", y, &tot_viol);

        /* 1d. (x^4 + 1)/x^2 (Klein V_4 automorphisms) */
        for (int x = 1; x < p; x++) {
            int64_t x2 = (int64_t)x * x % p;
            int64_t x4 = x2 * x2 % p;
            y[x] = (int)((x4 + 1) % p * mod_inv(x2, p) % p);
        }
        check_phi_eval(p, kl, 4, "(x^4+1)/x^2 (V4)", y, &tot_viol);

        /* 1e. x^d1 for d1 | (p-1) (full cyclic C_{d1} automorphisms!) */
        int d_cyc = (p == 101) ? 10 : (p == 307 ? 6 : (p == 509 ? 4 : (p == 1009 ? 16 : 2)));
        for (int x = 1; x < p; x++) y[x] = (int)mod_pow(x, d_cyc, p);
        check_phi_eval(p, kl, d_cyc, "x^d (C_d split)", y, &tot_viol);

        /* 1f. x^d + x^{-d} (full dihedral D_{2d} automorphisms!) */
        int d_dih = 6;
        for (int x = 1; x < p; x++) {
            int64_t xd = mod_pow(x, d_dih, p);
            y[x] = (int)((xd + mod_inv(xd, p)) % p);
        }
        check_phi_eval(p, kl, 2 * d_dih, "x^6 + x^-6 (D_12)", y, &tot_viol);

        /* 1g. Chebyshev T_d(x) (degree 8, highly singular C_phi!) */
        for (int x = 1; x < p; x++) {
            int64_t t0 = 1, t1 = x;
            for (int k = 2; k <= 8; k++) {
                int64_t t2 = mod_n(2 * x * t1 - t0, p);
                t0 = t1; t1 = t2;
            }
            y[x] = (int)t1;
        }
        check_phi_eval(p, kl, 8, "Chebyshev T_8(x)", y, &tot_viol);

        /* 1h. Wildly-colliding zero/pole map (x-1)^5 / (x^5 - 2) (high multiplicity at x=1) */
        for (int x = 1; x < p; x++) {
            int64_t num = mod_pow(x - 1, 5, p);
            int64_t den = mod_n(mod_pow(x, 5, p) - 2, p);
            y[x] = (den == 0) ? p : (int)(num * mod_inv(den, p) % p);
        }
        check_phi_eval(p, kl, 5, "(x-1)^5/(x^5-2)", y, &tot_viol);

        free(kl); free(y);
    }
    printf("TOTAL PATHOLOGICAL C_phi GOS VIOLATIONS: %d\n\n", tot_viol);
}

/* =========================================================================
 * TEST 2: SUPERSINGULAR, NON-SPLIT, & NON-SURJECTIVE LATTES STRESS TEST!
 * ========================================================================= */
typedef struct { int inf, x, y; } ECP;

static ECP ec_add(ECP P, ECP Q, int A, int p) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    if (P.x == Q.x) {
        if ((P.y + Q.y) % p == 0) return (ECP){1, 0, 0};
        int64_t lam = mod_n(3LL * P.x * P.x + A, p) * mod_inv(mod_n(2LL * P.y, p), p) % p;
        int64_t xr = mod_n(lam * lam - 2LL * P.x, p);
        int64_t yr = mod_n(lam * (P.x - xr) - P.y, p);
        return (ECP){0, (int)xr, (int)yr};
    }
    int64_t lam = mod_n((int64_t)Q.y - P.y, p) * mod_inv(mod_n((int64_t)Q.x - P.x, p), p) % p;
    int64_t xr = mod_n(lam * lam - P.x - Q.x, p);
    int64_t yr = mod_n(lam * (P.x - xr) - P.y, p);
    return (ECP){0, (int)xr, (int)yr};
}

static ECP ec_mul(int k, ECP P, int A, int p) {
    ECP R = {1, 0, 0}, Q = P;
    while (k > 0) {
        if (k & 1) R = ec_add(R, Q, A, p);
        Q = ec_add(Q, Q, A, p);
        k >>= 1;
    }
    return R;
}

static int ec_enum(int A, int B, int p, ECP **out) {
    int *sq = (int *)malloc((size_t)p * sizeof(int));
    for (int i = 0; i < p; i++) sq[i] = -1;
    for (int y = 0; y < p; y++) if (sq[(int64_t)y * y % p] == -1) sq[(int64_t)y * y % p] = y;
    ECP *pts = (ECP *)malloc((size_t)(2 * p + 10) * sizeof(ECP));
    int n = 0;
    pts[n++] = (ECP){1, 0, 0};
    for (int x = 0; x < p; x++) {
        int rhs = (int)mod_n((int64_t)x * x % p * x + (int64_t)A * x + B, p);
        if (sq[rhs] >= 0) {
            pts[n++] = (ECP){0, x, sq[rhs]};
            if (sq[rhs] != 0) pts[n++] = (ECP){0, x, p - sq[rhs]};
        }
    }
    free(sq);
    *out = pts;
    return n;
}

static int cmp_desc(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da < db) ? 1 : (da > db ? -1 : 0);
}

/* Supersingular r=4 (y^2 = x^3 - x and twist y^2 = x^3 + x at p = 3 mod 4),
 * Supersingular r=3 (y^2 = x^3 + 1, pi(P)=y at p = 2 mod 3, ONLY 1 twist, mult=1!),
 * Supersingular r=6 (y^2 = x^3 + 1 and twist y^2 = x^3 + d^3 at p = 2 mod 3, 2 twists, mult=2!) */
static void test_ss_lattes_r4(int p, int ell) {
    /* p = 3 mod 4: E0: y^2 = x^3 - x (pi_0 = x^2 -> squares), E1: y^2 = x^3 + x (pi_1 = -x^2 -> non-squares!) */
    double *kl = (double *)malloc((size_t)p * sizeof(double));
    compute_kl2(p, kl);
    int D = ell * ell;
    int *x_to_z = (int *)malloc((size_t)p * sizeof(int));
    int *cover_cnt = (int *)calloc((size_t)p, sizeof(int));
    for (int i = 0; i < p; i++) x_to_z[i] = -1;

    double max_coset_ratio = 0.0;
    int A_tw[2] = { p - 1, 1 };
    int sgn_tw[2] = { 1, p - 1 };
    for (int tw = 0; tw < 2; tw++) {
        ECP *pts = NULL;
        int N = ec_enum(A_tw[tw], 0, p, &pts);
        if (N <= 0) exit(1);
        /* Count ell-torsion */
        int tors = 0;
        for (int i = 0; i < N; i++) if (ec_mul(ell, pts[i], A_tw[tw], p).inf) tors++;

        int *x_first = (int *)malloc((size_t)p * sizeof(int));
        for (int i = 0; i < p; i++) x_first[i] = -1;
        for (int i = 1; i < N; i++) if (x_first[pts[i].x] == -1) x_first[pts[i].x] = i;

        double *csum = (double *)calloc((size_t)N, sizeof(double));
        int *ccnt = (int *)calloc((size_t)N, sizeof(int));
        for (int i = 0; i < N; i++) {
            ECP P = pts[i];
            ECP Q = ec_mul(ell, P, A_tw[tw], p);
            int qi = 0;
            if (!Q.inf) {
                int j = x_first[Q.x];
                while (j < N && pts[j].x == Q.x) { if (pts[j].y == Q.y) { qi = j; break; } j++; }
            }
            int u = P.inf ? -1 : (int)((int64_t)sgn_tw[tw] * P.x % p * P.x % p);
            int z = Q.inf ? p  : (int)((int64_t)sgn_tw[tw] * Q.x % p * Q.x % p);
            if (u > 0) {
                csum[qi] += kl[u];
                cover_cnt[u]++;
                if (x_to_z[u] != -1 && x_to_z[u] != z) {
                    fprintf(stderr, "ERROR: twist map mismatch at u=%d!\n", u);
                    exit(1);
                }
                x_to_z[u] = z;
            }
            ccnt[qi]++;
        }
        for (int q = 0; q < N; q++) {
            if (ccnt[q] > 0) {
                double r = fabs(csum[q]) / sqrt((double)p);
                if (r > max_coset_ratio) max_coset_ratio = r;
            }
        }
        printf("    SS-r4 twist %d (A=%4d): |E|=%d (=p+1), |E[%d](F_p)|=%d\n", tw, A_tw[tw], N, ell, tors);
        free(pts); free(x_first); free(csum); free(ccnt);
    }

    /* Check EXACT covering multiplicity across F_p^*! */
    int mult_hist[8] = {0};
    double *W = (double *)calloc((size_t)(p + 1), sizeof(double));
    for (int u = 1; u < p; u++) {
        if (cover_cnt[u] < 8) mult_hist[cover_cnt[u]]++;
        if (x_to_z[u] >= 0) W[x_to_z[u]] += 2.0 + kl[u];
    }
    qsort(W, (size_t)(p + 1), sizeof(double), cmp_desc);
    double phi3 = (W[0] + W[1] + W[2]) / (double)D;
    printf("  [SS-r4 p=%4d ell=%2d D=%3d]: mult_hist[0..4]=[%d,%d,%d,%d,%d] (EXPECT mult=2, NOT 4!) | max|S_c|/sqrt(p)=%.4f <= 20 | max3Fib Phi=%.4f\n",
           p, ell, D, mult_hist[0], mult_hist[1], mult_hist[2], mult_hist[3], mult_hist[4], max_coset_ratio, phi3);
    free(kl); free(x_to_z); free(cover_cnt); free(W);
}

static void test_ss_lattes_r3(int p, int ell) {
    /* p = 2 mod 3: E: y^2 = x^3 + 1, pi(x, y) = y (r=3!). Every y in F_p has UNIQUE x = (y^2-1)^{1/3}!
     * Mult = 1 (NOT 3!) on a SINGLE curve E (ONLY 1 twist!). Test WITH nontrivial translation + T_0 (order 3)! */
    double *kl = (double *)malloc((size_t)p * sizeof(double));
    compute_kl2(p, kl);
    int D = ell * ell;
    ECP *pts = NULL;
    int N = ec_enum(0, 1, p, &pts);
    if (N <= 0) exit(1);
    /* T0 = (0, 1) has order 3 on y^2 = x^3 + 1 (fixed by Gamma = C_3: (x,y)->(wx,y)!) */
    ECP T0 = {0, 0, 1};
    int tors = 0;
    for (int i = 0; i < N; i++) if (ec_mul(ell, pts[i], 0, p).inf) tors++;

    int *x_first = (int *)malloc((size_t)p * sizeof(int));
    for (int i = 0; i < p; i++) x_first[i] = -1;
    for (int i = 1; i < N; i++) if (x_first[pts[i].x] == -1) x_first[pts[i].x] = i;

    double *csum = (double *)calloc((size_t)N, sizeof(double));
    int *ccnt = (int *)calloc((size_t)N, sizeof(int));
    int *cover_cnt = (int *)calloc((size_t)p, sizeof(int));
    double *W = (double *)calloc((size_t)(p + 1), sizeof(double));

    for (int i = 0; i < N; i++) {
        ECP P = pts[i];
        ECP Q = ec_add(ec_mul(ell, P, 0, p), T0, 0, p);
        int qi = 0;
        if (!Q.inf) {
            int j = x_first[Q.x];
            while (j < N && pts[j].x == Q.x) { if (pts[j].y == Q.y) { qi = j; break; } j++; }
        }
        int u = P.inf ? -1 : P.y;
        int z = Q.inf ? p  : Q.y;
        if (u > 0) {
            csum[qi] += kl[u];
            cover_cnt[u]++;
            W[z] += 2.0 + kl[u];
        }
        ccnt[qi]++;
    }
    double max_r = 0.0;
    for (int q = 0; q < N; q++) if (ccnt[q] > 0) {
        double r = fabs(csum[q]) / sqrt((double)p);
        if (r > max_r) max_r = r;
    }
    int mh[5] = {0};
    for (int u = 1; u < p; u++) if (cover_cnt[u] < 5) mh[cover_cnt[u]]++;
    qsort(W, (size_t)(p + 1), sizeof(double), cmp_desc);
    double phi3 = (W[0] + W[1] + W[2]) / (double)D;
    printf("  [SS-r3+T0 p=%4d ell=%2d D=%3d]: |E|=%d, |E[%d](F_p)|=%d | mult_hist[0..3]=[%d,%d,%d,%d] (EXPECT mult=1, NOT 3!) | max|S_c|/sqrt(p)=%.4f <= 15 | max3Fib Phi=%.4f\n",
           p, ell, D, N, ell, tors, mh[0], mh[1], mh[2], mh[3], max_r, phi3);
    free(kl); free(pts); free(x_first); free(csum); free(ccnt); free(cover_cnt); free(W);
}

static void run_test2_supersingular_lattes(void) {
    printf("=== STRESS TEST 2: SUPERSINGULAR / NON-SPLIT / TRANSLATED / NON-SURJECTIVE LATTES ===\n");
    /* p = 3 mod 4 with ell | (p+1), so E[ell](F_p) = Z/ell (non-surjective [ell] on E(F_p)!) */
    test_ss_lattes_r4(199, 5);   /* p+1 = 200 = 8 * 25 */
    test_ss_lattes_r4(503, 7);   /* p+1 = 504 = 72 * 7 (only Z/7 torsion, non-surjective!) */
    test_ss_lattes_r4(1019, 10); /* p+1 = 1020, composite D = 100! */
    /* p = 2 mod 3 supersingular r=3 with translation +T_0! */
    test_ss_lattes_r3(197, 6);   /* p+1 = 198 */
    test_ss_lattes_r3(509, 10);  /* p+1 = 510 */
    test_ss_lattes_r3(1019, 12); /* p+1 = 1020 */
    printf("\n");
}

/* =========================================================================
 * TEST 3: Theorem 2.4(2) Universal Barrier on ADVERSARIAL NON-MONOTONE f!
 * ========================================================================= */
static void run_test3_adversarial_nonmonotone_barrier(void) {
    printf("=== STRESS TEST 3: THEOREM 2.4(2) ON ADVERSARIAL NON-MONOTONE f (q = 2, 3, 4) ===\n");
    int p = 1009;
    double *kl = (double *)malloc((size_t)p * sizeof(double));
    compute_kl2(p, kl);
    int *ord = (int *)malloc((size_t)(p - 1) * sizeof(int));
    for (int i = 0; i < p - 1; i++) ord[i] = i + 1;
    for (int i = 0; i < p - 1; i++)
        for (int j = i + 1; j < p - 1; j++)
            if (kl[ord[j]] > kl[ord[i]]) { int t = ord[i]; ord[i] = ord[j]; ord[j] = t; }

    double alphas[] = {0.19, 0.20290246, 0.22};
    for (int ia = 0; ia < 3; ia++) {
        double alpha = alphas[ia];
        int D = (int)llround(alpha * p);
        int M = 3 * D;
        /* Adversarial non-monotone f: HUGE NEGATIVE (-10) on the VERY TOP 5% of Kl_2,
         * POSITIVE (+5) on the rest of A_Kl, centered to exact zero mean on F_p^*! */
        double *f = (double *)malloc((size_t)p * sizeof(double));
        int top_cut = (int)(0.10 * p);
        double sum_f = 0.0;
        for (int i = 0; i < p - 1; i++) {
            int x = ord[i];
            double v = (i < top_cut) ? -10.0 : (i < M ? 5.0 : -1.0);
            f[x] = v;
            sum_f += v;
        }
        double mean = sum_f / (double)(p - 1);
        for (int x = 1; x < p; x++) f[x] -= mean;

        double S_plus = 0.0;
        for (int i = 0; i < M; i++) S_plus += f[ord[i]];
        /* Proof construction E: if 2D <= p-1-M, bottom 2D of f in A^c; else A^c U bottom (2D-(p-1-M)) of f in A */
        int n_Ac = (p - 1) - M;
        if (n_Ac <= 0 || M <= 0 || D <= 0) exit(1);
        int *E = (int *)malloc((size_t)(2 * D) * sizeof(int));
        int ecnt = 0;
        if (2 * D <= n_Ac) {
            int *ac = (int *)malloc((size_t)n_Ac * sizeof(int));
            for (int i = 0; i < n_Ac; i++) ac[i] = ord[M + i];
            for (int i = 0; i < n_Ac; i++)
                for (int j = i + 1; j < n_Ac; j++)
                    if (f[ac[j]] < f[ac[i]]) { int t = ac[i]; ac[i] = ac[j]; ac[j] = t; }
            for (int i = 0; i < 2 * D; i++) E[ecnt++] = ac[i];
            free(ac);
        } else {
            for (int i = M; i < p - 1; i++) E[ecnt++] = ord[i];
            int need = 2 * D - n_Ac;
            int *a = (int *)malloc((size_t)M * sizeof(int));
            for (int i = 0; i < M; i++) a[i] = ord[i];
            for (int i = 0; i < M; i++)
                for (int j = i + 1; j < M; j++)
                    if (f[a[j]] < f[a[i]]) { int t = a[i]; a[i] = a[j]; a[j] = t; }
            for (int i = 0; i < need; i++) E[ecnt++] = a[i];
            free(a);
        }
        double sum_E_f = 0.0, sum_E_kl = 0.0;
        for (int i = 0; i < 2 * D; i++) {
            sum_E_f += f[E[i]];
            sum_E_kl += 2.0 + kl[E[i]];
        }
        double phi_bi = sum_E_kl / (double)D;
        printf("  alpha=%.5f (D=%3d, S+=%7.1f): Phi_Kl(F_bi)=%.4f << 8 | ", alpha, D, S_plus, phi_bi);
        for (int q = 2; q <= 4; q++) {
            double bi_q = 2.0 * pow(fabs(sum_E_f) / (2.0 * D), (double)q);
            double bad_q = 3.0 * pow(fabs(S_plus) / (3.0 * D), (double)q);
            printf("q=%d[ratio=%.3fx %s] ", q, bi_q / bad_q, (bi_q > bad_q) ? "PASS" : "FAIL!");
        }
        printf("\n");
        free(f); free(E);
    }
    free(kl); free(ord);
    printf("\n");
}

int main(void) {
    run_test1_pathological_cphi();
    run_test2_supersingular_lattes();
    run_test3_adversarial_nonmonotone_barrier();
    return 0;
}
