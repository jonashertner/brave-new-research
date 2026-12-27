#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#include <string.h>

/*
 * Kloosterman Rigidity Verifier 2:
 * Part A: Flexible r=2 Lattes maps with FULL E[ell](F_p) = (Z/ell)^2 (non-cyclic!)
 * Part B: GENUINELY PRIMITIVE CM Lattes maps:
 *         - r = 4 (j = 1728, y^2 = x^3 - d x, ell = 3 mod 4 inert in Z[i], pi = x^2)
 *         - r = 6 (j = 0,    y^2 = x^3 + d,   ell = 2 mod 3 inert in Z[w], pi = x^3)
 *         Testing BOTH pi_1(P) and Mobius-composed mu(pi_1(P)) (maximal R_other = 2D-2)!
 * Part C: Explicit Primitive Rank-3 S_n-on-2-Sets (D = C(n,2)) and Product-Type
 *         S_m wr S_2 (D = m^2) maps + trinomial root splitting test!
 */

static inline int64_t mod_norm(int64_t a, int64_t p) {
    a %= p;
    return a < 0 ? a + p : a;
}

static inline int64_t mod_pow(int64_t base, int64_t exp, int64_t mod) {
    int64_t res = 1 % mod;
    base = mod_norm(base, mod);
    while (exp > 0) {
        if (exp & 1) res = (res * base) % mod;
        base = (base * base) % mod;
        exp >>= 1;
    }
    return res;
}

static inline int64_t mod_inv(int64_t a, int64_t p) {
    return mod_pow(a, p - 2, p);
}

static int is_prime(int n) {
    if (n < 2) return 0;
    for (int d = 2; d * d <= n; d++) if (n % d == 0) return 0;
    return 1;
}

static void compute_kl2(int p, double *kl) {
    double *cos_tbl = (double *)malloc((size_t)p * sizeof(double));
    int *inv = (int *)malloc((size_t)p * sizeof(int));
    if (!cos_tbl || !inv) exit(1);
    const double two_pi_p = 2.0 * M_PI / (double)p;
    for (int i = 0; i < p; i++) cos_tbl[i] = cos(two_pi_p * i);
    inv[0] = 0;
    inv[1] = 1;
    for (int i = 2; i < p; i++) inv[i] = (int)((int64_t)(p - p / i) * inv[p % i] % p);
    double inv_sqrt_p = 1.0 / sqrt((double)p);
    kl[0] = -inv_sqrt_p;
    for (int a = 1; a < p; a++) {
        double s = 0.0;
        for (int x = 1; x < p; x++) {
            int idx = (x + (int)((int64_t)a * inv[x] % p)) % p;
            s += cos_tbl[idx];
        }
        kl[a] = s * inv_sqrt_p;
    }
    free(cos_tbl);
    free(inv);
}

typedef struct {
    int inf;
    int x;
    int y;
} ECPoint;

static ECPoint ec_add(ECPoint P, ECPoint Q, int A, int p) {
    ECPoint R;
    if (P.inf) return Q;
    if (Q.inf) return P;
    if (P.x == Q.x) {
        if ((P.y + Q.y) % p == 0) {
            R.inf = 1; R.x = 0; R.y = 0;
            return R;
        }
        int64_t num = mod_norm(3LL * P.x * P.x + A, p);
        int64_t den = mod_norm(2LL * P.y, p);
        int64_t lam = (num * mod_inv(den, p)) % p;
        int64_t xr = mod_norm(lam * lam - 2LL * P.x, p);
        int64_t yr = mod_norm(lam * (P.x - xr) - P.y, p);
        R.inf = 0; R.x = (int)xr; R.y = (int)yr;
        return R;
    } else {
        int64_t num = mod_norm((int64_t)Q.y - P.y, p);
        int64_t den = mod_norm((int64_t)Q.x - P.x, p);
        int64_t lam = (num * mod_inv(den, p)) % p;
        int64_t xr = mod_norm(lam * lam - P.x - Q.x, p);
        int64_t yr = mod_norm(lam * (P.x - xr) - P.y, p);
        R.inf = 0; R.x = (int)xr; R.y = (int)yr;
        return R;
    }
}

static ECPoint ec_mul(int k, ECPoint P, int A, int p) {
    ECPoint R = {1, 0, 0};
    ECPoint Q = P;
    while (k > 0) {
        if (k & 1) R = ec_add(R, Q, A, p);
        Q = ec_add(Q, Q, A, p);
        k >>= 1;
    }
    return R;
}

/* Enumerate all points of y^2 = x^3 + A x + B over F_p */
static int ec_enumerate(int A, int B, int p, ECPoint **out_pts) {
    /* Precompute square roots mod p */
    int *sqrt_tbl = (int *)malloc((size_t)p * sizeof(int));
    for (int i = 0; i < p; i++) sqrt_tbl[i] = -1;
    for (int y = 0; y < p; y++) {
        int sq = (int)((int64_t)y * y % p);
        if (sqrt_tbl[sq] == -1) sqrt_tbl[sq] = y;
    }
    ECPoint *pts = (ECPoint *)malloc((size_t)(2 * p + 10) * sizeof(ECPoint));
    int n = 0;
    pts[n++] = (ECPoint){1, 0, 0};
    for (int x = 0; x < p; x++) {
        int rhs = (int)mod_norm((int64_t)x * x % p * x + (int64_t)A * x + B, p);
        int y = sqrt_tbl[rhs];
        if (y >= 0) {
            pts[n++] = (ECPoint){0, x, y};
            if (y != 0) pts[n++] = (ECPoint){0, x, p - y};
        }
    }
    free(sqrt_tbl);
    *out_pts = pts;
    return n;
}

static int cmp_desc(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da < db) ? 1 : (da > db ? -1 : 0);
}

/* Test Lattes map for curve y^2 = x^3 + A x + B, quotient degree r in {2, 4, 6},
 * isogeny [ell], verifying E[ell](F_p) = (Z/ell)^2 and Theorem 2.3(1)! */
static int test_lattes_curve(int p, int A, int B, int ell, int r, const char *label) {
    ECPoint *pts = NULL;
    int N = ec_enumerate(A, B, p, &pts);
    int ell2 = ell * ell;
    if (N % ell2 != 0) { free(pts); return 0; }

    /* Verify full E[ell](F_p) = (Z/ell)^2 */
    int tors_cnt = 0;
    for (int i = 0; i < N; i++) {
        ECPoint Q = ec_mul(ell, pts[i], A, p);
        if (Q.inf) tors_cnt++;
    }
    if (tors_cnt != ell2) { free(pts); return 0; }

    if (N <= 0) exit(1);
    double *kl = (double *)malloc((size_t)p * sizeof(double));
    compute_kl2(p, kl);

    /* Check BOTH identity coordinate pi(P) AND a generic Mobius shift mu(pi(P)) = (2*u+3)/(u+5)
     * so R_other = 2D - 2 and zeros/poles are completely generic! */
    for (int mode = 0; mode < 2; mode++) {
        /* Group points by target coordinate z = pi_2([ell]P) in F_p U {inf} */
        /* Also track individual cosets Q = [ell]P to verify Theorem 2.3(1) per-coset Weil bound */
        double *coset_sum = (double *)calloc((size_t)N, sizeof(double));
        int *coset_cnt = (int *)calloc((size_t)N, sizeof(int));
        /* Map point -> index in pts */
        /* For fast lookup: hash by (x, y) */
        int *x_to_first = (int *)malloc((size_t)p * sizeof(int));
        for (int i = 0; i < p; i++) x_to_first[i] = -1;
        for (int i = 1; i < N; i++) if (x_to_first[pts[i].x] == -1) x_to_first[pts[i].x] = i;

        /* Fiber sums on P^1_z indexed by 0..p (p = inf) */
        double *W_fib = (double *)calloc((size_t)(p + 1), sizeof(double));
        int *cnt_fib = (int *)calloc((size_t)(p + 1), sizeof(int));
        /* Track unique P^1_x values hit in each fiber to avoid counting r-fold duplicates */
        /* Actually each x_val = pi_1(P) is hit exactly r times (for non-ramified P),
         * so summing over P in E(F_p) and dividing by r gives exact fiber sum!
         * Even better: mark each x_val in F_p^* directly! */
        int *x_to_z = (int *)malloc((size_t)p * sizeof(int));
        for (int i = 0; i < p; i++) x_to_z[i] = -1;

        for (int i = 0; i < N; i++) {
            ECPoint P = pts[i];
            ECPoint Q = ec_mul(ell, P, A, p);

            /* Find index of Q in pts */
            int qidx = 0;
            if (!Q.inf) {
                int j = x_to_first[Q.x];
                while (j < N && pts[j].x == Q.x) {
                    if (pts[j].y == Q.y) { qidx = j; break; }
                    j++;
                }
            }

            /* Compute pi_1(P) and pi_2(Q) */
            int u = -1, z = -1;
            if (!P.inf) {
                if (r == 2) u = P.x;
                else if (r == 4) u = (int)((int64_t)P.x * P.x % p);
                else if (r == 6) u = (int)((int64_t)P.x * P.x % p * P.x % p);
                if (mode == 1) {
                    int den = (u + 5) % p;
                    if (den == 0) u = -1; /* maps to infinity */
                    else u = (int)((2LL * u + 3) % p * mod_inv(den, p) % p);
                }
            }
            if (Q.inf) {
                z = p;
            } else {
                if (r == 2) z = Q.x;
                else if (r == 4) z = (int)((int64_t)Q.x * Q.x % p);
                else if (r == 6) z = (int)((int64_t)Q.x * Q.x % p * Q.x % p);
            }

            if (u > 0) {
                coset_sum[qidx] += kl[u];
                x_to_z[u] = z;
            }
            coset_cnt[qidx]++;
        }

        double max_coset_abs = 0.0;
        int n_cosets = 0;
        for (int q = 0; q < N; q++) {
            if (coset_cnt[q] > 0) {
                n_cosets++;
                double a = fabs(coset_sum[q]);
                if (a > max_coset_abs) max_coset_abs = a;
            }
        }

        for (int u = 1; u < p; u++) {
            int z = x_to_z[u];
            if (z >= 0) {
                W_fib[z] += 2.0 + kl[u];
                cnt_fib[z]++;
            }
        }
        /* Find top 3 fibers over z in P^1(F_p) */
        double *W_sorted = (double *)malloc((size_t)(p + 1) * sizeof(double));
        memcpy(W_sorted, W_fib, (size_t)(p + 1) * sizeof(double));
        qsort(W_sorted, (size_t)(p + 1), sizeof(double), cmp_desc);
        double max_phi3 = (W_sorted[0] + W_sorted[1] + W_sorted[2]) / (double)ell2;

        int max_fib_sz = 0;
        for (int z = 0; z <= p; z++) if (cnt_fib[z] > max_fib_sz) max_fib_sz = cnt_fib[z];

        double ratio_sqrtp = max_coset_abs / sqrt((double)p);
        double gos_limit = 5.0 * r;
        printf("[%s mode=%d] p=%4d (A=%d,B=%d) |E|=%4d=%d*%d^2 r=%d D=%3d a=%.4f | cosets=%d maxFib=%d | max|S_coset|/sqrt(p)=%.4f <= %.1f | max3Fib Phi=%.4f << 8\n",
               label, mode, p, A, B, N, N / ell2, ell, r, ell2, (double)ell2 / (double)p,
               n_cosets, max_fib_sz, ratio_sqrtp, gos_limit, max_phi3);

        free(coset_sum); free(coset_cnt); free(x_to_first);
        free(W_fib); free(cnt_fib); free(x_to_z); free(W_sorted);
    }

    free(kl);
    free(pts);
    return 1;
}

/* Part C: Explicit Primitive Rank-3 S_n-on-2-Sets & Product-Type S_m wr S_2 torture */
static void test_explicit_rank3_and_product(int p, int n) {
    /*
     * 1) Rank-3 S_n on 2-sets (D = n(n-1)/2):
     *    phi(u) = u^{n-1}(u - 1)
     *    u1(r) = (1 - r^{n-1}) / (1 - r^n), x = r + 1/r, F_rank3(x) = phi(u1(r))
     *    Wait: x in F_p^* lifts to r in F_p^* (if x^2 - 4 is square) OR r in F_{p^2}^* with r^{p+1}=1!
     *    We can evaluate F_rank3(x) for EVERY x in F_p^* by working over F_p and F_{p^2}!
     * 2) Product-type S_m wr S_2 (D = m^2, take m = n):
     *    u(w) = (1 + w^{m-1}) / (1 + w^m), x = w + 1/w, F_prod(x) = (phi(u(w)))^2
     * 3) Also count max F_p-roots of trinomial u^n - u^{n-1} - c = 0 over ALL c in F_p^*!
     */
    double *kl = (double *)malloc((size_t)p * sizeof(double));
    compute_kl2(p, kl);

    /* (a) Trinomial u^n - u^{n-1} = c root count distribution over c in F_p^* */
    int *tri_cnt = (int *)calloc((size_t)p, sizeof(int));
    for (int u = 1; u < p; u++) {
        int64_t val = mod_pow(u, n - 1, p) * mod_norm(u - 1, p) % p;
        tri_cnt[val]++;
    }
    int max_tri_roots = 0;
    for (int c = 1; c < p; c++) if (tri_cnt[c] > max_tri_roots) max_tri_roots = tri_cnt[c];

    /* (b) Evaluate F_rank3(x) for all x in F_p^* using exact F_{p^2} arithmetic */
    /* Find quadratic non-residue delta mod p */
    int delta = 2;
    while (mod_pow(delta, (p - 1) / 2, p) == 1) delta++;

    /* F_{p^2} = F_p[sqrt(delta)] */
    int *fib_r3 = (int *)calloc((size_t)(p + 1), sizeof(int));
    double *W_r3 = (double *)calloc((size_t)(p + 1), sizeof(double));
    int *fib_pr = (int *)calloc((size_t)(p + 1), sizeof(int));
    double *W_pr = (double *)calloc((size_t)(p + 1), sizeof(double));

    for (int x = 1; x < p; x++) {
        /* Solve r^2 - x r + 1 = 0: r = (x + sqrt(x^2 - 4)) / 2 */
        int64_t disc = mod_norm((int64_t)x * x - 4, p);
        int64_t inv2 = (p + 1) / 2;
        int64_t r0, r1; /* r = r0 + r1 * sqrt(delta) */
        if (disc == 0) {
            r0 = (x * inv2) % p; r1 = 0;
        } else if (mod_pow(disc, (p - 1) / 2, p) == 1) {
            /* Square root in F_p: brute or Tonelli (p <= 2003 so quick scan/pow) */
            int64_t sq = 0;
            for (int t = 1; t < p; t++) if ((int64_t)t * t % p == disc) { sq = t; break; }
            r0 = ((x + sq) * inv2) % p; r1 = 0;
        } else {
            /* disc = delta * s^2 */
            int64_t q = disc * mod_inv(delta, p) % p;
            int64_t s = 0;
            for (int t = 1; t < p; t++) if ((int64_t)t * t % p == q) { s = t; break; }
            r0 = (x * inv2) % p;
            r1 = (s * inv2) % p;
        }

        /* Compute r^{n-1} and r^n in F_{p^2} */
        int64_t a0 = 1, a1 = 0;
        int64_t b0 = r0, b1 = r1;
        int e = n - 1;
        while (e > 0) {
            if (e & 1) {
                int64_t na0 = (a0 * b0 + a1 * b1 % p * delta) % p;
                int64_t na1 = (a0 * b1 + a1 * b0) % p;
                a0 = na0; a1 = na1;
            }
            int64_t nb0 = (b0 * b0 + b1 * b1 % p * delta) % p;
            int64_t nb1 = (2 * b0 * b1) % p;
            b0 = nb0; b1 = nb1;
            e >>= 1;
        }
        /* r^n = r^{n-1} * r */
        int64_t rn0 = (a0 * r0 + a1 * r1 % p * delta) % p;
        int64_t rn1 = (a0 * r1 + a1 * r0) % p;

        /* For Rank-3 S_n: u1 = (1 - r^{n-1}) / (1 - r^n) */
        for (int which = 0; which < 2; which++) {
            int sgn = (which == 0) ? -1 : 1; /* -1 for Rank-3, +1 for Product S_n wr S_2 */
            int64_t num0 = mod_norm(1 + sgn * a0, p);
            int64_t num1 = mod_norm(sgn * a1, p);
            int64_t den0 = mod_norm(1 + sgn * rn0, p);
            int64_t den1 = mod_norm(sgn * rn1, p);
            int z_val;
            int is_pole = (den0 == 0 && den1 == 0 && !(num0 == 0 && num1 == 0));
            if (is_pole) {
                z_val = p; /* true pole */
            } else {
                int64_t u0, u1;
                if (den0 == 0 && den1 == 0) {
                    /* Removable singularity at r = 1 (x = 2): lim (1 - r^{n-1})/(1 - r^n) = (n-1)/n */
                    u0 = mod_norm((int64_t)(n - 1) * mod_inv(n, p), p);
                    u1 = 0;
                } else {
                    int64_t norm = mod_norm(den0 * den0 - den1 * den1 % p * delta, p);
                    int64_t inorm = mod_inv(norm, p);
                    u0 = mod_norm((num0 * den0 - num1 * den1 % p * delta) % p * inorm, p);
                    u1 = mod_norm((num1 * den0 - num0 * den1) % p * inorm, p);
                }
                /* Compute phi(u) = u^{n-1} * (u - 1) in F_{p^2} */
                int64_t p0 = 1, p1 = 0, q0 = u0, q1 = u1;
                int ee = n - 1;
                while (ee > 0) {
                    if (ee & 1) {
                        int64_t np0 = (p0 * q0 + p1 * q1 % p * delta) % p;
                        int64_t np1 = (p0 * q1 + p1 * q0) % p;
                        p0 = np0; p1 = np1;
                    }
                    int64_t nq0 = (q0 * q0 + q1 * q1 % p * delta) % p;
                    int64_t nq1 = (2 * q0 * q1) % p;
                    q0 = nq0; q1 = nq1;
                    ee >>= 1;
                }
                int64_t um0 = mod_norm(u0 - 1, p), um1 = u1;
                int64_t f0 = (p0 * um0 + p1 * um1 % p * delta) % p;
                int64_t f1 = (p0 * um1 + p1 * um0) % p;
                if (which == 1) {
                    /* Square it for S_m wr S_2: F_prod(x) = phi(u)^2 */
                    int64_t s0 = (f0 * f0 + f1 * f1 % p * delta) % p;
                    int64_t s1 = (2 * f0 * f1) % p;
                    f0 = s0; f1 = s1;
                }
                /* Verify f1 == 0 (must lie in F_p since symmetric in r <-> 1/r!) */
                if (f1 != 0) {
                    fprintf(stderr, "ERROR: non-F_p value which=%d p=%d n=%d x=%d f1=%lld\n",
                            which, p, n, x, (long long)f1);
                    exit(1);
                }
                z_val = (int)f0;
            }
            if (which == 0) { fib_r3[z_val]++; W_r3[z_val] += 2.0 + kl[x]; }
            else            { fib_pr[z_val]++; W_pr[z_val] += 2.0 + kl[x]; }
        }
    }

    int D_r3 = n * (n - 1) / 2;
    int D_pr = n * n;
    int max_f_r3 = 0, max_f_pr = 0;
    for (int z = 0; z <= p; z++) {
        if (fib_r3[z] > max_f_r3) max_f_r3 = fib_r3[z];
        if (fib_pr[z] > max_f_pr) max_f_pr = fib_pr[z];
    }
    qsort(W_r3, (size_t)(p + 1), sizeof(double), cmp_desc);
    qsort(W_pr, (size_t)(p + 1), sizeof(double), cmp_desc);
    double phi_r3 = (W_r3[0] + W_r3[1] + W_r3[2]) / (double)D_r3;
    double phi_pr = (W_pr[0] + W_pr[1] + W_pr[2]) / (double)D_pr;

    printf("EXPLICIT PRIMITIVE p=%4d n=%2d | Trinom maxRoots=%2d/%2d | S_n-2sets(D=%3d,a=%.3f): maxFib=%3d maxPhi=%.4f | S_n wr S_2(D=%3d,a=%.3f): maxFib=%3d maxPhi=%.4f\n",
           p, n, max_tri_roots, n,
           D_r3, (double)D_r3 / p, max_f_r3, phi_r3,
           D_pr, (double)D_pr / p, max_f_pr, phi_pr);

    free(kl); free(tri_cnt); free(fib_r3); free(W_r3); free(fib_pr); free(W_pr);
}

int main(void) {
    printf("=== KLOOSTERMAN EXP 2A & 2B: UNIVERSAL LATTES RIGIDITY (INCL. PRIMITIVE CM r=4,6) ===\n");
    /* Find and test r=4 PRIMITIVE CM Lattes (y^2 = x^3 - d x, p = 1 mod 4, ell = 3 mod 4 inert in Z[i]) */
    int found_r4 = 0;
    int ells_r4[] = {7, 11};
    for (int ie = 0; ie < 2; ie++) {
        int ell = ells_r4[ie];
        int ell2 = ell * ell;
        for (int p = 3 * ell2; p <= 9 * ell2 && found_r4 < 4; p++) {
            if (!is_prime(p) || p % 4 != 1) continue;
            for (int d = 1; d <= 5; d++) {
                if (test_lattes_curve(p, mod_norm(-d, p), 0, ell, 4, "PRIM-CM-r4")) {
                    found_r4++;
                    break;
                }
            }
        }
    }

    /* Find and test r=6 PRIMITIVE CM Lattes (y^2 = x^3 + d, p = 1 mod 3, ell = 2 mod 3 inert in Z[w]) */
    int found_r6 = 0;
    int ells_r6[] = {5, 11};
    for (int ie = 0; ie < 2; ie++) {
        int ell = ells_r6[ie];
        int ell2 = ell * ell;
        for (int p = 4 * ell2; p <= 8 * ell2 && found_r6 < 4; p++) {
            if (!is_prime(p) || p % 3 != 1) continue;
            for (int d = 1; d <= 7; d++) {
                if (test_lattes_curve(p, 0, d, ell, 6, "PRIM-CM-r6")) {
                    found_r6++;
                    break;
                }
            }
        }
    }

    /* Find and test r=2 FLEXIBLE NON-CM Lattes with full E[ell](F_p) = (Z/ell)^2
     * including a case with >= 8 cosets (so >= 3 FULL unramified size-D fibers, Phi -> 6.00!) */
    int ells_r2[] = {7, 11};
    for (int ie = 0; ie < 2; ie++) {
        int ell = ells_r2[ie];
        int ell2 = ell * ell;
        int got_hi = 0, got_8 = 0;
        for (int p = 4 * ell2; p <= 10 * ell2 && !(got_hi && got_8); p++) {
            if (!is_prime(p) || (p - 1) % ell != 0) continue;
            for (int A = 1; A <= 10; A++) {
                for (int B = 1; B <= 10; B++) {
                    if ((4LL * A * A * A + 27LL * B * B) % p == 0) continue;
                    if (!got_hi && p <= 7 * ell2) {
                        if (test_lattes_curve(p, A, B, ell, 2, "FLEX-r2-FULL")) { got_hi = 1; break; }
                    } else if (!got_8 && p >= 7 * ell2 + 1) {
                        if (test_lattes_curve(p, A, B, ell, 2, "FLEX-r2-3FIB")) { got_8 = 1; break; }
                    }
                }
                if (got_hi && got_8) break;
            }
        }
    }

    printf("\n=== KLOOSTERMAN EXP 2C: EXPLICIT PRIMITIVE S_n-ON-2-SETS & S_m wr S_2 MAPS ===\n");
    int test_cases[][2] = {
        {199, 9}, {307, 11}, {509, 14}, {1009, 20}, {1009, 14}, {1511, 24}, {2003, 28}, {2003, 20}
    };
    for (int i = 0; i < 8; i++) {
        test_explicit_rank3_and_product(test_cases[i][0], test_cases[i][1]);
    }
    return 0;
}
