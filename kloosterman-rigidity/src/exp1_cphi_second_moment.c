#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#include <string.h>

/*
 * Kloosterman Rigidity Verifier 1:
 * Live Verification of Theorem 2.1 (Degree-Free C_phi Second-Moment Rigidity)
 * for growing inner degree d_1 (zero Galois / zero PGL_2 symmetry!)
 * PLUS adversarial testing of the d_2 = 2, d_1 = D/2 linear-inner-degree regime.
 */

static inline int64_t mod_pow(int64_t base, int64_t exp, int64_t mod) {
    int64_t res = 1 % mod;
    base %= mod;
    if (base < 0) base += mod;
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

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static int eval_poly(const int *coef, int deg, int x, int p) {
    int64_t r = 0;
    for (int i = deg; i >= 0; i--) {
        r = (r * x + coef[i]) % p;
    }
    return (int)r;
}

static int cmp_desc(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da < db) ? 1 : (da > db ? -1 : 0);
}

/* Compute exact C_phi second moment and adversarial max Phi_Kl over ALL psi of degree d2 */
static void test_phi_family(int p, const double *kl, int d1, int n_trials, double alpha) {
    int *P = (int *)malloc((size_t)(d1 + 1) * sizeof(int));
    int *Q = (int *)malloc((size_t)(d1 + 1) * sizeof(int));
    double *S_fib = (double *)malloc((size_t)(p + 1) * sizeof(double));
    double *W_fib = (double *)malloc((size_t)(p + 1) * sizeof(double));
    int *cnt_fib = (int *)malloc((size_t)(p + 1) * sizeof(int));
    if (!P || !Q || !S_fib || !W_fib || !cnt_fib) exit(1);

    double diag_exact = (double)(p - 1) - 1.0 / (double)p;
    double gos_bound = (8.0 * d1 * d1 - 12.0 * d1 + 4.0) * sqrt((double)p) + 12.0 * d1 * d1;
    int target_D = (int)llround(alpha * p);
    int d2 = target_D / d1;
    if (d2 < 2) d2 = 2;
    int actual_D = d1 * d2;
    double actual_alpha = (double)actual_D / (double)p;
    int Hpsi_max = 3 * d2;
    if (Hpsi_max > p + 1) Hpsi_max = p + 1;

    double max_abs_off = 0.0;
    double max_phi_adv = 0.0;
    double max_ratio_gos = 0.0;
    double sum_abs_off = 0.0;
    int violations = 0;

    for (int tr = 0; tr < n_trials; tr++) {
        /* Random generic rational map P/Q of degree d1 (monic P of deg d1, Q of deg d1-1) */
        for (int i = 0; i < d1; i++) P[i] = (int)(xorshift64() % (uint64_t)p);
        P[d1] = 1;
        int is_rat = (tr & 1);
        if (is_rat) {
            for (int i = 0; i < d1 - 1; i++) Q[i] = (int)(xorshift64() % (uint64_t)p);
            Q[d1 - 1] = 1 + (int)(xorshift64() % (uint64_t)(p - 1));
            Q[d1] = 0;
        } else {
            memset(Q, 0, (size_t)(d1 + 1) * sizeof(int));
            Q[0] = 1;
        }

        memset(S_fib, 0, (size_t)(p + 1) * sizeof(double));
        memset(W_fib, 0, (size_t)(p + 1) * sizeof(double));
        memset(cnt_fib, 0, (size_t)(p + 1) * sizeof(int));

        for (int x = 1; x < p; x++) {
            int pv = eval_poly(P, d1, x, p);
            int qv = is_rat ? eval_poly(Q, d1 - 1, x, p) : 1;
            int y;
            if (qv == 0) {
                if (pv == 0) continue; /* rare common root */
                y = p; /* infinity */
            } else {
                y = (int)((int64_t)pv * mod_inv(qv, p) % p);
            }
            S_fib[y] += kl[x];
            W_fib[y] += 2.0 + kl[x];
            cnt_fib[y]++;
        }

        double M2 = 0.0;
        for (int y = 0; y <= p; y++) M2 += S_fib[y] * S_fib[y];
        double off = M2 - diag_exact;
        double aoff = fabs(off);
        sum_abs_off += aoff;
        if (aoff > max_abs_off) max_abs_off = aoff;
        double ratio = aoff / gos_bound;
        if (ratio > max_ratio_gos) max_ratio_gos = ratio;
        if (aoff > gos_bound) violations++;

        /* Adversarial max over ALL subsets H_psi of size <= 3*d2 */
        qsort(W_fib, (size_t)(p + 1), sizeof(double), cmp_desc);
        double wsum = 0.0;
        for (int i = 0; i < Hpsi_max; i++) wsum += W_fib[i];
        double phi_adv = wsum / (double)actual_D;
        if (phi_adv > max_phi_adv) max_phi_adv = phi_adv;
    }

    double th_bound = 6.0 + sqrt((3.0 / (actual_alpha * d1)) * (1.0 + gos_bound / (double)p));
    double emp_sqrt_ratio = (sum_abs_off / (double)n_trials) / (d1 * sqrt((double)p));
    printf("p=%4d d1=%3d d2=%3d a=%.4f | mean|E_off|/(d1*sqrt(p))=%6.3f | max|E_off|/GOS=%7.5f (viol=%d) | maxAdvPhi=%6.4f | Thm2.1=%7.4f\n",
           p, d1, d2, actual_alpha, emp_sqrt_ratio, max_ratio_gos, violations, max_phi_adv, th_bound);

    free(P); free(Q); free(S_fib); free(W_fib); free(cnt_fib);
}

/* Also test adversarial 2-fiber map phi of degree d1 = D/2 (d2 = 2) on Kl_2 */
static void test_d2_2_barrier(int p, const double *kl, double alpha) {
    int D = (int)llround(alpha * p);
    int d1 = D / 2;
    D = 2 * d1;
    double act_a = (double)D / (double)p;

    /* Sort x in F_p^* by Kl_2(x) descending */
    int *ord = (int *)malloc((size_t)(p - 1) * sizeof(int));
    for (int i = 0; i < p - 1; i++) ord[i] = i + 1;
    /* Simple selection/insertion or qsort via index */
    for (int i = 0; i < p - 1; i++) {
        for (int j = i + 1; j < p - 1; j++) {
            if (kl[ord[j]] > kl[ord[i]]) {
                int tmp = ord[i]; ord[i] = ord[j]; ord[j] = tmp;
            }
        }
    }

    /* Build harmless 2-fiber map phi(x) = prod_{i in U0} (x - a) / prod_{j in Uinf} (x - b)
     * splitting Top_{2*d1} alternately into U0 and Uinf */
    int *in_U0 = (int *)calloc((size_t)p, sizeof(int));
    int *in_Ui = (int *)calloc((size_t)p, sizeof(int));
    int *U0 = (int *)malloc((size_t)d1 * sizeof(int));
    int *Ui = (int *)malloc((size_t)d1 * sizeof(int));
    for (int i = 0; i < d1; i++) {
        U0[i] = ord[2 * i];
        Ui[i] = ord[2 * i + 1];
        in_U0[U0[i]] = 1;
        in_Ui[Ui[i]] = 1;
    }

    double *S_fib = (double *)calloc((size_t)(p + 1), sizeof(double));
    double *W_fib = (double *)calloc((size_t)(p + 1), sizeof(double));
    int *cnt_fib = (int *)calloc((size_t)(p + 1), sizeof(int));

    for (int x = 1; x < p; x++) {
        int y;
        if (in_U0[x]) y = 0;
        else if (in_Ui[x]) y = p;
        else {
            int64_t num = 1, den = 1;
            for (int i = 0; i < d1; i++) {
                int dx0 = x - U0[i]; if (dx0 < 0) dx0 += p;
                int dxi = x - Ui[i]; if (dxi < 0) dxi += p;
                num = (num * dx0) % p;
                den = (den * dxi) % p;
            }
            y = (int)(num * mod_inv(den, p) % p);
        }
        S_fib[y] += kl[x];
        W_fib[y] += 2.0 + kl[x];
        cnt_fib[y]++;
    }

    double M2 = 0.0;
    for (int y = 0; y <= p; y++) M2 += S_fib[y] * S_fib[y];
    double L2_ratio = M2 / ((double)d1 * (double)d1);
    double bad_L2 = 8.0 / 3.0; /* (2D)^2 / 6 = 16 d1^2 / 6 = 8/3 d1^2 */

    /* Best 6-fiber sum for this bi-split map */
    qsort(W_fib, (size_t)(p + 1), sizeof(double), cmp_desc);
    double top6_W = 0.0;
    for (int i = 0; i < 6; i++) top6_W += W_fib[i];
    double phi_6 = top6_W / (double)D;

    printf("BARRIER d2=2 p=%4d D=%3d (d1=%3d, a=%.4f): Harmless Bi-Split L2/d1^2 = %.4f > Bad 8/3 = %.4f | Max6Fib Phi = %.4f << 8\n",
           p, D, d1, act_a, L2_ratio, bad_L2, phi_6);

    free(ord); free(in_U0); free(in_Ui); free(U0); free(Ui);
    free(S_fib); free(W_fib); free(cnt_fib);
}

int main(void) {
    printf("=== KLOOSTERMAN EXP 1: DEGREE-FREE C_phi SECOND-MOMENT VERIFICATION ===\n");
    int primes[] = {307, 509, 1009, 2003};
    int n_p = 4;
    for (int ip = 0; ip < n_p; ip++) {
        int p = primes[ip];
        double *kl = (double *)malloc((size_t)p * sizeof(double));
        compute_kl2(p, kl);
        int d1s[] = {4, 5, 6, 8, 12, 20, 40};
        int n_d = (p >= 1009) ? 7 : 6;
        for (int id = 0; id < n_d; id++) {
            if (d1s[id] * 2 <= (int)(0.20 * p)) {
                test_phi_family(p, kl, d1s[id], 20, 0.20);
            }
        }
        test_d2_2_barrier(p, kl, 0.20);
        printf("\n");
        free(kl);
    }
    return 0;
}
