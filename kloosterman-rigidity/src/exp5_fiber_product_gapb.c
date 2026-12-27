#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#include <string.h>

/*
 * Kloosterman Rigidity Verifier 4:
 * Empirical Attack on Gap B (Arbitrary Primitive Growing-Degree Maps F, deg F = D = alpha*p)
 * via Weapon 1 (Target-Parseval & Fiber-Product C_F Kloosterman Energy + Chebyshev U_k Weights)
 * and Weapon 4 (Exact Square-Root Conductor Barrier & Adversarial Bi-Split / SA Stress Test).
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
    inv[0] = 0; inv[1] = 1;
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
    free(cos_tbl); free(inv);
}

static uint64_t rng_state = 0x123456789abcdef1ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}

static double cheb_U(int k, double t) {
    /* U_k(t / 2): U_0 = 1, U_1 = t, U_2 = t^2 - 1, U_3 = t^3 - 2t, U_4 = t^4 - 3t^2 + 1 */
    if (k == 0) return 1.0;
    if (k == 1) return t;
    double u0 = 1.0, u1 = t;
    for (int j = 2; j <= k; j++) {
        double u2 = t * u1 - u0;
        u0 = u1; u1 = u2;
    }
    return u1;
}

static int eval_poly(const int *coef, int deg, int x, int p) {
    int64_t r = 0;
    for (int i = deg; i >= 0; i--) r = (r * x + coef[i]) % p;
    return (int)r;
}

static void test_gapb_parseval(int p, double alpha) {
    double *kl = (double *)malloc((size_t)p * sizeof(double));
    compute_kl2(p, kl);
    int D = (int)llround(alpha * p);
    double act_a = (double)D / (double)p;

    /* 1. Generic random primitive degree-D rational maps F = P/Q (20 trials) */
    int *P = (int *)malloc((size_t)(D + 1) * sizeof(int));
    int *Q = (int *)malloc((size_t)(D + 1) * sizeof(int));
    double *S_k[5];
    for (int k = 1; k <= 4; k++) S_k[k] = (double *)malloc((size_t)(p + 1) * sizeof(double));

    double mean_C_energy[5] = {0};
    double max_C_energy[5] = {0};
    double diag_k[5] = {0};
    for (int k = 1; k <= 4; k++) {
        for (int x = 1; x < p; x++) {
            double u = cheb_U(k, kl[x]);
            diag_k[k] += u * u;
        }
    }

    int trials = 20;
    for (int tr = 0; tr < trials; tr++) {
        for (int i = 0; i < D; i++) P[i] = (int)(xorshift64() % (uint64_t)p);
        P[D] = 1;
        for (int i = 0; i < D; i++) Q[i] = (int)(xorshift64() % (uint64_t)p);
        Q[D] = 1 + (int)(xorshift64() % (uint64_t)(p - 1));
        for (int k = 1; k <= 4; k++) memset(S_k[k], 0, (size_t)(p + 1) * sizeof(double));

        for (int x = 1; x < p; x++) {
            int pv = eval_poly(P, D, x, p);
            int qv = eval_poly(Q, D, x, p);
            int y = (qv == 0) ? (pv == 0 ? -1 : p) : (int)((int64_t)pv * mod_inv(qv, p) % p);
            if (y < 0) continue;
            for (int k = 1; k <= 4; k++) S_k[k][y] += cheb_U(k, kl[x]);
        }
        for (int k = 1; k <= 4; k++) {
            double m2 = 0.0;
            for (int y = 0; y <= p; y++) m2 += S_k[k][y] * S_k[k][y];
            double off = fabs(m2 - diag_k[k]);
            mean_C_energy[k] += off;
            if (off > max_C_energy[k]) max_C_energy[k] = off;
        }
    }

    /* 2. Harmless Adversarial Bi-Split map F of degree D (Top_{2D} split into S_0 and S_inf)
     * Compare sum_t S_k(t)^2 for k = 1, 2, 3, 4 against a BAD tri-split map (3 * (E[U_k | top 3D] * D)^2)! */
    int *ord = (int *)malloc((size_t)(p - 1) * sizeof(int));
    for (int i = 0; i < p - 1; i++) ord[i] = i + 1;
    for (int i = 0; i < p - 1; i++) {
        for (int j = i + 1; j < p - 1; j++) {
            if (kl[ord[j]] > kl[ord[i]]) { int t = ord[i]; ord[i] = ord[j]; ord[j] = t; }
        }
    }
    int *in_0 = (int *)calloc((size_t)p, sizeof(int));
    int *in_i = (int *)calloc((size_t)p, sizeof(int));
    int *S0 = (int *)malloc((size_t)D * sizeof(int));
    int *Si = (int *)malloc((size_t)D * sizeof(int));
    for (int i = 0; i < D; i++) {
        S0[i] = ord[2 * i];
        Si[i] = ord[2 * i + 1];
        in_0[S0[i]] = 1;
        in_i[Si[i]] = 1;
    }
    for (int k = 1; k <= 4; k++) memset(S_k[k], 0, (size_t)(p + 1) * sizeof(double));
    for (int x = 1; x < p; x++) {
        int y;
        if (in_0[x]) y = 0;
        else if (in_i[x]) y = p;
        else {
            int64_t num = 1, den = 1;
            for (int i = 0; i < D; i++) {
                int a = x - S0[i]; if (a < 0) a += p;
                int b = x - Si[i]; if (b < 0) b += p;
                num = (num * a) % p;
                den = (den * b) % p;
            }
            y = (int)(num * mod_inv(den, p) % p);
        }
        for (int k = 1; k <= 4; k++) S_k[k][y] += cheb_U(k, kl[x]);
    }

    printf("p=%4d D=%3d (a=%.4f) | Generic F off-diag |E_off|/p: U1=%.3f U2=%.3f U3=%.3f U4=%.3f (vs GOS 8D^2/sqrt(p)=%.1f)\n",
           p, D, act_a,
           (mean_C_energy[1] / trials) / p, (mean_C_energy[2] / trials) / p,
           (mean_C_energy[3] / trials) / p, (mean_C_energy[4] / trials) / p,
           8.0 * D * D / sqrt((double)p));

    /* Compute Bad-map lower bound for U_k on top 3D vs Harmless Bi-Split L2 energy */
    printf("   Chebyshev U_k Parseval Barrier (L2 / D^2): ");
    for (int k = 1; k <= 4; k++) {
        double m2_bi = 0.0;
        for (int y = 0; y <= p; y++) m2_bi += S_k[k][y] * S_k[k][y];
        /* On top 3D set A_Kl, sum_{x in Top3D} U_k(Kl_2(x)) */
        double sum_top3D = 0.0;
        for (int i = 0; i < 3 * D && i < p - 1; i++) sum_top3D += cheb_U(k, kl[ord[i]]);
        double bad_lb = (sum_top3D * sum_top3D) / (3.0 * (double)D * D);
        printf("U%d[Bi=%.3f vs Bad=%.3f] ", k, m2_bi / ((double)D * D), bad_lb);
    }
    printf("\n");

    free(kl); free(P); free(Q); free(ord); free(in_0); free(in_i); free(S0); free(Si);
    for (int k = 1; k <= 4; k++) free(S_k[k]);
}

int main(void) {
    printf("=== KLOOSTERMAN EXP 4: TARGET-PARSEVAL & CHEBYSHEV U_k BARRIER ===\n");
    int primes[] = {199, 307, 509, 1009};
    for (int i = 0; i < 4; i++) test_gapb_parseval(primes[i], 0.20);
    return 0;
}
