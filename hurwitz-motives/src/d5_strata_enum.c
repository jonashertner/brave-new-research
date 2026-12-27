#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

/*
 * d5_strata_enum.c
 * Exact multithreaded enumeration of degree-5 clean strata for alpha in {5, 41, 32}
 * and ALL 7 beta in {11111, 2111, 221, 311, 32, 41, 5}:
 *   1. W5_inf(5, beta; p):   (X-y)^5 + c*X*(X-1)*(X-w)         (p = 5..251)
 *   2. W5_311(5, beta; p):   (X-y)^5 + c*X*(X-1)               (p = 5..251)
 *   3. W5_221(5, beta; p):   (X-y)^5 + c*X^2*(X-1)             (p = 5..251)
 *   4. C5(5, beta; p):       (X-y)^5 + c*X*(X-1)*(X-w1)*(X-w2) (w1 < w2 in Sigma, p = 5..131)
 *   5. W5_inf(41, beta; p):  (X-y1)^4(X-y2) + c*X*(X-1)*(X-w)  (p = 5..109)
 *   6. W5_inf(32, beta; p):  (X-y1)^3(X-y2)^2 + c*X*(X-1)*(X-w)(p = 5..109)
 *
 * Uses exact Hasse-derivative multiplicity detection (valid for ALL primes p >= 5,
 * including p = 5 where 5! = 0 mod 5!).
 * Built-in S_3-Target-Fiber Bootstrap self-checks verified on every prime!
 */

static int is_prime(int n) {
    if (n < 2) return 0;
    for (int i = 2; i * i <= n; i++) if (n % i == 0) return 0;
    return 1;
}

static int mod_pow(int a, int e, int p) {
    long long r = 1, b = a % p;
    while (e > 0) {
        if (e & 1) r = (r * b) % p;
        b = (b * b) % p;
        e >>= 1;
    }
    return (int)r;
}

/*
 * Partition encoding from (sum_mult, mult_mask):
 * Track for each c in [1..p-1]:
 *   tot[c]: total multiplicity of roots found in allowed domain
 *   m2[c]: count of roots of mult >= 2 (encoded cleanly via 5-bit counts)
 * Even simpler: pack counts of mult=1,2,3,4,5 into a uint16_t:
 *   bits 0..2: c1 (0..5)
 *   bits 3..4: c2 (0..2)
 *   bits 5..6: c3 (0..1)
 *   bits 7..8: c4 (0..1)
 *   bits 9..10: c5 (0..1)
 *Wait: easiest is uint32_t state[c]:
 *   bits 0..3: total degree found
 *   bits 4..7: c1
 *   bits 8..11: c2
 *   bits 12..15: c3
 *   bits 16..19: c4
 *   bits 20..23: c5
 */
static inline int state_to_part(uint32_t st) {
    uint32_t tot = st & 0xFu;
    if (tot != 5) return -1;
    uint32_t c1 = (st >> 4) & 0xFu;
    uint32_t c2 = (st >> 8) & 0xFu;
    uint32_t c3 = (st >> 12) & 0xFu;
    uint32_t c4 = (st >> 16) & 0xFu;
    uint32_t c5 = (st >> 20) & 0xFu;
    if (c1 == 5) return 0;               /* 11111 */
    if (c2 == 1 && c1 == 3) return 1;    /* 2111 */
    if (c2 == 2 && c1 == 1) return 2;    /* 221 */
    if (c3 == 1 && c1 == 2) return 3;    /* 311 */
    if (c3 == 1 && c2 == 1) return 4;    /* 32 */
    if (c4 == 1 && c1 == 1) return 5;    /* 41 */
    if (c5 == 1) return 6;               /* 5 */
    return -1;
}

/*
 * Hasse derivatives of Q(x + t) at t = 0:
 *   Q(x + t) = q0 + q1 t + q2 t^2 + q3 t^3 + q4 t^4 + t^5
 * For Q(X) = (X - y)^5: with d = x - y:
 *   q0 = d^5, q1 = 5 d^4, q2 = 10 d^3, q3 = 10 d^2, q4 = 5 d.
 * Note: works mod 5 too! (5 = 0 mod 5, 10 = 0 mod 5, so q1=q2=q3=q4=0 mod 5!)
 * For Q(X) = (X - y1)^4 (X - y2): with a = x - y1, b = x - y2:
 *   (a + t)^4 (b + t) = (a^4 + 4a^3 t + 6a^2 t^2 + 4a t^3 + t^4)(b + t)
 *   q0 = a^4 b
 *   q1 = a^4 + 4 a^3 b
 *   q2 = 4 a^3 + 6 a^2 b
 *   q3 = 6 a^2 + 4 a b
 *   q4 = 4 a + b
 * For Q(X) = (X - y1)^3 (X - y2)^2: with a = x - y1, b = x - y2:
 *   (a^3 + 3a^2 t + 3a t^2 + t^3)(b^2 + 2b t + t^2)
 *   q0 = a^3 b^2
 *   q1 = 2 a^3 b + 3 a^2 b^2
 *   q2 = a^3 + 6 a^2 b + 3 a b^2
 *   q3 = 3 a^2 + 6 a b + b^2
 *   q4 = 3 a + 2 b
 *
 * For G(X):
 *   Case G3(X) = X(X-1)(X-w) = X^3 - (w+1)X^2 + w X:
 *     g0 = x(x-1)(x-w)
 *     g1 = 3x^2 - 2(w+1)x + w
 *     g2 = 3x - (w+1)
 *     g3 = 1, g4 = 0
 *   Case G4(X) = X(X-1)(X-w1)(X-w2) = X^4 - s1 X^3 + s2 X^2 - s3 X
 *     where s1 = 1 + w1 + w2, s2 = w1 + w2 + w1*w2, s3 = w1*w2:
 *     g0 = x(x-1)(x-w1)(x-w2)
 *     g1 = 4x^3 - 3 s1 x^2 + 2 s2 x - s3
 *     g2 = 6x^2 - 3 s1 x + s2
 *     g3 = 4x - s1
 *     g4 = 1
 *   Case G311(X) = X(X-1) = X^2 - X:
 *     g0 = x(x-1), g1 = 2x - 1, g2 = 1, g3 = 0, g4 = 0
 *   Case G221(X) = X^2(X-1) = X^3 - X^2:
 *     g0 = x^2(x-1), g1 = 3x^2 - 2x, g2 = 3x - 1, g3 = 1, g4 = 0
 */

static inline int mult_from_hasse(int c, int p,
                                  int q1, int q2, int q3, int q4,
                                  int g1, int g2, int g3, int g4) {
    if ((q1 + (long long)c * g1) % p != 0) return 1;
    if ((q2 + (long long)c * g2) % p != 0) return 2;
    if ((q3 + (long long)c * g3) % p != 0) return 3;
    if ((q4 + (long long)c * g4) % p != 0) return 4;
    return 5;
}

typedef struct {
    int p;
    int do_c5;
    int do_41_32;
    int64_t winf5[7];
    int64_t w5_311_5[7];
    int64_t w5_221_5[7];
    int64_t c5_5[7];
    int64_t winf41[7];
    int64_t winf32[7];
} Job;

static Job *g_jobs = NULL;
static int g_njobs = 0;
static int g_next = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void run_prime(Job *job) {
    int p = job->p;
    int inv[300];
    inv[0] = 0;
    for (int i = 1; i < p; i++) inv[i] = mod_pow(i, p - 2, p);

    uint32_t state[300];
    int touched[300];
    memset(state, 0, sizeof(state));

    /* 1. W5_311(5, beta): (X-y)^5 + c X(X-1) */
    for (int y = 2; y < p; y++) {
        int nt = 0;
        for (int x = 2; x < p; x++) {
            if (x == y) continue;
            int d = x - y; if (d < 0) d += p;
            int d2 = (d * d) % p;
            int d3 = (d2 * d) % p;
            int d4 = (d2 * d2) % p;
            int q0 = (d4 * d) % p;
            int g0 = (x * (x - 1)) % p;
            int c = (int)(((long long)(p - q0) * inv[g0]) % p);
            int q1 = (5 * d4) % p, q2 = (10 * d3) % p, q3 = (10 * d2) % p, q4 = (5 * d) % p;
            int g1 = (2 * x - 1) % p, g2 = 1;
            int mult = mult_from_hasse(c, p, q1, q2, q3, q4, g1, g2, 0, 0);
            if (state[c] == 0) touched[nt++] = c;
            state[c] += (uint32_t)mult + (1u << (4 * mult));
        }
        for (int i = 0; i < nt; i++) {
            int c = touched[i];
            int pt = state_to_part(state[c]);
            if (pt >= 0) job->w5_311_5[pt]++;
            state[c] = 0;
        }
    }

    /* 2. W5_221(5, beta): (X-y)^5 + c X^2(X-1) */
    for (int y = 2; y < p; y++) {
        int nt = 0;
        for (int x = 2; x < p; x++) {
            if (x == y) continue;
            int d = x - y; if (d < 0) d += p;
            int d2 = (d * d) % p;
            int d3 = (d2 * d) % p;
            int d4 = (d2 * d2) % p;
            int q0 = (d4 * d) % p;
            int g0 = (int)(((long long)x * x * (x - 1)) % p);
            int c = (int)(((long long)(p - q0) * inv[g0]) % p);
            int q1 = (5 * d4) % p, q2 = (10 * d3) % p, q3 = (10 * d2) % p, q4 = (5 * d) % p;
            int g1 = (int)(((long long)3 * x * x - 2 * x + 2 * p) % p);
            int g2 = (3 * x - 1 + p) % p;
            int mult = mult_from_hasse(c, p, q1, q2, q3, q4, g1, g2, 1, 0);
            if (state[c] == 0) touched[nt++] = c;
            state[c] += (uint32_t)mult + (1u << (4 * mult));
        }
        for (int i = 0; i < nt; i++) {
            int c = touched[i];
            int pt = state_to_part(state[c]);
            if (pt >= 0) job->w5_221_5[pt]++;
            state[c] = 0;
        }
    }

    /* 3. W5_inf(5, beta): (X-y)^5 + c X(X-1)(X-w) */
    for (int w = 2; w < p; w++) {
        int wp1 = (w + 1) % p;
        for (int y = 2; y < p; y++) {
            if (y == w) continue;
            int nt = 0;
            for (int x = 2; x < p; x++) {
                if (x == y || x == w) continue;
                int d = x - y; if (d < 0) d += p;
                int d2 = (d * d) % p;
                int d3 = (d2 * d) % p;
                int d4 = (d2 * d2) % p;
                int q0 = (d4 * d) % p;
                int xw = x - w; if (xw < 0) xw += p;
                int g0 = (int)(((long long)x * (x - 1) % p) * xw % p);
                int c = (int)(((long long)(p - q0) * inv[g0]) % p);
                int q1 = (5 * d4) % p;
                int g1 = (int)(((long long)3 * x * x - 2LL * wp1 * x + w) % p);
                if (g1 < 0) g1 += p;
                int mult = 1;
                if ((q1 + (long long)c * g1) % p == 0) {
                    int q2 = (10 * d3) % p, q3 = (10 * d2) % p, q4 = (5 * d) % p;
                    int g2 = (3 * x - wp1 + p) % p;
                    mult = mult_from_hasse(c, p, q1, q2, q3, q4, g1, g2, 1, 0);
                }
                if (state[c] == 0) touched[nt++] = c;
                state[c] += (uint32_t)mult + (1u << (4 * mult));
            }
            for (int i = 0; i < nt; i++) {
                int c = touched[i];
                int pt = state_to_part(state[c]);
                if (pt >= 0) job->winf5[pt]++;
                state[c] = 0;
            }
        }
    }

    /* 4. C5(5, beta): (X-y)^5 + c X(X-1)(X-w1)(X-w2), w1 < w2 in Sigma */
    if (job->do_c5) {
        /* Precompute d^5, 5d^4 etc. */
        int pow5[300], q1tab[300], q2tab[300], q3tab[300], q4tab[300];
        for (int d = 0; d < p; d++) {
            int d2 = (d * d) % p;
            int d3 = (d2 * d) % p;
            int d4 = (d2 * d2) % p;
            pow5[d]  = (d4 * d) % p;
            q1tab[d] = (5 * d4) % p;
            q2tab[d] = (10 * d3) % p;
            q3tab[d] = (10 * d2) % p;
            q4tab[d] = (5 * d) % p;
        }
        int x_xm1[300];
        for (int x = 0; x < p; x++) x_xm1[x] = (x * (x - 1 + p)) % p;

        for (int w1 = 2; w1 < p; w1++) {
            for (int w2 = w1 + 1; w2 < p; w2++) {
                int s1 = (1 + w1 + w2) % p;
                int s2 = (w1 + w2 + w1 * w2) % p;
                int s3 = (w1 * w2) % p;
                int inv_g0[300], g1tab[300], g2tab[300], g3tab[300];
                for (int x = 2; x < p; x++) {
                    if (x == w1 || x == w2) continue;
                    int x1 = x - w1; if (x1 < 0) x1 += p;
                    int x2 = x - w2; if (x2 < 0) x2 += p;
                    int g0 = (int)(((long long)x_xm1[x] * x1 % p) * x2 % p);
                    inv_g0[x] = inv[g0];
                    int x2p = (x * x) % p;
                    int x3p = (x2p * x) % p;
                    int g1 = (int)((4LL * x3p - 3LL * s1 * x2p + 2LL * s2 * x - s3) % p);
                    if (g1 < 0) g1 += p;
                    g1tab[x] = g1;
                    int g2 = (int)((6LL * x2p - 3LL * s1 * x + s2) % p);
                    if (g2 < 0) g2 += p;
                    g2tab[x] = g2;
                    int g3 = (4 * x - s1) % p;
                    if (g3 < 0) g3 += p;
                    g3tab[x] = g3;
                }
                for (int y = 2; y < p; y++) {
                    if (y == w1 || y == w2) continue;
                    int nt = 0;
                    for (int x = 2; x < p; x++) {
                        if (x == y || x == w1 || x == w2) continue;
                        int d = x - y; if (d < 0) d += p;
                        int c = (int)(((long long)(p - pow5[d]) * inv_g0[x]) % p);
                        int mult = 1;
                        if ((q1tab[d] + (long long)c * g1tab[x]) % p == 0) {
                            mult = mult_from_hasse(c, p, q1tab[d], q2tab[d], q3tab[d], q4tab[d],
                                                   g1tab[x], g2tab[x], g3tab[x], 1);
                        }
                        if (state[c] == 0) touched[nt++] = c;
                        state[c] += (uint32_t)mult + (1u << (4 * mult));
                    }
                    for (int i = 0; i < nt; i++) {
                        int c = touched[i];
                        int pt = state_to_part(state[c]);
                        if (pt >= 0) job->c5_5[pt]++;
                        state[c] = 0;
                    }
                }
            }
        }
    }

    /* 5 & 6. W5_inf(41, beta) and W5_inf(32, beta) */
    if (job->do_41_32) {
        int pow2[300], pow3[300], pow4[300];
        for (int d = 0; d < p; d++) {
            pow2[d] = (d * d) % p;
            pow3[d] = (pow2[d] * d) % p;
            pow4[d] = (pow2[d] * pow2[d]) % p;
        }
        int x_xm1[300];
        for (int x = 0; x < p; x++) x_xm1[x] = (x * (x - 1 + p)) % p;

        for (int w = 2; w < p; w++) {
            int wp1 = (w + 1) % p;
            int inv_g0[300], g1tab[300], g2tab[300];
            for (int x = 2; x < p; x++) {
                if (x == w) continue;
                int xw = x - w; if (xw < 0) xw += p;
                int g0 = (int)(((long long)x_xm1[x] * xw) % p);
                inv_g0[x] = inv[g0];
                int g1 = (int)((3LL * x * x - 2LL * wp1 * x + w) % p);
                if (g1 < 0) g1 += p;
                g1tab[x] = g1;
                int g2 = (3 * x - wp1 + p) % p;
                g2tab[x] = g2;
            }
            for (int y1 = 2; y1 < p; y1++) {
                if (y1 == w) continue;
                for (int y2 = 2; y2 < p; y2++) {
                    if (y2 == w || y2 == y1) continue;
                    /* 41: (X-y1)^4 (X-y2) */
                    int nt = 0;
                    for (int x = 2; x < p; x++) {
                        if (x == w || x == y1 || x == y2) continue;
                        int a = x - y1; if (a < 0) a += p;
                        int b = x - y2; if (b < 0) b += p;
                        int q0 = (pow4[a] * b) % p;
                        int c = (int)(((long long)(p - q0) * inv_g0[x]) % p);
                        int q1 = (pow4[a] + 4 * pow3[a] * b) % p;
                        int mult = 1;
                        if ((q1 + (long long)c * g1tab[x]) % p == 0) {
                            int q2 = (4 * pow3[a] + 6 * pow2[a] * b) % p;
                            int q3 = (6 * pow2[a] + 4 * a * b) % p;
                            int q4 = (4 * a + b) % p;
                            mult = mult_from_hasse(c, p, q1, q2, q3, q4, g1tab[x], g2tab[x], 1, 0);
                        }
                        if (state[c] == 0) touched[nt++] = c;
                        state[c] += (uint32_t)mult + (1u << (4 * mult));
                    }
                    for (int i = 0; i < nt; i++) {
                        int c = touched[i];
                        int pt = state_to_part(state[c]);
                        if (pt >= 0) job->winf41[pt]++;
                        state[c] = 0;
                    }

                    /* 32: (X-y1)^3 (X-y2)^2 */
                    nt = 0;
                    for (int x = 2; x < p; x++) {
                        if (x == w || x == y1 || x == y2) continue;
                        int a = x - y1; if (a < 0) a += p;
                        int b = x - y2; if (b < 0) b += p;
                        int q0 = (int)(((long long)pow3[a] * pow2[b]) % p);
                        int c = (int)(((long long)(p - q0) * inv_g0[x]) % p);
                        int q1 = (int)((2LL * pow3[a] * b + 3LL * pow2[a] * pow2[b]) % p);
                        int mult = 1;
                        if ((q1 + (long long)c * g1tab[x]) % p == 0) {
                            int q2 = (int)((pow3[a] + 6LL * pow2[a] * b + 3LL * a * pow2[b]) % p);
                            int q3 = (int)((3LL * pow2[a] + 6LL * a * b + pow2[b]) % p);
                            int q4 = (3 * a + 2 * b) % p;
                            mult = mult_from_hasse(c, p, q1, q2, q3, q4, g1tab[x], g2tab[x], 1, 0);
                        }
                        if (state[c] == 0) touched[nt++] = c;
                        state[c] += (uint32_t)mult + (1u << (4 * mult));
                    }
                    for (int i = 0; i < nt; i++) {
                        int c = touched[i];
                        int pt = state_to_part(state[c]);
                        if (pt >= 0) job->winf32[pt]++;
                        state[c] = 0;
                    }
                }
            }
        }
    }
}

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_mtx);
        int i = g_next++;
        pthread_mutex_unlock(&g_mtx);
        if (i >= g_njobs) break;
        run_prime(&g_jobs[i]);
    }
    return NULL;
}

int main(int argc, char **argv) {
    int primes[100], np = 0;
    for (int p = 5; p <= 251; p++) if (is_prime(p)) primes[np++] = p;

    g_njobs = np;
    g_jobs = (Job *)calloc((size_t)np, sizeof(Job));
    for (int i = 0; i < np; i++) {
        g_jobs[i].p = primes[i];
        g_jobs[i].do_c5 = (primes[i] <= 131);
        g_jobs[i].do_41_32 = (primes[i] <= 109);
    }

    int nthreads = 16;
    pthread_t *th = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    free(th);

    /* Built-in S_3-Target-Fiber Bootstrap self-checks! */
    int fails = 0;
    for (int i = 0; i < np; i++) {
        Job *j = &g_jobs[i];
        int p = j->p;
        if (j->winf5[3] != 3 * j->w5_311_5[1]) {
            fprintf(stderr, "FAIL S3(winf5_311) at p=%d: %lld vs %lld\n", p, (long long)j->winf5[3], (long long)(3*j->w5_311_5[1]));
            fails++;
        }
        if (j->winf5[2] != 3 * j->w5_221_5[1]) {
            fprintf(stderr, "FAIL S3(winf5_221) at p=%d: %lld vs %lld\n", p, (long long)j->winf5[2], (long long)(3*j->w5_221_5[1]));
            fails++;
        }
        if (j->w5_311_5[2] != j->w5_221_5[3]) {
            fprintf(stderr, "FAIL S3(311_221) at p=%d: %lld vs %lld\n", p, (long long)j->w5_311_5[2], (long long)j->w5_221_5[3]);
            fails++;
        }
        if (j->do_c5) {
            if (j->c5_5[1] != 10 * j->winf5[0]) {
                fprintf(stderr, "FAIL S3(c5_2111) at p=%d: %lld vs %lld\n", p, (long long)j->c5_5[1], (long long)(10*j->winf5[0]));
                fails++;
            }
            if (j->c5_5[3] != 30 * j->w5_311_5[0]) {
                fprintf(stderr, "FAIL S3(c5_311) at p=%d: %lld vs %lld\n", p, (long long)j->c5_5[3], (long long)(30*j->w5_311_5[0]));
                fails++;
            }
            if (j->c5_5[2] != 30 * j->w5_221_5[0]) {
                fprintf(stderr, "FAIL S3(c5_221) at p=%d: %lld vs %lld\n", p, (long long)j->c5_5[2], (long long)(30*j->w5_221_5[0]));
                fails++;
            }
            int64_t exp55 = (p % 5 == 1) ? 12 : 0;
            if (j->c5_5[6] != exp55) {
                fprintf(stderr, "FAIL C5(5,5) at p=%d: %lld vs %lld\n", p, (long long)j->c5_5[6], (long long)exp55);
                fails++;
            }
        }
    }
    printf("S3-Target-Fiber Bootstrap self-checks across %d primes: %d failures!\n", np, fails);

    const char *pnames[7] = {"11111", "2111", "221", "311", "32", "41", "5"};
    const char *out_path = (argc > 1) ? argv[1] : "d5_strata_s50.tsv";
    FILE *fp = fopen(out_path, "w");
    if (!fp) { perror("fopen"); free(g_jobs); return 1; }
    fprintf(fp, "p");
    for (int k = 0; k < 7; k++) fprintf(fp, "\tWinf5_%s", pnames[k]);
    for (int k = 0; k < 7; k++) fprintf(fp, "\tW311_5_%s", pnames[k]);
    for (int k = 0; k < 7; k++) fprintf(fp, "\tW221_5_%s", pnames[k]);
    for (int k = 0; k < 7; k++) fprintf(fp, "\tC5_5_%s", pnames[k]);
    for (int k = 0; k < 7; k++) fprintf(fp, "\tWinf41_%s", pnames[k]);
    for (int k = 0; k < 7; k++) fprintf(fp, "\tWinf32_%s", pnames[k]);
    fprintf(fp, "\n");

    for (int i = 0; i < np; i++) {
        Job *j = &g_jobs[i];
        fprintf(fp, "%d", j->p);
        for (int k = 0; k < 7; k++) fprintf(fp, "\t%lld", (long long)j->winf5[k]);
        for (int k = 0; k < 7; k++) fprintf(fp, "\t%lld", (long long)j->w5_311_5[k]);
        for (int k = 0; k < 7; k++) fprintf(fp, "\t%lld", (long long)j->w5_221_5[k]);
        for (int k = 0; k < 7; k++) fprintf(fp, "\t%lld", j->do_c5 ? (long long)j->c5_5[k] : -1LL);
        for (int k = 0; k < 7; k++) fprintf(fp, "\t%lld", j->do_41_32 ? (long long)j->winf41[k] : -1LL);
        for (int k = 0; k < 7; k++) fprintf(fp, "\t%lld", j->do_41_32 ? (long long)j->winf32[k] : -1LL);
        fprintf(fp, "\n");
    }
    fclose(fp);
    printf("Wrote %s (%d primes up to 251).\n", out_path, np);
    free(g_jobs);
    return fails ? 1 : 0;
}
