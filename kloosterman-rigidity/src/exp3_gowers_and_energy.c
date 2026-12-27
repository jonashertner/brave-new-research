#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#include <string.h>

/*
 * Kloosterman Rigidity Verifier 3:
 * Exact Fourier Uniformity (U^2), Additive Energy E_+, Multiplicative Energy E_x,
 * Cross-Ratio Energy E_CR(lambda; A_Kl), and Exact Gowers U^3 Norm
 * of Kl_2(x) and centered 1_{A_Kl(tau_0)} - u_ST on F_p!
 */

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

/* Compute exact ||f||_{U^2}^4 and ||f||_{U^3}^8 using exact O(p^2) DFT / convolution!
 * Note: ||f||_{U^2}^4 = p^{-3} sum_{h=0}^{p-1} |f_hat(h)|^4  (with f_hat(h) = sum_x f(x) e(-hx/p))
 *       ||f||_{U^3}^8 = p^{-4} sum_{a=0}^{p-1} sum_{h=0}^{p-1} |(f_a)_hat(h)|^4
 *       where f_a(x) = f(x) * f(x + a) (real-valued!).
 * Even faster (zero trig in inner loop!):
 *   sum_h |g_hat(h)|^4 = p * sum_{s=0}^{p-1} (sum_x g(x) g(x+s))^2
 * Wait: check Parseval for |g_hat(h)|^4!!
 *   (g * g_rev)(s) = sum_x g(x) g(x + s) has Fourier transform |g_hat(h)|^2!
 *   By Parseval: sum_{h=0}^{p-1} |g_hat(h)|^4 = p * sum_{s=0}^{p-1} (sum_x g(x) g(x + s))^2!
 *   For U^3:
 *     ||f||_{U^3}^8 = p^{-4} sum_{a=0}^{p-1} p * sum_{b=0}^{p-1} (sum_x f(x) f(x+a) f(x+b) f(x+a+b))^2
 *                   = p^{-3} sum_{a,b} (sum_x f(x) f(x+a) f(x+b) f(x+a+b))^2!
 * Wait: that's O(p^3) directly, OR using precomputed cos/sin DFT on each f_a it's O(p^3) too --
 * wait, with radix-2 FFT zero-padded to N >= 2p (or Bluestein), it's O(p^2 log p)!
 * Let's do a clean radix-2 FFT to compute cyclic convolution in O(p log p), so U^3 is O(p^2 log p)! */

static void fft_radix2(double *re, double *im, int n, int invert) {
    for (int i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            double tr = re[i]; re[i] = re[j]; re[j] = tr;
            double ti = im[i]; im[i] = im[j]; im[j] = ti;
        }
    }
    for (int len = 2; len <= n; len <<= 1) {
        double ang = 2.0 * M_PI / (double)len * (invert ? -1.0 : 1.0);
        double wlen_r = cos(ang), wlen_i = sin(ang);
        for (int i = 0; i < n; i += len) {
            double wr = 1.0, wi = 0.0;
            for (int j = 0; j < len / 2; j++) {
                double ur = re[i + j], ui = im[i + j];
                double vr = re[i + j + len / 2] * wr - im[i + j + len / 2] * wi;
                double vi = re[i + j + len / 2] * wi + im[i + j + len / 2] * wr;
                re[i + j] = ur + vr;
                im[i + j] = ui + vi;
                re[i + j + len / 2] = ur - vr;
                im[i + j + len / 2] = ui - vi;
                double nwr = wr * wlen_r - wi * wlen_i;
                wi = wr * wlen_i + wi * wlen_r;
                wr = nwr;
            }
        }
    }
    if (invert) {
        for (int i = 0; i < n; i++) { re[i] /= n; im[i] /= n; }
    }
}

/* Compute exact sum_{s=0}^{p-1} (sum_{x=0}^{p-1} g[x] * g[(x+s)%p])^2 in O(p log p) via FFT */
static double autocorr_l2_sq(const double *g, int p, int Nfft, double *re, double *im, double *re2, double *im2) {
    /* Linear correlation of g[0..p-1] with g_rev -> pad g into [0..p-1] and g doubled into [0..2p-1] */
    memset(re, 0, (size_t)Nfft * sizeof(double));
    memset(im, 0, (size_t)Nfft * sizeof(double));
    memset(re2, 0, (size_t)Nfft * sizeof(double));
    memset(im2, 0, (size_t)Nfft * sizeof(double));
    for (int i = 0; i < p; i++) {
        re[i] = g[i];
        re2[p - 1 - i] = g[i];
    }
    fft_radix2(re, im, Nfft, 0);
    fft_radix2(re2, im2, Nfft, 0);
    for (int i = 0; i < Nfft; i++) {
        double rr = re[i] * re2[i] - im[i] * im2[i];
        double ii = re[i] * im2[i] + im[i] * re2[i];
        re[i] = rr; im[i] = ii;
    }
    fft_radix2(re, im, Nfft, 1);
    /* C_lin[k] = sum_{i + (p-1-j) = k} g[i] g[j] = sum_{i - j = k - (p-1)} g[i] g[j].
     * So cyclic lag s (0 <= s < p): c_cyc[s] = C_lin[p - 1 + s] + (s > 0 ? C_lin[s - 1] : 0). */
    double sum_sq = 0.0;
    for (int s = 0; s < p; s++) {
        double c = re[p - 1 + s] + (s > 0 ? re[s - 1] : 0.0);
        sum_sq += c * c;
    }
    return sum_sq;
}

static void analyze_prime(int p) {
    double *kl = (double *)malloc((size_t)p * sizeof(double));
    compute_kl2(p, kl);

    /* Exact u_ST = 0.608707393333450, tau_0 = 2 cos(theta(u_ST)) = -0.3432551... */
    /* Determine top M = round(u_ST * (p - 1)) elements of F_p^* */
    const double u_ST = 0.608707393333450;
    int M = (int)llround(u_ST * (p - 1));
    int *ord = (int *)malloc((size_t)(p - 1) * sizeof(int));
    for (int i = 0; i < p - 1; i++) ord[i] = i + 1;
    for (int i = 0; i < p - 1; i++) {
        for (int j = i + 1; j < p - 1; j++) {
            if (kl[ord[j]] > kl[ord[i]]) { int t = ord[i]; ord[i] = ord[j]; ord[j] = t; }
        }
    }
    int *in_A = (int *)calloc((size_t)p, sizeof(int));
    for (int i = 0; i < M; i++) in_A[ord[i]] = 1;
    double mu = (double)M / (double)p;

    /* 1. Max Fourier coefficient |1_A_hat(h)| for h != 0 */
    double max_fhat_A = 0.0, max_fhat_kl = 0.0;
    double *cos_tbl = (double *)malloc((size_t)p * sizeof(double));
    double *sin_tbl = (double *)malloc((size_t)p * sizeof(double));
    for (int i = 0; i < p; i++) {
        double ang = 2.0 * M_PI * i / (double)p;
        cos_tbl[i] = cos(ang);
        sin_tbl[i] = sin(ang);
    }
    for (int h = 1; h < p; h++) {
        double rA = 0.0, iA = 0.0, rK = 0.0, iK = 0.0;
        int idx = 0;
        for (int x = 0; x < p; x++) {
            double c = cos_tbl[idx], s = sin_tbl[idx];
            if (in_A[x]) { rA += c; iA += s; }
            rK += kl[x] * c; iK += kl[x] * s;
            idx += h; if (idx >= p) idx -= p;
        }
        double mA = hypot(rA, iA);
        double mK = hypot(rK, iK);
        if (mA > max_fhat_A) max_fhat_A = mA;
        if (mK > max_fhat_kl) max_fhat_kl = mK;
    }

    /* 2. Additive energy E_+(A) and Multiplicative energy E_x(A) */
    int *sum_cnt = (int *)calloc((size_t)p, sizeof(int));
    int *prod_cnt = (int *)calloc((size_t)p, sizeof(int));
    for (int i = 0; i < M; i++) {
        int a = ord[i];
        for (int j = 0; j < M; j++) {
            int b = ord[j];
            sum_cnt[(a + b) % p]++;
            prod_cnt[(int)((int64_t)a * b % p)]++;
        }
    }
    int64_t E_plus = 0, E_mult = 0;
    for (int s = 0; s < p; s++) {
        E_plus += (int64_t)sum_cnt[s] * sum_cnt[s];
        E_mult += (int64_t)prod_cnt[s] * prod_cnt[s];
    }
    double E_plus_rand = (double)M * M * M * M / (double)p;
    double E_mult_rand = (double)M * M * M * M / (double)(p - 1);

    /* 3. Cross-ratio energy E_CR(lambda; A) for lambda = 2 (and worst over lambda in {2,3,4,5}) */
    /* CR(x1, x2; x3, x4) = (x1 - x3)(x2 - x4) / ((x1 - x4)(x2 - x3)) = lambda
     * <=> x4 = (lambda x1 (x2 - x3) - x2 (x1 - x3)) / (lambda (x2 - x3) - (x1 - x3)) */
    int *inv = (int *)malloc((size_t)p * sizeof(int));
    inv[0] = 0; inv[1] = 1;
    for (int i = 2; i < p; i++) inv[i] = (int)((int64_t)(p - p / i) * inv[p % i] % p);

    double max_cr_rel_err = 0.0;
    double cr_ratio_lam2 = 0.0;
    int test_lams[] = {2, 3, 4, (p + 1) / 2};
    for (int il = 0; il < 4; il++) {
        int lam = test_lams[il];
        int64_t E_cr = 0;
        for (int i1 = 0; i1 < M; i1++) {
            int x1 = ord[i1];
            for (int i2 = 0; i2 < M; i2++) {
                if (i1 == i2) continue;
                int x2 = ord[i2];
                for (int i3 = 0; i3 < M; i3++) {
                    if (i3 == i1 || i3 == i2) continue;
                    int x3 = ord[i3];
                    int d23 = x2 - x3; if (d23 < 0) d23 += p;
                    int d13 = x1 - x3; if (d13 < 0) d13 += p;
                    int64_t den = ((int64_t)lam * d23 - d13) % p;
                    if (den < 0) den += p;
                    if (den == 0) continue;
                    int64_t num = ((int64_t)lam * x1 % p * d23 - (int64_t)x2 * d13) % p;
                    if (num < 0) num += p;
                    int x4 = (int)(num * inv[den] % p);
                    if (x4 != x1 && x4 != x2 && x4 != x3 && in_A[x4]) E_cr++;
                }
            }
        }
        double E_cr_rand = (double)M * (M - 1) * (M - 2) * (double)(M - 3) / (double)(p - 3);
        double rel = fabs((double)E_cr / E_cr_rand - 1.0);
        if (il == 0) cr_ratio_lam2 = (double)E_cr / E_cr_rand;
        if (rel > max_cr_rel_err) max_cr_rel_err = rel;
    }

    /* 4. Exact Gowers U^2 and U^3 norms of f_K = Kl_2 and f_A = 1_A - mu via O(p^2 log p) FFT! */
    int Nfft = 1;
    while (Nfft < 2 * p) Nfft <<= 1;
    double *re = (double *)malloc((size_t)Nfft * sizeof(double));
    double *im = (double *)malloc((size_t)Nfft * sizeof(double));
    double *re2 = (double *)malloc((size_t)Nfft * sizeof(double));
    double *im2 = (double *)malloc((size_t)Nfft * sizeof(double));
    double *fA = (double *)malloc((size_t)p * sizeof(double));
    double *g = (double *)malloc((size_t)p * sizeof(double));
    for (int x = 0; x < p; x++) fA[x] = (double)in_A[x] - mu;

    /* Exact definitions:
     *   ||f||_{U^2}^4 = p^{-3} sum_{s=0}^{p-1} (sum_x f(x) f(x+s))^2
     *   ||f||_{U^3}^8 = p^{-4} sum_{a,b} (sum_x f(x) f(x+a) f(x+b) f(x+a+b))^2
     */
    double u2_K_4 = autocorr_l2_sq(kl, p, Nfft, re, im, re2, im2) / ((double)p * p * p);
    double u2_A_4 = autocorr_l2_sq(fA, p, Nfft, re, im, re2, im2) / ((double)p * p * p);

    double u3_K_8 = 0.0, u3_A_8 = 0.0;
    for (int a = 0; a < p; a++) {
        for (int x = 0; x < p; x++) {
            int xa = x + a; if (xa >= p) xa -= p;
            g[x] = kl[x] * kl[xa];
        }
        u3_K_8 += autocorr_l2_sq(g, p, Nfft, re, im, re2, im2);
        for (int x = 0; x < p; x++) {
            int xa = x + a; if (xa >= p) xa -= p;
            g[x] = fA[x] * fA[xa];
        }
        u3_A_8 += autocorr_l2_sq(g, p, Nfft, re, im, re2, im2);
    }
    u3_K_8 /= ((double)p * p * p * p);
    u3_A_8 /= ((double)p * p * p * p);

    printf("p=%4d (M=%3d) | max|Kl^|/sqrt(p)=%.4f max|1A^|/p^.75=%.4f | E+/rnd=%.6f Ex/rnd=%.6f ECR(2)/rnd=%.6f (maxErr=%.5f) | ||Kl||_U2=%.4f (p^.25=%.4f) ||Kl||_U3=%.4f (p^.125=%.4f) | ||fA||_U2=%.4f ||fA||_U3=%.4f (p^.125=%.4f)\n",
           p, M,
           max_fhat_kl / sqrt((double)p),
           max_fhat_A / pow((double)p, 0.75),
           (double)E_plus / E_plus_rand,
           (double)E_mult / E_mult_rand,
           cr_ratio_lam2, max_cr_rel_err,
           pow(u2_K_4, 0.25), pow(u2_K_4 * p, 0.25),
           pow(u3_K_8, 0.125), pow(u3_K_8 * p, 0.125),
           pow(u2_A_4, 0.25), pow(u3_A_8, 0.125), pow(u3_A_8 * p, 0.125));

    free(kl); free(ord); free(in_A); free(cos_tbl); free(sin_tbl);
    free(sum_cnt); free(prod_cnt); free(inv);
    free(re); free(im); free(re2); free(im2); free(fA); free(g);
}

int main(void) {
    printf("=== KLOOSTERMAN EXP 3: FOURIER UNIFORMITY, E_+/E_x/E_CR ENERGIES & GOWERS U^3 NORMS ===\n");
    int primes[] = {101, 199, 307, 509, 1009};
    for (int i = 0; i < 5; i++) analyze_prime(primes[i]);
    return 0;
}
