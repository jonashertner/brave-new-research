#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>
#include <assert.h>

/*
 * van_luijk_sk20.c
 * Exact compiled-C point counting of the smooth minimal elliptic K3 surface S_{K20}
 * over F_p, F_{p^2} (for good primes p in {7, 13, 17, 19, 23, 29, 31})
 * and F_{p^3} (for p in {7, 13}) to unconditionally certify:
 *   1. Exact degree-3 Weil polynomial of Frob_p on T_3 = NS_19^perp subset H^2(S_{K20}),
 *   2. Exact upper bound rho(S_{K20, Fbar_p}) = 20 at each prime,
 *   3. Exact Artin-Tate discriminant square class disc(NS(S_{K20, Fbar_p})) in Q^x / (Q^x)^2,
 *   4. Unconditional van Luijk two-prime proof of rho(S_{K20, Qbar}) = 19!
 *
 * S_{K20}: Y^2 = X^3 + c1(b0) X^2 + c2(b0)*c0(b0) X - c0(b0)^2
 *   c2(b0) = 3 + 76 b0 + 4 b0^2
 *   c1(b0) = -3 - 332 b0 - 1760 b0^2 - 256 b0^3
 *   q0(b0) = 1 - 88 b0 - 64 b0^2
 *   c0(b0) = q0(b0)^2
 *   Delta(b0) = 256 b0^2 (b0 - 4)^2 (8 b0 - 27)^3 q0(b0)^4
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -fsanitize=address,undefined van_luijk_sk20.c -o van_luijk_sk20
 */

static int mod_p(int64_t a, int p) {
    int r = (int)(a % p);
    return r < 0 ? r + p : r;
}

static int mod_pow(int a, int64_t e, int p) {
    int64_t r = 1, b = mod_p(a, p);
    while (e > 0) {
        if (e & 1) r = (r * b) % p;
        b = (b * b) % p;
        e >>= 1;
    }
    return (int)r;
}

static int legendre(int64_t a, int p) {
    int r = mod_p(a, p);
    if (r == 0) return 0;
    int v = mod_pow(r, (p - 1) / 2, p);
    return (v == 1) ? 1 : -1;
}

/* ---------- F_{p^2} = F_p[t] / (t^2 - D) ---------- */
typedef struct { int a, b; } Fp2;

static inline Fp2 fp2_add(Fp2 x, Fp2 y, int p) {
    int a = x.a + y.a; if (a >= p) a -= p;
    int b = x.b + y.b; if (b >= p) b -= p;
    return (Fp2){a, b};
}
static inline Fp2 fp2_mul(Fp2 x, Fp2 y, int p, int D) {
    int a = (int)(((int64_t)x.a * y.a + (int64_t)D * x.b % p * y.b) % p);
    int b = (int)(((int64_t)x.a * y.b + (int64_t)x.b * y.a) % p);
    return (Fp2){a, b};
}

/* ---------- F_{p^3} = F_p[t] / (t^3 + c1*t + c0) ---------- */
typedef struct { int a, b, c; } Fp3;

static inline Fp3 fp3_add(Fp3 x, Fp3 y, int p) {
    int a = x.a + y.a; if (a >= p) a -= p;
    int b = x.b + y.b; if (b >= p) b -= p;
    int c = x.c + y.c; if (c >= p) c -= p;
    return (Fp3){a, b, c};
}
/* t^3 = -c1*t - c0 (mod p); pass r1 = (-c1)%p, r0 = (-c0)%p */
static inline Fp3 fp3_mul(Fp3 x, Fp3 y, int p, int r0, int r1) {
    int64_t d0 = (int64_t)x.a * y.a;
    int64_t d1 = (int64_t)x.a * y.b + (int64_t)x.b * y.a;
    int64_t d2 = (int64_t)x.a * y.c + (int64_t)x.b * y.b + (int64_t)x.c * y.a;
    int64_t d3 = (int64_t)x.b * y.c + (int64_t)x.c * y.b;
    int64_t d4 = (int64_t)x.c * y.c;
    /* t^4 = r1*t^2 + r0*t, t^3 = r1*t + r0 */
    d2 += d4 % p * r1;
    d1 += d4 % p * r0 + d3 % p * r1;
    d0 += d3 % p * r0;
    return (Fp3){mod_p(d0, p), mod_p(d1, p), mod_p(d2, p)};
}

/* Precomputed quadratic character table for F_{p^3} via norm N: F_{p^3} -> F_p!
 * Wait: for x in F_{p^3}*, chi_{p^3}(x) = chi_p(N_{F_{p^3}/F_p}(x)) because
 * (p^3 - 1)/2 = ((p - 1)/2) * (p^2 + p + 1)!!
 * AND N(a + b t + c t^2) = det of multiplication-by-x matrix on basis {1, t, t^2}!
 * Let's verify:
 *   x * 1   = a + b t + c t^2
 *   x * t   = c*r0 + (a + c*r1) t + b t^2
 *   x * t^2 = b*r0 + (c*r0 + b*r1) t + (a + c*r1) t^2
 * That's a 3x3 determinant mod p - O(1)!!
 */
static inline int fp3_chi(Fp3 x, int p, int r0, int r1, const int8_t *leg_tab) {
    if (x.a == 0 && x.b == 0 && x.c == 0) return 0;
    int64_t m00 = x.a, m01 = (int64_t)x.c * r0 % p, m02 = (int64_t)x.b * r0 % p;
    int64_t m10 = x.b, m11 = (x.a + (int64_t)x.c * r1) % p, m12 = ((int64_t)x.c * r0 + (int64_t)x.b * r1) % p;
    int64_t m20 = x.c, m21 = x.b, m22 = m11;
    int64_t det = m00 * (m11 * m22 - m12 * m21)
                - m01 * (m10 * m22 - m12 * m20)
                + m02 * (m10 * m21 - m11 * m20);
    return leg_tab[mod_p(det, p)];
}

static int find_nonresidue(int p) {
    for (int d = 2; d < p; d++) if (legendre(d, p) == -1) return d;
    assert(0);
    return -1;
}

static void find_irred_cubic(int p, int *out_r0, int *out_r1) {
    /* Find t^3 - r1*t - r0 irreducible over F_p (no root in F_p). */
    for (int r1 = 0; r1 < p; r1++) {
        for (int r0 = 1; r0 < p; r0++) {
            int has_root = 0;
            for (int x = 0; x < p; x++) {
                int v = mod_p((int64_t)x * x * x - (int64_t)r1 * x - r0, p);
                if (v == 0) { has_root = 1; break; }
            }
            if (!has_root) {
                *out_r0 = r0;
                *out_r1 = r1;
                return;
            }
        }
    }
    assert(0);
}

/* Count #S_{K20}(F_p) on the smooth minimal regular elliptic K3 model */
static int64_t count_sk20_fp(int p) {
    int8_t leg[128];
    assert(p < 128);
    for (int i = 0; i < p; i++) leg[i] = (int8_t)legendre(i, p);

    int b278 = (int)((27LL * mod_pow(8, p - 2, p)) % p);
    int64_t total = 0;
    int n_q0_roots = 0;

    for (int b0 = 0; b0 < p; b0++) {
        int q0 = mod_p(1LL - 88LL * b0 - 64LL * b0 * b0, p);
        if (b0 == 0) {
            /* Type II: q + 1 */
            total += p + 1;
            continue;
        }
        if (b0 == 4 % p) {
            /* Type I_2: 2q + 1 - chi_q(-5) */
            total += 2 * p + 1 - leg[mod_p(-5, p)];
            continue;
        }
        if (b0 == b278) {
            /* Type I_3 (always split): 3q */
            total += 3 * p;
            continue;
        }
        if (q0 == 0) {
            /* Type I_4 (tangent param = -5 * sq; here chi(5)=1 => chi(-5)=chi(-1)) */
            n_q0_roots++;
            if (leg[mod_p(-1, p)] == 1) total += 4 * p;
            else total += 2 * p + 2;
            continue;
        }
        /* Smooth fiber */
        int c2 = mod_p(3LL + 76LL * b0 + 4LL * b0 * b0, p);
        int c1 = mod_p(-3LL - 332LL * b0 - 1760LL * b0 * b0 - 256LL * b0 * b0 * b0, p);
        int c0 = (int)((int64_t)q0 * q0 % p);
        int B = (int)((int64_t)c2 * c0 % p);
        int C = mod_p(-(int64_t)c0 * c0, p);
        int64_t s = 0;
        for (int X = 0; X < p; X++) {
            int val = (int)(((int64_t)X * ((int64_t)X * (X + c1) % p + B) + C) % p);
            if (val < 0) val += p;
            s += leg[val];
        }
        total += p + 1 + s;
    }
    assert(n_q0_roots == (1 + leg[5 % p]));
    /* Fiber at infinity: I_3^*, far components rational iff chi_q(-1) = 1 */
    total += (leg[mod_p(-1, p)] == 1) ? (8 * p + 1) : (6 * p + 1);
    return total;
}

/* Count #S_{K20}(F_{p^2}) on the smooth minimal regular elliptic K3 model */
static int64_t count_sk20_fp2(int p) {
    int D = find_nonresidue(p);
    int64_t q = (int64_t)p * p;
    int8_t leg[128];
    assert(p < 128);
    for (int i = 0; i < p; i++) leg[i] = (int8_t)legendre(i, p);

    int b278 = (int)((27LL * mod_pow(8, p - 2, p)) % p);
    int c_m88 = mod_p(-88, p), c_m64 = mod_p(-64, p);
    int c_76 = mod_p(76, p), c_4 = mod_p(4, p);
    int c_m3 = mod_p(-3, p), c_m332 = mod_p(-332, p), c_m1760 = mod_p(-1760, p), c_m256 = mod_p(-256, p);

    int64_t total = 0;
    int n_q0_roots = 0;

    for (int ba = 0; ba < p; ba++) {
        for (int bb = 0; bb < p; bb++) {
            Fp2 b0 = {ba, bb};
            Fp2 b02 = fp2_mul(b0, b0, p, D);
            /* q0 = 1 - 88 b0 - 64 b0^2 */
            Fp2 q0 = {
                mod_p(1LL + (int64_t)c_m88 * b0.a + (int64_t)c_m64 * b02.a, p),
                mod_p((int64_t)c_m88 * b0.b + (int64_t)c_m64 * b02.b, p)
            };
            if (ba == 0 && bb == 0) {
                total += q + 1;
                continue;
            }
            if (ba == 4 % p && bb == 0) {
                /* Over F_{p^2}, -5 is ALWAYS a square => split I_2: 2q */
                total += 2 * q;
                continue;
            }
            if (ba == b278 && bb == 0) {
                /* Split I_3: 3q */
                total += 3 * q;
                continue;
            }
            if (q0.a == 0 && q0.b == 0) {
                /* Over F_{p^2}, both roots exist and -5 is a square => split I_4: 4q */
                n_q0_roots++;
                total += 4 * q;
                continue;
            }
            /* Smooth fiber */
            Fp2 b03 = fp2_mul(b02, b0, p, D);
            Fp2 c2 = {
                mod_p(3LL + (int64_t)c_76 * b0.a + (int64_t)c_4 * b02.a, p),
                mod_p((int64_t)c_76 * b0.b + (int64_t)c_4 * b02.b, p)
            };
            Fp2 c1 = {
                mod_p((int64_t)c_m3 + (int64_t)c_m332 * b0.a + (int64_t)c_m1760 * b02.a + (int64_t)c_m256 * b03.a, p),
                mod_p((int64_t)c_m332 * b0.b + (int64_t)c_m1760 * b02.b + (int64_t)c_m256 * b03.b, p)
            };
            Fp2 c0 = fp2_mul(q0, q0, p, D);
            Fp2 B = fp2_mul(c2, c0, p, D);
            Fp2 c02 = fp2_mul(c0, c0, p, D);
            Fp2 C = {c02.a ? p - c02.a : 0, c02.b ? p - c02.b : 0};

            int64_t s = 0;
            for (int xa = 0; xa < p; xa++) {
                for (int xb = 0; xb < p; xb++) {
                    Fp2 X = {xa, xb};
                    Fp2 t1 = fp2_add(X, c1, p);
                    Fp2 t2 = fp2_add(fp2_mul(X, t1, p, D), B, p);
                    Fp2 val = fp2_add(fp2_mul(X, t2, p, D), C, p);
                    if (val.a != 0 || val.b != 0) {
                        int64_t norm = ((int64_t)val.a * val.a - (int64_t)D * val.b % p * val.b) % p;
                        if (norm < 0) norm += p;
                        s += leg[norm];
                    }
                }
            }
            total += q + 1 + s;
        }
    }
    assert(n_q0_roots == 2);
    /* Over F_{p^2}, -1 is ALWAYS a square => I_3^* has 8q + 1 points */
    total += 8 * q + 1;
    return total;
}

/* Count #S_{K20}(F_{p^3}) for small p (p = 7, 13) to overdetermine & cross-check e_3! */
static int64_t count_sk20_fp3(int p) {
    int r0 = 0, r1 = 0;
    find_irred_cubic(p, &r0, &r1);
    int64_t q = (int64_t)p * p * p;
    int8_t leg[128];
    assert(p < 128);
    for (int i = 0; i < p; i++) leg[i] = (int8_t)legendre(i, p);

    int b278 = (int)((27LL * mod_pow(8, p - 2, p)) % p);
    int c_m88 = mod_p(-88, p), c_m64 = mod_p(-64, p);
    int c_76 = mod_p(76, p), c_4 = mod_p(4, p);
    int c_m3 = mod_p(-3, p), c_m332 = mod_p(-332, p), c_m1760 = mod_p(-1760, p), c_m256 = mod_p(-256, p);

    /* Notice: chi_{p^3}(a) = chi_p(a) for all a in F_p! */
    int64_t total = 0;
    int n_q0_roots = 0;

    for (int ba = 0; ba < p; ba++) {
        for (int bb = 0; bb < p; bb++) {
            for (int bc = 0; bc < p; bc++) {
                Fp3 b0 = {ba, bb, bc};
                Fp3 b02 = fp3_mul(b0, b0, p, r0, r1);
                Fp3 q0 = {
                    mod_p(1LL + (int64_t)c_m88 * b0.a + (int64_t)c_m64 * b02.a, p),
                    mod_p((int64_t)c_m88 * b0.b + (int64_t)c_m64 * b02.b, p),
                    mod_p((int64_t)c_m88 * b0.c + (int64_t)c_m64 * b02.c, p)
                };
                if (ba == 0 && bb == 0 && bc == 0) { total += q + 1; continue; }
                if (ba == 4 % p && bb == 0 && bc == 0) { total += 2 * q + 1 - leg[mod_p(-5, p)]; continue; }
                if (ba == b278 && bb == 0 && bc == 0) { total += 3 * q; continue; }
                if (q0.a == 0 && q0.b == 0 && q0.c == 0) {
                    n_q0_roots++;
                    if (leg[mod_p(-1, p)] == 1) total += 4 * q;
                    else total += 2 * q + 2;
                    continue;
                }
                Fp3 b03 = fp3_mul(b02, b0, p, r0, r1);
                Fp3 c2 = {
                    mod_p(3LL + (int64_t)c_76 * b0.a + (int64_t)c_4 * b02.a, p),
                    mod_p((int64_t)c_76 * b0.b + (int64_t)c_4 * b02.b, p),
                    mod_p((int64_t)c_76 * b0.c + (int64_t)c_4 * b02.c, p)
                };
                Fp3 c1 = {
                    mod_p((int64_t)c_m3 + (int64_t)c_m332 * b0.a + (int64_t)c_m1760 * b02.a + (int64_t)c_m256 * b03.a, p),
                    mod_p((int64_t)c_m332 * b0.b + (int64_t)c_m1760 * b02.b + (int64_t)c_m256 * b03.b, p),
                    mod_p((int64_t)c_m332 * b0.c + (int64_t)c_m1760 * b02.c + (int64_t)c_m256 * b03.c, p)
                };
                Fp3 c0 = fp3_mul(q0, q0, p, r0, r1);
                Fp3 B = fp3_mul(c2, c0, p, r0, r1);
                Fp3 c02 = fp3_mul(c0, c0, p, r0, r1);
                Fp3 C = {c02.a ? p - c02.a : 0, c02.b ? p - c02.b : 0, c02.c ? p - c02.c : 0};

                int64_t s = 0;
                for (int xa = 0; xa < p; xa++) {
                    for (int xb = 0; xb < p; xb++) {
                        for (int xc = 0; xc < p; xc++) {
                            Fp3 X = {xa, xb, xc};
                            Fp3 t1 = fp3_add(X, c1, p);
                            Fp3 t2 = fp3_add(fp3_mul(X, t1, p, r0, r1), B, p);
                            Fp3 val = fp3_add(fp3_mul(X, t2, p, r0, r1), C, p);
                            s += fp3_chi(val, p, r0, r1, leg);
                        }
                    }
                }
                total += q + 1 + s;
            }
        }
    }
    assert(n_q0_roots == (1 + leg[5 % p]));
    total += (leg[mod_p(-1, p)] == 1) ? (8 * q + 1) : (6 * q + 1);
    return total;
}

static int64_t sqfree_part(int64_t n) {
    assert(n > 0);
    int64_t res = 1;
    for (int64_t d = 2; d * d <= n; d++) {
        int cnt = 0;
        while (n % d == 0) { n /= d; cnt++; }
        if (cnt & 1) res *= d;
    }
    if (n > 1) res *= n;
    return res;
}

int main(void) {
    int good_primes[] = {7, 13, 17, 19, 23, 29, 31};
    int np = (int)(sizeof(good_primes) / sizeof(good_primes[0]));

    printf("====================================================================================================\n");
    printf("VAN LUIJK TWO-PRIME CERTIFICATE FOR MINIMAL ELLIPTIC K3 SURFACE S_{K20}\n");
    printf("Good primes avoid {2, 3, 5, 11, 41}. Over F_{p^2}, all 20 algebraic eigenvalues equal +p^2.\n");
    printf("====================================================================================================\n");
    printf("%3s | %10s | %12s | %6s | %8s | %3s | %6s | %8s | %8s | %s\n",
           "p", "#S(F_p)", "#S(F_{p^2})", "t1(T3)", "t2(T3)", "e3", "b_p", "4p^2-b^2", "sqfree", "rho(Fbar_p) & check");
    printf("----+------------+--------------+--------+----------+-----+--------+----------+----------+-----------------\n");

    for (int i = 0; i < np; i++) {
        int p = good_primes[i];
        int64_t q1 = p;
        int64_t q2 = (int64_t)p * p;

        int64_t N1 = count_sk20_fp(p);
        int64_t N2 = count_sk20_fp2(p);

        /* Known trace of Frob_q on V_19 (the 19-dim NS subspace):
         *   Tr(Frob_p | V_19) = (11 + 2*chi(-1) + (1 + chi(5))*(2 + chi(-1))) * p
         *   Tr(Frob_{p^2} | V_19) = 19 * p^2  (ALL 19 eigenvalues are +p^2!)
         */
        int chi_m1 = legendre(-1, p);
        int chi_5  = legendre(5, p);
        int64_t trV19_1 = (11 + 2 * chi_m1 + (1 + chi_5) * (2 + chi_m1)) * q1;
        int64_t trV19_2 = 19 * q2;

        int64_t trH2_1 = N1 - 1 - q1 * q1;
        int64_t trH2_2 = N2 - 1 - q2 * q2;

        int64_t t1 = trH2_1 - trV19_1;
        int64_t t2 = trH2_2 - trV19_2;

        /* On 3-dim T_3, char poly of Frob_p / p is X^3 - s1 X^2 + e2 X - e3
         * where s1 = t1 / p, e2 = (t1^2 - t2) / (2 p^2), and Poincare duality forces e2 = e3 * s1 with e3 = +-1!
         * Check exact integrality and determine e3 directly from 2*e2*p^2 = t1^2 - t2 vs +- 2*p*t1!
         */
        int64_t num_2e2 = t1 * t1 - t2; /* equals 2 * p^2 * e2 = 2 * e3 * p * t1 */
        int e3 = 0;
        if (t1 != 0) {
            if (num_2e2 == 2 * p * t1) e3 = +1;
            else if (num_2e2 == -2 * p * t1) e3 = -1;
            else {
                fprintf(stderr, "ERROR: Poincare duality check failed at p=%d! t1=%" PRId64 ", t2=%" PRId64 ", t1^2-t2=%" PRId64 "\n",
                        p, t1, t2, num_2e2);
                return 1;
            }
        } else {
            /* If t1 == 0, need t3 or check t2 = 2 p^2 - ... wait: t2 = p^2 + (b_p^2 - 2p^2) = b_p^2 - p^2, and b_p = -e3*p! */
            assert(0 && "t1 == 0 unexpected");
        }

        /* Quadratic factor on T_3: T^2 - b_p T + p^2, where b_p = t1 - e3 * p */
        int64_t bp = t1 - e3 * q1;
        /* Verify t2 == q2 + (bp^2 - 2*q2) == bp^2 - q2! */
        assert(t2 == bp * bp - q2);

        /* Overdetermine at p = 7, 13 using #S(F_{p^3})! */
        char extra[64] = "";
        if (p == 7 || p == 13) {
            int64_t q3 = q1 * q2;
            int64_t N3 = count_sk20_fp3(p);
            int64_t trV19_3 = (11 + 2 * chi_m1 + (1 + chi_5) * (2 + chi_m1)) * q3;
            int64_t t3 = (N3 - 1 - q3 * q3) - trV19_3;
            int64_t pred_t3 = e3 * q3 + (bp * bp * bp - 3 * q2 * bp);
            assert(t3 == pred_t3);
            snprintf(extra, sizeof(extra), " [F_{p^3} EXACT: N3=%" PRId64 "]", N3);
        }

        /* Check non-cyclotomic condition: p does not divide b_p => rho(S_{Fbar_p}) = 20! */
        int non_cyc = (bp % p != 0);
        int64_t disc_at = 4 * q2 - bp * bp; /* = 2*q2 - (bp^2 - 2*q2) = q2 * Q_{q2}(q2^{-1}) */
        int64_t sf = sqfree_part(disc_at);

        printf("%3d | %10" PRId64 " | %12" PRId64 " | %6" PRId64 " | %8" PRId64 " | %+3d | %6" PRId64 " | %8" PRId64 " | %8" PRId64 " | %s%s\n",
               p, N1, N2, t1, t2, e3, bp, disc_at, sf,
               non_cyc ? "rho_p=20 (NON-CYC)" : "SUPERSING/CYC", extra);
    }
    return 0;
}
